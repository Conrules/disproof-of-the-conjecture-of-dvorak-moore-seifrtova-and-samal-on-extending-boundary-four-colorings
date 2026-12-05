import NearEuler.Contract
import Mathlib.Data.Set.Card

namespace NearEuler

def previous {n : Nat} (i : Fin n) : Fin n :=
  if i.val = 0 then ⟨n-1, by have := i.isLt; omega⟩
  else ⟨i.val-1, by have := i.isLt; omega⟩

theorem next_previous {n : Nat} (i : Fin n) : next (previous i) = i := by
  apply Fin.ext
  by_cases hz : i.val = 0
  · have sum : n-1+1 = n := by have := i.isLt; omega
    simp [previous, next, hz, sum]
  · have sum : i.val - 1 + 1 = i.val := by omega
    simp [previous, next, hz, sum, Nat.mod_eq_of_lt i.isLt]

theorem previous_next {n : Nat} (i : Fin n) : previous (next i) = i := by
  apply Fin.ext
  have hi := i.isLt
  by_cases same : i.val + 1 = n
  · have eq : (next i).val = 0 := by simp [next, same]
    simp [previous, eq]
    omega
  · have below : i.val+1<n := by omega
    have eq : (next i).val = i.val + 1 := Nat.mod_eq_of_lt below
    simp [previous, eq]

theorem next_ne_previous {n : Nat} (large : 3 ≤ n) (i : Fin n) :
    next i ≠ previous i := by
  intro e
  have eq := congrArg Fin.val e
  have hi := i.isLt
  by_cases hz : i.val = 0
  · have lo : i.val+1<n := by omega
    change (i.val + 1) % n = (previous i).val at eq
    rw [Nat.mod_eq_of_lt lo] at eq
    have rhs : (previous i).val = n - 1 := by simp [previous, hz]
    rw [rhs] at eq
    omega
  · by_cases hWrap : i.val+1 = n
    · simp [next, hWrap, previous, hz] at eq
      omega
    · have lo : i.val+1<n := by omega
      simp [next, previous, hz, Nat.mod_eq_of_lt lo] at eq
      omega

variable {V : Type*} {G : SimpleGraph V} {n : Nat}

def Boundary.vertices (C : Boundary G n) : Set V := Set.range C.label

/-- If only two neighbors of a cycle vertex can lie on the cycle, both do. -/
theorem Boundary.forces_two_neighbors (C : Boundary G n) (large : 3 ≤ n)
    {u a b : V} (hu : u ∈ C.vertices)
    (possibilities : ∀ v ∈ C.vertices, G.Adj u v → v = a ∨ v = b) :
    a ∈ C.vertices ∧ b ∈ C.vertices := by
  obtain ⟨i, rfl⟩ := hu
  have first : C.label (next i) ∈ C.vertices := ⟨next i, rfl⟩
  have second : C.label (previous i) ∈ C.vertices := ⟨previous i, rfl⟩
  have edge' := C.edge (previous i)
  rw [next_previous] at edge'
  have distinct : C.label (next i) ≠ C.label (previous i) :=
    fun he => next_ne_previous large i (C.label.injective he)
  rcases possibilities _ first (C.edge i) with h₁ | h₁ <;>
    rcases possibilities _ second (G.adj_symm edge') with h₂ | h₂
  · exact (distinct (h₁.trans h₂.symm)).elim
  · exact ⟨h₁ ▸ first, h₂ ▸ second⟩
  · exact ⟨h₂ ▸ second, h₁ ▸ first⟩
  · exact (distinct (h₁.trans h₂.symm)).elim

theorem Boundary.card_le_if_embeds_into_cycle (C : Boundary G n) {W : Type*} [Fintype W]
    (f : W → V) (inj : Function.Injective f) (covers : ∀ w, f w ∈ C.vertices) :
    Fintype.card W ≤ n := by
  classical
  let i (w : W) : Fin n := Classical.choose (covers w)
  have hi (w) : C.label (i w) = f w := Classical.choose_spec (covers w)
  have hinj : Function.Injective i := fun {x y} e =>
    inj ((hi x).symm.trans ((congrArg C.label e).trans (hi y)))
  simpa using Fintype.card_le_of_injective i hinj

/-- Propagation in both directions along a bounded path, starting at any
interior vertex, reaches every vertex of that path. -/
theorem interval_covered {len : Nat} (P : Nat → Prop)
    (step : ∀ k, 0 < k → k < len → P k → P (k-1) ∧ P (k+1))
    (someInterior : ∃ k, 0 < k ∧ k < len ∧ P k) :
    ∀ k, k ≤ len → P k := by
  classical
  let k := Nat.find someInterior
  have h : 0 < k ∧ k < len ∧ P k := Nat.find_spec someInterior
  have one : k = 1 := by
    by_contra ne
    have hk : 1 < k := by omega
    have prevIn : P (k-1) := (step k h.1 h.2.1 h.2.2).1
    have least : k ≤ k-1 :=
      Nat.find_min' someInterior ⟨by omega, by omega, prevIn⟩
    omega
  have h1 : P 1 := one ▸ h.2.2
  have large : 1 < len := one ▸ h.2.1
  intro j hj
  induction j with
  | zero => exact (step 1 (by decide) large h1).1
  | succ i ih =>
    by_cases hi : i=0
    · simpa [hi] using h1
    · exact (step i (by omega) (by omega) (ih (by omega))).2

end NearEuler
