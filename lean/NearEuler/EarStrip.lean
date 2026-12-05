import NearEuler.Contract
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Card

/-!
A plane-ear construction for the same graph-theoretic counterexamples:
a boundary ring and a long interior spine between boundary positions 0
and 3. Disjoint long ears are attached along widely separated spine edges.
-/

namespace NearEuler.EarStrip

structure Parameters where
  perimeter : Nat
  faces : Nat
  threshold : Nat
  perimeter_large : 6 ≤ perimeter
  perimeter_even : perimeter % 2 = 0
  many : 0 < faces
  threshold_large : perimeter ≤ threshold

namespace Parameters

variable (P : Parameters)

def span : Nat := (P.faces + 1) * (P.faces + 2) + P.threshold + 3

def spineLength : Nat := 2 * P.span + 1

def earLength : Nat := 2 * P.threshold + 3

def attach (j : Fin P.faces) : Nat := (j.val + 1) * (P.faces + 2)

theorem attach_pos (j : Fin P.faces) : 0 < P.attach j := by
  unfold attach
  exact Nat.mul_pos (by omega) (by omega)

theorem attach_bound (j : Fin P.faces) : P.attach j + 1 ≤ P.span := by
  have h := Nat.mul_le_mul_right (P.faces + 2) (Nat.succ_le_of_lt j.isLt)
  unfold attach span at *
  simp only [Nat.succ_eq_add_one] at h
  have h' : P.faces * (P.faces + 2) ≤ (P.faces + 1) * (P.faces + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem spine_long : P.threshold < P.spineLength - 1 := by
  unfold spineLength span
  omega

theorem ear_long : P.threshold < P.earLength - 1 := by
  unfold earLength
  omega

theorem spine_odd : P.spineLength % 2 = 1 := by
  unfold spineLength
  omega

theorem ear_odd : P.earLength % 2 = 1 := by
  unfold earLength
  omega

abbrev Vertex := Fin P.perimeter ⊕ (Fin (P.spineLength - 1) ⊕ (Fin P.faces × Fin (P.earLength - 1)))

def rim (i : Fin P.perimeter) : P.Vertex := .inl i

def onSpine (i : Fin (P.spineLength - 1)) : P.Vertex := .inr (.inl i)

def onEar (j : Fin P.faces) (i : Fin (P.earLength - 1)) : P.Vertex := .inr (.inr (j,i))

def start : P.Vertex := P.rim ⟨0, by have := P.perimeter_large; omega⟩

def finish : P.Vertex := P.rim ⟨3, by have := P.perimeter_large; omega⟩

theorem start_ne_finish : P.start ≠ P.finish := by
  intro same
  have eq : (0 : Nat) = 3 := congrArg Fin.val (Sum.inl.inj same)
  omega

def spineAt (i : Fin (P.spineLength + 1)) : P.Vertex :=
  if h₀ : i.val = 0 then P.start
  else if h₁ : i.val = P.spineLength then P.finish
  else P.onSpine ⟨i.val - 1, by have := i.isLt; omega⟩

@[simp] theorem spine_at_zero : P.spineAt ⟨0, by omega⟩ = P.start := by
  simp [spineAt]

@[simp] theorem spine_at_end : P.spineAt ⟨P.spineLength, by omega⟩ = P.finish := by
  have pos : P.spineLength ≠ 0 := by simp [spineLength]
  simp [spineAt, pos]

theorem spine_at_inner (i : Fin (P.spineLength + 1))
    (pos : 0 < i.val) (lt : i.val < P.spineLength) :
    P.spineAt i = P.onSpine ⟨i.val - 1, by omega⟩ := by
  simp [spineAt, ne_of_gt pos, ne_of_lt lt]

private def spineIndex : P.Vertex → Nat
  | .inl i => if i.val = 3 then P.spineLength else 0
  | .inr (.inl i) => i.val + 1
  | .inr (.inr _) => 0

theorem spineAt_injective : Function.Injective P.spineAt := by
  have decode (i : Fin (P.spineLength + 1)) : P.spineIndex (P.spineAt i) = i.val := by
    by_cases hi : i.val = 0
    · simp [spineAt, hi, spineIndex, start, rim]
    · by_cases he : i.val = P.spineLength
      · simp [spineAt, he, spineIndex, finish, rim, show P.spineLength ≠ 0 by simp [spineLength]]
      · simp [spineAt, hi, he, spineIndex, onSpine]
        omega
  intro i j same
  apply Fin.ext
  rw [← decode i, ← decode j, same]

def attachVertex (j : Fin P.faces) : P.Vertex :=
  P.spineAt ⟨P.attach j, by have := P.attach_bound j; unfold spineLength; omega⟩

def departVertex (j : Fin P.faces) : P.Vertex :=
  P.spineAt ⟨P.attach j + 1, by have := P.attach_bound j; unfold spineLength; omega⟩

theorem attach_on_spine (j : Fin P.faces) :
    ∃ i : Fin (P.spineLength - 1), P.attachVertex j = P.onSpine i := by
  have h := P.attach_bound j
  have pos := P.attach_pos j
  refine ⟨⟨P.attach j - 1, by unfold spineLength; omega⟩, ?_⟩
  apply P.spine_at_inner
  · exact pos
  · change P.attach j < 2 * P.span + 1
    omega

theorem depart_on_spine (j : Fin P.faces) :
    ∃ i : Fin (P.spineLength - 1), P.departVertex j = P.onSpine i := by
  have h := P.attach_bound j
  refine ⟨⟨P.attach j, by change P.attach j < (2 * P.span + 1) - 1; omega⟩, ?_⟩
  exact P.spine_at_inner _ (by change 0 < P.attach j + 1; omega)
    (by change P.attach j + 1 < 2 * P.span + 1; omega)

theorem attach_ne_depart (j : Fin P.faces) : P.attachVertex j ≠ P.departVertex j := by
  intro h
  have eq := congrArg Fin.val (P.spineAt_injective h)
  change P.attach j = P.attach j + 1 at eq
  omega

def earAt (j : Fin P.faces) (i : Fin (P.earLength + 1)) : P.Vertex :=
  if h₀ : i.val = 0 then P.attachVertex j
  else if h₁ : i.val = P.earLength then P.departVertex j
  else P.onEar j ⟨i.val-1, by have := i.isLt; omega⟩

@[simp] theorem ear_at_zero (j : Fin P.faces) :
    P.earAt j ⟨0, by omega⟩ = P.attachVertex j := by
  simp [earAt]

@[simp] theorem ear_at_end (j : Fin P.faces) :
    P.earAt j ⟨P.earLength, by omega⟩ = P.departVertex j := by
  have pos : P.earLength ≠ 0 := by simp [earLength]
  simp [earAt, pos]

theorem ear_at_inner (j : Fin P.faces) (i : Fin (P.earLength + 1))
    (pos : 0 < i.val) (lt : i.val < P.earLength) :
    P.earAt j i = P.onEar j ⟨i.val - 1, by omega⟩ := by
  simp [earAt, ne_of_gt pos, ne_of_lt lt]

theorem earAt_injective (j : Fin P.faces) : Function.Injective (P.earAt j) := by
  obtain ⟨u, hu⟩ := P.attach_on_spine j
  obtain ⟨v, hv⟩ := P.depart_on_spine j
  have ne : u ≠ v := by
    intro he
    exact P.attach_ne_depart j (hu.trans ((congrArg P.onSpine he).trans hv.symm))
  let read : P.Vertex → Nat
    | .inl _ => 0
    | .inr (.inl k) => if k = v then P.earLength else 0
    | .inr (.inr (_,k)) => k.val+1
  have decode (i : Fin (P.earLength + 1)) : read (P.earAt j i) = i.val := by
    by_cases hi : i.val = 0
    · simp [earAt, hi, hu, onSpine, read, ne]
    · by_cases hend : i.val = P.earLength
      · simp [earAt, hend, hv, onSpine, read, show P.earLength ≠ 0 by simp [earLength]]
      · simp [earAt, hi, hend, onEar, read]
        omega
  intro i k he
  exact Fin.ext ((decode i).symm.trans ((congrArg read he).trans (decode k)))

def RingEdge (u v : P.Vertex) : Prop :=
  ∃ i : Fin P.perimeter, (u = P.rim i ∧ v = P.rim (next i)) ∨
    (v = P.rim i ∧ u = P.rim (next i))

def PathEdge {n : Nat} (f : Fin (n + 1) → P.Vertex) (u v : P.Vertex) : Prop :=
  ∃ i j : Fin (n+1), (i.val+1 = j.val ∨ j.val+1 = i.val) ∧ u = f i ∧ v = f j

theorem pathEdge_symm {n : Nat} {f : Fin (n+1) → P.Vertex} {u v : P.Vertex} :
    P.PathEdge f u v → P.PathEdge f v u := by
  rintro ⟨i,j,adj,hi,hj⟩
  exact ⟨j,i,adj.symm,hj,hi⟩

theorem pathEdge_irrefl {n : Nat} {f : Fin (n+1) → P.Vertex} (inj : Function.Injective f)
    {v : P.Vertex} : ¬ P.PathEdge f v v := by
  rintro ⟨i,j,adj,hi,hj⟩
  have he := congrArg Fin.val (inj (hi.symm.trans hj))
  rcases adj with h | h <;> omega

def graph : SimpleGraph P.Vertex where
  Adj u v := P.RingEdge u v ∨ P.PathEdge P.spineAt u v ∨
    ∃ j : Fin P.faces, P.PathEdge (P.earAt j) u v
  symm := ⟨by
    intro u v h
    rcases h with ⟨i, h⟩ | h | ⟨j,h⟩
    · exact Or.inl ⟨i, h.symm⟩
    · exact Or.inr (Or.inl (P.pathEdge_symm h))
    · exact Or.inr (Or.inr ⟨j, P.pathEdge_symm h⟩)⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨i, h⟩ | h | ⟨j,h⟩
    · obtain ⟨first, second⟩ := h.elim id (fun h => ⟨h.1, h.2⟩)
      have same : i.val = (next i).val := congrArg Fin.val (Sum.inl.inj (first.symm.trans second))
      have k := i.isLt
      have n := P.perimeter_large
      change i.val = (i.val+1) % P.perimeter at same
      by_cases edge : i.val + 1 < P.perimeter
      · rw [Nat.mod_eq_of_lt edge] at same
        omega
      · have eq : i.val + 1 = P.perimeter := by omega
        rw [eq, Nat.mod_self] at same
        omega
    · exact P.pathEdge_irrefl P.spineAt_injective h
    · exact P.pathEdge_irrefl (P.earAt_injective j) h⟩

def outer : Boundary P.graph P.perimeter where
  label := ⟨P.rim, fun _ _ h => Sum.inl.inj h⟩
  edge i := Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩

end Parameters

end NearEuler.EarStrip
