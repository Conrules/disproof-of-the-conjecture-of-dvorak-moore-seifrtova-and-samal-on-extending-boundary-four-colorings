import NearEuler.Fan
import Mathlib.Combinatorics.SimpleGraph.Bipartite

namespace NearEuler.PlaneFan

variable {V W E F K : Type} [Fintype V] [Fintype E] [Fintype F]
  {H : SimpleGraph V} {S : SphericalPolygonMap H E F} {G : SimpleGraph W}
  {n : ℕ} {C : Boundary G n}

private def normalize (root x : Fin 2) : Hue := if x = root then 0 else 1

private theorem normalize_distinct : ∀ root a b : Fin 2,
    a ≠ b → normalize root a ≠ normalize root b := by decide +kernel

private theorem normalize_range (root a : Fin 2) :
    normalize root a = 0 ∨ normalize root a = 1 := by
  by_cases same : a = root
  · exact Or.inl (by simp [normalize,same])
  · exact Or.inr (by simp [normalize,same])

/-- A two-coloring of the skeleton gives the hue coloring of the fan.
The starting boundary vertex is given hue zero, fixing all boundary hues. -/
theorem normalized_hue (D : PlaneFan (K := K) S G C) (bipartite : H.IsBipartite) (nonempty : 0 < n) :
    ∃ h : G.Coloring Hue, (∀ i : Fin n, h (C.label i) = alternatingHue i.val) ∧
      (∀ v : V, h (D.labels (.inl v)) = 0 ∨ h (D.labels (.inl v)) = 1) ∧
      (∀ f : K, h (D.labels (.inr f)) = 2) := by
  obtain ⟨b⟩ := bipartite
  let root := b (D.boundary.label ⟨0,nonempty⟩)
  let paint (v : W) : Hue :=
    (D.labels.symm v).elim (fun x => normalize root (b x)) (fun _ => 2)
  have paint_old (v : V) : paint (D.labels (.inl v)) = normalize root (b v) := by simp [paint]
  have paint_center (f : K) : paint (D.labels (.inr f)) = 2 := by simp [paint]
  have legit {u v : W} (e : G.Adj u v) : paint u ≠ paint v := by
    obtain ⟨a,rfl⟩ := D.labels.surjective u
    obtain ⟨c,rfl⟩ := D.labels.surjective v
    rcases a with a|a <;> rcases c with c|c
    · rw [paint_old,paint_old]
      exact normalize_distinct _ _ _ (b.valid ((D.adjacent_old _ _).mp e))
    · rw [paint_old,paint_center]
      rcases normalize_range root (b a) with h|h <;> rw [h] <;> decide
    · rw [paint_center,paint_old]
      rcases normalize_range root (b c) with h|h <;> rw [h] <;> decide
    · exact (D.adjacent_centers _ _ e).elim
  let h : G.Coloring Hue := SimpleGraph.Coloring.mk paint legit
  have oldRange (v : V) : h (D.labels (.inl v)) = 0 ∨ h (D.labels (.inl v)) = 1 := by
    change paint (D.labels (.inl v)) = 0 ∨ paint (D.labels (.inl v)) = 1
    rw [paint_old]
    exact normalize_range _ _
  have alternating (i : ℕ) (lt : i < n) : h (C.label ⟨i,lt⟩) = alternatingHue i := by
    induction i with
    | zero =>
      change paint (C.label ⟨0,lt⟩) = alternatingHue 0
      rw [D.boundary_label,paint_old]
      simp [root,normalize,alternatingHue]
    | succ i ih =>
      have earlier : i < n := by omega
      let a : Fin n := ⟨i,earlier⟩
      let z : Fin n := ⟨i+1,lt⟩
      have nextIndex : next a = z := Fin.ext (Nat.mod_eq_of_lt lt)
      have sep := h.valid (C.edge a)
      rw [nextIndex,ih earlier] at sep
      have possible : h (C.label z) = 0 ∨ h (C.label z) = 1 := by
        rw [D.boundary_label]
        exact oldRange _
      have parity : i % 2 = 0 ∨ i % 2 = 1 := by omega
      change h (C.label z) = alternatingHue (i+1)
      rcases parity with even|odd
      · have nextOdd : (i+1) % 2 ≠ 0 := by omega
        simp only [alternatingHue,even,if_true] at sep
        simp only [alternatingHue,nextOdd,if_false]
        exact possible.resolve_left (Ne.symm sep)
      · have nextEven : (i+1) % 2 = 0 := by omega
        have iOdd : i % 2 ≠ 0 := by omega
        simp only [alternatingHue,iOdd,if_false] at sep
        simp only [alternatingHue,nextEven,if_true]
        exact possible.resolve_right (Ne.symm sep)
  exact ⟨h,fun i => alternating i.val i.isLt,oldRange,paint_center⟩

end NearEuler.PlaneFan
