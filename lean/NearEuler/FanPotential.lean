import NearEuler.Fan
import NearEuler.DiskPotential
import Mathlib.Tactic.Abel

namespace NearEuler.PlaneFan

variable {V W E F K : Type} [Fintype V] [Fintype E] [Fintype F]
  {H : SimpleGraph V} {S : SphericalPolygonMap H E F} {G : SimpleGraph W}
  {n : ℕ} {C : Boundary G n}
  {A : Type*} [AddCommGroup A]

/-- On a face cone, each triangular constraint identifies the boundary
weights as the differences of the weights from the center. -/
theorem integrates_of_triangles (D : PlaneFan (K := K) S G C) (weight : W → W → A)
    (skew : ∀ ⦃u v⦄, G.Adj u v → weight v u = -weight u v)
    (flat : ∀ ⦃u v w⦄, G.Adj u v → G.Adj v w → G.Adj w u →
      weight u v + weight v w + weight w u = 0)
    (root : W) (initial : A) : ∃ q : W → A, q root = initial ∧ Integrates G weight q := by
  classical
  let old (v : V) : W := D.labels (.inl v)
  let center (f : K) : W := D.labels (.inr f)
  let onOld (x y : V) := weight (old x) (old y)
  have radial (g : K) :
      Integrates (S.polygon (D.bounded g).1) onOld (fun v => weight (center g) (old v)) := by
    intro u v e
    obtain ⟨d,ne,x,y,on⟩ := e
    have adj : G.Adj (old u) (old v) :=
      (D.adjacent_old _ _).mpr ((S.graph_edges _ _).mpr ⟨d,ne,x,y⟩)
    have toU : G.Adj (center g) (old u) := (D.adjacent_center _ _).mpr
      (S.edge_onFace _ d u x on)
    have toV : G.Adj (center g) (old v) := (D.adjacent_center _ _).mpr
      (S.edge_onFace _ d v y on)
    have sum := flat toU adj toV.symm
    rw [skew toV,← sub_eq_add_neg] at sum
    exact (sub_eq_zero.mp sum).symm
  have locals (f : F) (inside : f ≠ S.exterior) : ∃ z : V → A, Integrates (S.polygon f) onOld z := by
    obtain ⟨g,hg⟩ := D.bounded.surjective ⟨f,inside⟩
    have face : (D.bounded g).1 = f := congrArg Subtype.val hg
    exact ⟨_,face ▸ radial g⟩
  obtain ⟨r⟩ := S.graph_connected.nonempty
  obtain ⟨p,_,integrates⟩ := S.disk_potential_of_local onOld
    (fun {_ _} e => skew ((D.adjacent_old _ _).mpr e)) locals r 0
  let anchor (f : K) : V := Classical.choose (S.face_nonempty (D.bounded f).1)
  have onAnchor (f : K) : S.onFace (D.bounded f).1 (anchor f) :=
    Classical.choose_spec (S.face_nonempty (D.bounded f).1)
  let height (f : K) : A := p (anchor f) - weight (center f) (old (anchor f))
  have spoke (f : K) (v : V) (on : S.onFace (D.bounded f).1 v) :
      p v = height f + weight (center f) (old v) := by
    let face := (D.bounded f).1
    let z : V → A := fun u => weight (center f) (old u)
    have zValid : Integrates (S.polygon face) onOld z := radial f
    have pValid : Integrates (S.polygon face) onOld p :=
      fun {_ _} h => integrates (S.polygon_le face h)
    obtain ⟨walk⟩ := S.polygon_reachable (onAnchor f) on
    have pAlong := pValid.along_walk walk
    have zAlong := zValid.along_walk walk
    change p v = p (anchor f) - z (anchor f) + z v
    rw [pAlong,zAlong]
    abel
  let q₀ (v : W) : A := Sum.elim p height (D.labels.symm v)
  have qOld (v : V) : q₀ (old v) = p v := by simp [q₀,old]
  have qCenter (f : K) : q₀ (center f) = height f := by simp [q₀,center]
  have qValid : Integrates G weight q₀ := by
    intro u v e
    obtain ⟨x,rfl⟩ := D.labels.surjective u
    obtain ⟨y,rfl⟩ := D.labels.surjective v
    rcases x with a|a <;> rcases y with b|b
    · change q₀ (old b) = q₀ (old a) + weight (old a) (old b)
      rw [qOld,qOld]
      exact integrates ((D.adjacent_old _ _).mp e)
    · change q₀ (center b) = q₀ (old a) + weight (old a) (center b)
      rw [qCenter,qOld,skew (show G.Adj (center b) (old a) from e.symm),
        spoke b a ((D.adjacent_center _ _).mp e.symm)]
      abel
    · change q₀ (old b) = q₀ (center a) + weight (center a) (old b)
      rw [qOld,qCenter]
      exact spoke a b ((D.adjacent_center _ _).mp e)
    · exact (D.adjacent_centers _ _ e).elim
  refine ⟨fun v => q₀ v + (initial - q₀ root),?_,?_⟩
  · change q₀ root + (initial - q₀ root) = initial
    abel
  · intro u v e
    change q₀ v + (initial - q₀ root) = q₀ u + (initial - q₀ root) + weight u v
    rw [qValid e]
    abel

end NearEuler.PlaneFan
