import NearEuler.Counterexamples

namespace NearEuler

def Boundary.Chordless {V : Type} {G : SimpleGraph V} {n : ℕ} (C : Boundary G n) : Prop :=
  ∀ ⦃a b⦄, a ∈ C.vertices → b ∈ C.vertices → G.Adj a b → C.edgeVertices a b

def Boundary.AtMostTwoOuterNeighbors {V : Type} {G : SimpleGraph V} {n : ℕ} (C : Boundary G n) : Prop :=
  ∀ v ∉ C.vertices, ({u | u ∈ C.vertices ∧ G.Adj v u} : Set V).ncard ≤ 2

namespace PlaneFan

variable {V W E F K : Type} [Fintype V] [Fintype E] [Fintype F]
  {H : SimpleGraph V} {S : SphericalPolygonMap H E F} {G : SimpleGraph W}
  {n : ℕ} {C : Boundary G n} (D : PlaneFan (K := K) S G C)

private def old (v : V) : W := D.labels (.inl v)

private theorem old_inj : Function.Injective D.old :=
  fun _ _ h => Sum.inl.inj (D.labels.injective h)

theorem old_on_boundary (v : V) : D.old v ∈ C.vertices ↔ v ∈ D.boundary.vertices := by
  constructor
  · rintro ⟨i,eq⟩
    exact ⟨i,D.old_inj ((D.boundary_label i).symm.trans eq)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,D.boundary_label i⟩

theorem center_off_boundary (f : K) : D.labels (.inr f) ∉ C.vertices := by
  rintro ⟨i,eq⟩
  rw [D.boundary_label] at eq
  exact Sum.inl_ne_inr (D.labels.injective eq)

private theorem boundary_pair (a b : V) :
    C.edgeVertices (D.old a) (D.old b) ↔ D.boundary.edgeVertices a b := by
  constructor
  · rintro ⟨i,⟨ha,hb⟩|⟨hb,ha⟩⟩
    · exact ⟨i,Or.inl ⟨D.old_inj (ha.trans (D.boundary_label i)),
        D.old_inj (hb.trans (D.boundary_label (next i)))⟩⟩
    · exact ⟨i,Or.inr ⟨D.old_inj (hb.trans (D.boundary_label i)),
        D.old_inj (ha.trans (D.boundary_label (next i)))⟩⟩
  · rintro ⟨i,⟨ha,hb⟩|⟨hb,ha⟩⟩
    · exact ⟨i,Or.inl ⟨(congrArg D.old ha).trans (D.boundary_label i).symm,
        (congrArg D.old hb).trans (D.boundary_label (next i)).symm⟩⟩
    · exact ⟨i,Or.inr ⟨(congrArg D.old hb).trans (D.boundary_label i).symm,
        (congrArg D.old ha).trans (D.boundary_label (next i)).symm⟩⟩

theorem chordless_iff : C.Chordless ↔ D.boundary.Chordless := by
  constructor
  · intro h a b ha hb edge
    exact (D.boundary_pair a b).mp
      (h ((D.old_on_boundary a).mpr ha) ((D.old_on_boundary b).mpr hb)
        ((D.adjacent_old a b).mpr edge))
  · intro h a b ha hb edge
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    rw [D.boundary_label i,D.boundary_label j] at edge ⊢
    exact (D.boundary_pair _ _).mpr
      (h ⟨i,rfl⟩ ⟨j,rfl⟩ ((D.adjacent_old _ _).mp edge))

private theorem boundary_count (z : W) (p : V → Prop)
    (agree : ∀ v, G.Adj z (D.old v) ↔ p v) :
    ({w | w ∈ C.vertices ∧ G.Adj z w} : Set W).ncard =
      ({v | v ∈ D.boundary.vertices ∧ p v} : Set V).ncard := by
  have image : D.old '' {v | v ∈ D.boundary.vertices ∧ p v} =
      {w | w ∈ C.vertices ∧ G.Adj z w} := by
    ext w
    constructor
    · rintro ⟨v,⟨rim,edge⟩,rfl⟩
      exact ⟨(D.old_on_boundary v).mpr rim,(agree v).mpr edge⟩
    · rintro ⟨⟨i,rfl⟩,edge⟩
      refine ⟨D.boundary.label i,⟨⟨i,rfl⟩,(agree _).mp ?_⟩,(D.boundary_label i).symm⟩
      rwa [D.boundary_label i] at edge
  rw [← image,Set.ncard_image_of_injective _ D.old_inj]

theorem outer_neighbors_iff : C.AtMostTwoOuterNeighbors ↔
    (D.boundary.AtMostTwoOuterNeighbors ∧
      ∀ f : K, ({v | v ∈ D.boundary.vertices ∧ S.onFace (D.bounded f).1 v} : Set V).ncard ≤ 2) := by
  constructor
  · intro bound
    constructor
    · intro v inside
      have h := bound (D.old v) (fun hm => inside ((D.old_on_boundary v).mp hm))
      rwa [D.boundary_count (D.old v) (H.Adj v) (D.adjacent_old v)] at h
    · intro f
      have h := bound (D.labels (.inr f)) (D.center_off_boundary f)
      rwa [D.boundary_count _ _ (D.adjacent_center f)] at h
  · rintro ⟨oldBound,centerBound⟩ z inside
    obtain ⟨v,rfl⟩ := D.labels.surjective z
    rcases v with v|f
    · change ({w | w ∈ C.vertices ∧ G.Adj (D.old v) w} : Set W).ncard ≤ 2
      rw [D.boundary_count (D.old v) (H.Adj v) (D.adjacent_old v)]
      exact oldBound v (fun h => inside ((D.old_on_boundary v).mpr h))
    · rw [D.boundary_count _ _ (D.adjacent_center f)]
      exact centerBound f

end PlaneFan
end NearEuler
