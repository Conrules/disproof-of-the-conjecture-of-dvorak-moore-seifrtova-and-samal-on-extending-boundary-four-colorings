import NearEuler.Degrees

namespace NearEuler

/-- A triangulated disk obtained by replacing every non-exterior polygon
of a spherical polygon map with the cone on its boundary cycle.

The face center labels and adjacency field identify the resulting graph exactly.
The exterior polygon is kept, and a bounded triangle is specified by its
original face and a boundary edge of that face. -/
structure PlaneFan {V W E F K : Type} [Fintype V] [Fintype E] [Fintype F]
    {H : SimpleGraph V} (S : SphericalPolygonMap H E F)
    (G : SimpleGraph W) {n : Nat} (C : Boundary G n) where
  bounded : K ≃ {f : F // f ≠ S.exterior}
  labels : V ⊕ K ≃ W
  boundary : Boundary H n
  outer_vertices : ∀ v, S.onFace S.exterior v ↔ v ∈ boundary.vertices
  outer_edges : ∀ e, (S.exterior = S.firstFace e ∨ S.exterior = S.secondFace e) ↔
    ∃ i, (S.source e = boundary.label i ∧ S.target e = boundary.label (next i)) ∨
      (S.target e = boundary.label i ∧ S.source e = boundary.label (next i))
  boundary_label : ∀ i, C.label i = labels (.inl (boundary.label i))
  adjacent_old : ∀ x y, G.Adj (labels (.inl x)) (labels (.inl y)) ↔ H.Adj x y
  adjacent_center : ∀ f x, G.Adj (labels (.inr f)) (labels (.inl x)) ↔ S.onFace (bounded f).1 x
  adjacent_centers : ∀ f f', ¬ G.Adj (labels (.inr f)) (labels (.inr f'))

namespace PlaneFan

variable {V W E F K : Type} [Fintype V] [Fintype E] [Fintype F]
  {H : SimpleGraph V} {S : SphericalPolygonMap H E F} {G : SimpleGraph W}
  {n : Nat} {C : Boundary G n}

theorem bounded_triangle (D : PlaneFan (K := K) S G C) (f : K) (e : E)
    (edge : (D.bounded f).1 = S.firstFace e ∨ (D.bounded f).1 = S.secondFace e) :
    ∃ u v w : W, u = D.labels (.inl (S.source e)) ∧ v = D.labels (.inl (S.target e)) ∧
      w = D.labels (.inr f) ∧ G.Adj u v ∧ G.Adj w u ∧ G.Adj w v := by
  exact ⟨_,_,_,rfl,rfl,rfl,
    (D.adjacent_old _ _).mpr ((S.graph_edges _ _).mpr
      ⟨e,S.ends_distinct e,Or.inl rfl,Or.inr rfl⟩),
    (D.adjacent_center _ _).mpr (S.edge_onFace _ _ _ (Or.inl rfl) edge),
    (D.adjacent_center _ _).mpr (S.edge_onFace _ _ _ (Or.inr rfl) edge)⟩

theorem connected (D : PlaneFan (K := K) S G C) : G.Connected := by
  obtain ⟨origin,h⟩ := (SimpleGraph.connected_iff_exists_forall_reachable H).mp S.graph_connected
  let oldMap : H →g G := ⟨fun v => D.labels (.inl v), (D.adjacent_old _ _).mpr⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable G).mpr ⟨D.labels (.inl origin),?_⟩
  intro v
  obtain ⟨w,rfl⟩ := D.labels.surjective v
  rcases w with x|f
  · exact (h x).map oldMap
  · obtain ⟨x,hx⟩ := S.face_nonempty (D.bounded f).1
    exact ((h x).map oldMap).trans ((D.adjacent_center f x).mpr hx).symm.reachable

end PlaneFan

namespace EarStrip.Parameters

variable (P : Parameters)

theorem rimEquivalent_face (e : P.Edge) :
    P.HasEdge P.exterior e ↔
      ∃ i, (P.source e = P.rim i ∧ P.target e = P.rim (next i)) ∨
        (P.target e = P.rim i ∧ P.source e = P.rim (next i)) := by
  constructor
  · intro h
    rcases e with i|(i|⟨j,i⟩)
    · exact ⟨i,Or.inl ⟨rfl,rfl⟩⟩
    · change (P.exterior = P.smallFace ∨ P.exterior = P.farFace i) at h
      rcases h with h|h
      · cases h
      · cases hm : P.marker i <;> simp [farFace,hm,exterior,wideFace,pocket] at h
    · change (P.exterior = P.wideFace ∨ P.exterior = P.pocket j) at h
      simp [exterior,wideFace,pocket] at h
  · rintro ⟨i,hi|hi⟩
    · have same : P.SameEnds e (P.ringEdge i) := Or.inl hi
      rw [P.simple_edge_labels same]
      exact Or.inl rfl
    · have same : P.SameEnds e (P.ringEdge i) := Or.inr ⟨hi.2,hi.1⟩
      rw [P.simple_edge_labels same]
      exact Or.inl rfl

noncomputable def fan : PlaneFan (K := P.BoundedFace) P.spherical P.expanded P.rimExpanded where
  bounded :=
    { toFun := fun f => ⟨some f,fun h => by cases h⟩
      invFun := fun ⟨f,h⟩ => match f with | none => (h rfl).elim | some f => f
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨_|f,h⟩
        · exact (h rfl).elim
        · rfl }
  labels := Equiv.refl _
  boundary := P.outer
  outer_vertices := fun _ => Iff.rfl
  outer_edges := P.rimEquivalent_face
  boundary_label := fun _ => rfl
  adjacent_old := fun _ _ => Iff.rfl
  adjacent_center := fun _ _ => Iff.rfl
  adjacent_centers := fun _ _ h => h

end EarStrip.Parameters
end NearEuler
