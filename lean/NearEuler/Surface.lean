import NearEuler.FaceConnectivity
import NearEuler.SimpleEdges

namespace NearEuler

def linkGraph {E F : Type} (corner : E → F → Prop) : SimpleGraph (E ⊕ F) where
  Adj a b := match a,b with
    | .inl e,.inr f | .inr f,.inl e => corner e f
    | .inl _,.inl _ | .inr _,.inr _ => False
  symm := ⟨by rintro (a|a) (b|b) h <;> exact h⟩
  loopless := ⟨by rintro (a|a) h <;> exact h⟩

/-- Polygonal combinatorial presentation of a cellular plane embedding.

Each polygon is a simple cycle and each edge glues two different polygons.
The link condition ensures a disk neighborhood at each vertex. A connected
closed surface of Euler characteristic two is a sphere; the distinguished
polygon gives the exterior face. This is the combinatorial sphere model of a
plane graph, with explicit vertex, edge and face incidence.
-/
structure SphericalPolygonMap {V : Type} [Fintype V] (G : SimpleGraph V)
    (E F : Type) [Fintype E] [Fintype F] where
  exterior : F
  source : E → V
  target : E → V
  firstFace : E → F
  secondFace : E → F
  onFace : F → V → Prop
  ends_distinct : ∀ e, source e ≠ target e
  edges_unique : ∀ e f, (source e = source f ∧ target e = target f) ∨
    (source e = target f ∧ target e = source f) → e = f
  graph_edges : ∀ u v, G.Adj u v ↔ ∃ e, u ≠ v ∧
    (u = source e ∨ u = target e) ∧ (v = source e ∨ v = target e)
  faces_distinct : ∀ e, firstFace e ≠ secondFace e
  face_nonempty : ∀ f, ∃ v, onFace f v
  edge_onFace : ∀ f e v, (v = source e ∨ v = target e) →
    (f = firstFace e ∨ f = secondFace e) → onFace f v
  face_incidence : ∀ f v, onFace f v ↔ ∃ a b : E, a ≠ b ∧ ∀ e,
    ((v = source e ∨ v = target e) ∧ (f = firstFace e ∨ f = secondFace e)) ↔ e = a ∨ e = b
  face_connected : ∀ f {u v}, onFace f u → onFace f v →
    Relation.ReflTransGen (fun u v => ∃ e, u ≠ v ∧
      (u = source e ∨ u = target e) ∧ (v = source e ∨ v = target e) ∧
      (f = firstFace e ∨ f = secondFace e)) u v
  link_connected : ∀ v, let link := linkGraph (fun e f =>
      (v = source e ∨ v = target e) ∧ (f = firstFace e ∨ f = secondFace e))
    ∀ a b, a ∈ link.support → b ∈ link.support → link.Reachable a b
  graph_connected : G.Connected
  euler : Fintype.card V + Fintype.card F = Fintype.card E + 2

namespace EarStrip.Parameters

variable (P : Parameters)

theorem edge_onFace {v : P.Vertex} (c : P.Corner v) {f : P.Face} {e : P.Edge}
    (inc : P.Incident e v) (edge : P.HasEdge f e) : P.OnFace f v := by
  apply (c.onFace f).mpr
  rcases (c.incident e).mp inc with h|h|h
  · subst e
    exact ((c.before_faces f).mp edge).imp id Or.inl
  · subst e
    exact ((c.after_faces f).mp edge).imp id Or.inr
  · exact Or.inr (((c.three h).2.2.2 f).mp edge)

theorem incident_at_face {v : P.Vertex} (c : P.Corner v) (f : P.Face) :
    P.OnFace f v ↔ ∃ a b : P.Edge, a ≠ b ∧ ∀ e,
      (P.Incident e v ∧ P.HasEdge f e) ↔ e = a ∨ e = b := by
  have before := c.before_faces f
  have after := c.after_faces f
  rw [c.onFace]
  cases hx : c.extra with
  | none =>
    have same := c.two hx
    rw [← same] at after ⊢
    constructor
    · intro on
      refine ⟨c.before,c.after,c.different,?_⟩
      intro e
      rw [c.incident e]
      simp only [hx, reduceCtorEq, or_false]
      constructor
      · exact And.left
      · rintro (rfl|rfl)
        · exact ⟨Or.inl rfl,before.mpr (by tauto)⟩
        · exact ⟨Or.inr rfl,after.mpr (by tauto)⟩
    · rintro ⟨a,b,ab,describe⟩
      have ⟨hI,hF⟩ := (describe a).mpr (Or.inl rfl)
      rw [c.incident,hx] at hI
      rcases hI with ha|ha|ha
      · subst a
        exact (before.mp hF).imp id Or.inl
      · subst a
        exact (after.mp hF).imp id Or.inl
      · cases ha
  | some x =>
    obtain ⟨xl,xr,lr,third⟩ := c.three hx
    have extra := third f
    constructor
    · rintro (rfl|rfl|rfl)
      · refine ⟨c.before,c.after,c.different,?_⟩
        intro e
        rw [c.incident e,hx]
        simp only [Option.some.injEq]
        constructor
        · rintro ⟨rfl|rfl|rfl,eF⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact False.elim ((extra.mp eF).elim (fun h => c.left_ne h.symm)
              (fun h => c.right_ne h.symm))
        · rintro (rfl|rfl)
          · exact ⟨Or.inl rfl,before.mpr (Or.inl rfl)⟩
          · exact ⟨Or.inr (Or.inl rfl),after.mpr (Or.inl rfl)⟩
      · refine ⟨c.before,x,xl.symm,?_⟩
        intro e
        rw [c.incident e,hx]
        simp only [Option.some.injEq]
        constructor
        · rintro ⟨rfl|rfl|rfl,eF⟩
          · exact Or.inl rfl
          · exact False.elim ((after.mp eF).elim c.left_ne lr)
          · exact Or.inr rfl
        · rintro (rfl|rfl)
          · exact ⟨Or.inl rfl,before.mpr (Or.inr rfl)⟩
          · exact ⟨Or.inr (Or.inr rfl),extra.mpr (Or.inl rfl)⟩
      · refine ⟨c.after,x,xr.symm,?_⟩
        intro e
        rw [c.incident e,hx]
        simp only [Option.some.injEq]
        constructor
        · rintro ⟨rfl|rfl|rfl,eF⟩
          · exact False.elim ((before.mp eF).elim c.right_ne lr.symm)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl|rfl)
          · exact ⟨Or.inr (Or.inl rfl),after.mpr (Or.inr rfl)⟩
          · exact ⟨Or.inr (Or.inr rfl),extra.mpr (Or.inr rfl)⟩
    · rintro ⟨a,b,ab,describe⟩
      have ⟨hI,hF⟩ := (describe a).mpr (Or.inl rfl)
      rw [c.incident,hx] at hI
      rcases hI with ha|ha|ha
      · subst a
        exact (before.mp hF).imp id Or.inl
      · subst a
        exact (after.mp hF).imp id Or.inr
      · have e := Option.some.inj ha
        subst a
        exact Or.inr (extra.mp hF)

def linkAt (v : P.Vertex) : SimpleGraph (P.Edge ⊕ P.Face) :=
  linkGraph (fun e f => P.Incident e v ∧ P.HasEdge f e)

theorem linkAt_reachable (v : P.Vertex) {a b : P.Edge ⊕ P.Face}
    (ha : a ∈ (P.linkAt v).support) (hb : b ∈ (P.linkAt v).support) :
    (P.linkAt v).Reachable a b := by
  let c := P.corner v
  let origin : P.Edge ⊕ P.Face := .inr c.between
  have connect (node : P.Edge ⊕ P.Face) (h : node ∈ (P.linkAt v).support) :
      (P.linkAt v).Reachable origin node := by
    have atBefore : P.Incident c.before v := (c.incident _).mpr (Or.inl rfl)
    have atAfter : P.Incident c.after v := (c.incident _).mpr (Or.inr (Or.inl rfl))
    have toBefore : (P.linkAt v).Reachable origin (.inl c.before) :=
      SimpleGraph.Adj.reachable ⟨atBefore,(c.before_faces _).mpr (Or.inl rfl)⟩
    have toAfter : (P.linkAt v).Reachable origin (.inl c.after) :=
      SimpleGraph.Adj.reachable ⟨atAfter,(c.after_faces _).mpr (Or.inl rfl)⟩
    have toLeft : (P.linkAt v).Reachable origin (.inr c.left) :=
      toBefore.trans (SimpleGraph.Adj.reachable ⟨atBefore,(c.before_faces _).mpr (Or.inr rfl)⟩)
    have toRight : (P.linkAt v).Reachable origin (.inr c.right) :=
      toAfter.trans (SimpleGraph.Adj.reachable ⟨atAfter,(c.after_faces _).mpr (Or.inr rfl)⟩)
    rcases node with e|f
    · obtain ⟨q,hq⟩ := h
      rcases q with _|t
      · exact False.elim hq
      · have hI : P.Incident e v := hq.1
        rcases (c.incident _).mp hI with h|h|h
        · exact h ▸ toBefore
        · exact h ▸ toAfter
        · exact toLeft.trans (SimpleGraph.Adj.reachable ⟨hI,((c.three h).2.2.2 _).mpr (Or.inl rfl)⟩)
    · obtain ⟨q,hq⟩ := h
      rcases q with e|_
      · have sides : f = c.between ∨ f = c.left ∨ f = c.right := by
          have hit : P.Incident e v ∧ P.HasEdge f e := hq
          rcases (c.incident _).mp hit.1 with eq|eq|eq
          · rw [eq] at hit
            exact ((c.before_faces f).mp hit.2).imp id Or.inl
          · rw [eq] at hit
            exact ((c.after_faces f).mp hit.2).imp id Or.inr
          · exact Or.inr (((c.three eq).2.2.2 f).mp hit.2)
        rcases sides with eq|eq|eq
        · subst f
          exact SimpleGraph.Reachable.refl _
        · exact eq ▸ toLeft
        · exact eq ▸ toRight
      · exact False.elim hq
  exact (connect a ha).symm.trans (connect b hb)

theorem face_nonempty (f : P.Face) : ∃ v, P.OnFace f v := by
  rcases f with _ | (b|j)
  · exact ⟨P.start,⟨⟨0,by have := P.perimeter_large; omega⟩,rfl⟩⟩
  · cases b
    · exact ⟨P.start,by change 0 ≤ 3; omega⟩
    · exact ⟨P.start,Or.inl rfl⟩
  · exact ⟨P.attachVertex j,⟨⟨0,by omega⟩,P.ear_at_zero j⟩⟩

theorem graph_connected : P.graph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable P.graph).mpr
  refine ⟨P.start,?_⟩
  intro w
  rcases w with i | (k | ⟨j,k⟩)
  · exact (P.reachable_in_face P.exterior
      (show P.OnFace P.exterior P.start from ⟨⟨0,by have := P.perimeter_large; omega⟩,rfl⟩)
      (show P.OnFace P.exterior (P.rim i) from ⟨i,rfl⟩)).mono (P.faceGraph_le _)
  · exact (P.reachable_in_face P.smallFace
      (show P.OnFace P.smallFace P.start from by change 0≤3; omega)
      (show P.OnFace P.smallFace (P.onSpine k) from trivial)).mono (P.faceGraph_le _)
  · exact (P.reachable_in_face P.wideFace
      (show P.OnFace P.wideFace P.start from Or.inl rfl)
      (show P.OnFace P.wideFace (P.onEar j k) from trivial)).mono (P.faceGraph_le _)

theorem euler : Fintype.card P.Vertex + Fintype.card P.Face = Fintype.card P.Edge + 2 := by
  simp [Fintype.card_sum,Fintype.card_prod]
  have two : 0 < P.spineLength := by unfold spineLength; omega
  have ear : 0 < P.earLength := by unfold earLength; omega
  have h : P.faces * (P.earLength-1) + P.faces = P.faces * P.earLength := by
    rw [← Nat.mul_succ, show (P.earLength-1).succ = P.earLength by omega]
  omega

noncomputable def spherical : SphericalPolygonMap P.graph P.Edge P.Face where
  exterior := P.exterior
  source := P.source
  target := P.target
  firstFace := P.firstFace
  secondFace := P.secondFace
  onFace := P.OnFace
  ends_distinct := P.source_ne_target
  edges_unique := fun _ _ h => P.simple_edge_labels h
  graph_edges := fun u v => P.graph_edges.trans (by
    constructor
    · rintro ⟨e,hu,hv,ne⟩; exact ⟨e,ne,hu,hv⟩
    · rintro ⟨e,ne,hu,hv⟩; exact ⟨e,hu,hv,ne⟩)
  faces_distinct := P.two_faces_distinct
  face_nonempty := P.face_nonempty
  edge_onFace := fun _ _ v => P.edge_onFace (P.corner v)
  face_incidence := fun f v => P.incident_at_face (P.corner v) f
  face_connected := by
    intro f u v hu hv
    obtain ⟨w⟩ := P.reachable_in_face f hu hv
    clear hu hv
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | cons a p ih =>
      refine Relation.ReflTransGen.head ?_ ih
      obtain ⟨e,ef,eu,ev,ne⟩ := a
      exact ⟨e,ne,eu,ev,ef⟩
  link_connected := fun v _ _ => P.linkAt_reachable v
  graph_connected := P.graph_connected
  euler := P.euler

end EarStrip.Parameters
end NearEuler
