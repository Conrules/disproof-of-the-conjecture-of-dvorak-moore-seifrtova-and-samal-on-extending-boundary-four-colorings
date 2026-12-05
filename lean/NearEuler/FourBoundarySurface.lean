import NearEuler.Surface
import NearEuler.CircularLink
import NearEuler.FourBoundary

namespace NearEuler.SphericalPolygonMap

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F] {G : SimpleGraph V}
variable (M : SphericalPolygonMap G E F)

/-- A bounded face of the spherical polygon presentation. -/
abbrev InteriorFace := { f : F // f ≠ M.exterior }

private def endpointOf (v : V) (e : E) : Prop := v = M.source e ∨ v = M.target e

private def edgeOf (f : F) (e : E) : Prop := f = M.firstFace e ∨ f = M.secondFace e

private def vertexLink (v : V) : SimpleGraph (E ⊕ F) :=
  linkGraph (fun e f => M.endpointOf v e ∧ M.edgeOf f e)

private theorem link_degree_two (v : V) : LinkDegreeTwo (M.vertexLink v) := by
  rintro (e | f) support
  · obtain ⟨w, adj⟩ := support
    rcases w with _ | h
    · exact adj.elim
    have inc : M.endpointOf v e := adj.1
    refine ⟨.inr (M.firstFace e), .inr (M.secondFace e),
      fun eq => M.faces_distinct e (Sum.inr.inj eq), ?_⟩
    ext p
    cases p with
    | inl b =>
      change False ↔ Sum.inl b ∈ ({Sum.inr (M.firstFace e), Sum.inr (M.secondFace e)} : Set (E ⊕ F))
      simp
    | inr g =>
      change (M.endpointOf v e ∧ M.edgeOf g e) ↔
        Sum.inr g ∈ ({Sum.inr (M.firstFace e), Sum.inr (M.secondFace e)} : Set (E ⊕ F))
      simp [inc, edgeOf]
  · obtain ⟨w, adj⟩ := support
    rcases w with e | _
    · have on := M.edge_onFace f e v adj.1 adj.2
      obtain ⟨a,b,ab,read⟩ := (M.face_incidence f v).mp on
      refine ⟨.inl a, .inl b, fun eq => ab (Sum.inl.inj eq), ?_⟩
      ext p
      cases p with
      | inl g =>
        change (M.endpointOf v g ∧ M.edgeOf f g) ↔ Sum.inl g ∈ ({Sum.inl a, Sum.inl b} : Set (E ⊕ F))
        simpa [endpointOf, edgeOf] using read g
      | inr h =>
        change False ↔ Sum.inr h ∈ ({Sum.inl a, Sum.inl b} : Set (E ⊕ F))
        simp
    · exact adj.elim

private theorem face_in_link_support {v : V} {f : F} (on : M.onFace f v) :
    Sum.inr f ∈ (M.vertexLink v).support := by
  obtain ⟨a, b, _, hn⟩ := (M.face_incidence f v).mp on
  exact ⟨Sum.inl a, (hn a).mpr (Or.inl rfl)⟩

private noncomputable def edgeInterior (e : E) : M.InteriorFace := by
  classical
  by_cases first : M.firstFace e = M.exterior
  · exact ⟨M.secondFace e, fun eq => M.faces_distinct e (first.trans eq.symm)⟩
  · exact ⟨M.firstFace e, first⟩

private theorem edgeInterior_has (e : E) : M.edgeOf (M.edgeInterior e).val e := by
  classical
  unfold edgeInterior
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Two bounded faces are consecutive if they have an edge in common. -/
def shareMapEdge (a b : M.InteriorFace) : Prop :=
  ∃ e : E, M.edgeOf a.val e ∧ M.edgeOf b.val e

private noncomputable def linkProjection
    (p : {q : E ⊕ F // q ≠ Sum.inr M.exterior}) : M.InteriorFace :=
  match p with
  | ⟨.inl e, _⟩ => M.edgeInterior e
  | ⟨.inr f, hf⟩ => ⟨f, fun eq => hf (congrArg Sum.inr eq)⟩

private theorem link_projection_step (v : V)
    {a b : {q : E ⊕ F // q ≠ Sum.inr M.exterior}}
    (h : ((M.vertexLink v).induce {Sum.inr M.exterior}ᶜ).Adj a b) :
    M.shareMapEdge (M.linkProjection a) (M.linkProjection b) := by
  rcases a with ⟨e | f, eh⟩ <;> rcases b with ⟨d | g, dh⟩
  · exact h.elim
  · exact ⟨e, M.edgeInterior_has e, h.2⟩
  · exact ⟨d, h.2, M.edgeInterior_has d⟩
  · exact h.elim

private theorem local_face_reachable {v : V} {a b : M.InteriorFace}
    (ha : M.onFace a.val v) (hb : M.onFace b.val v) :
    Relation.ReflTransGen M.shareMapEdge a b := by
  have lr : (M.vertexLink v).Reachable (.inr a.val) (.inr b.val) :=
    M.link_connected v _ _ (M.face_in_link_support ha) (M.face_in_link_support hb)
  obtain ⟨w⟩ := circular_link_reachable_delete (M.link_degree_two v)
    (fun eq => a.property (Sum.inr.inj eq)) (fun eq => b.property (Sum.inr.inj eq)) lr
  have transfer {p q : {t : E ⊕ F // t ≠ Sum.inr M.exterior}}
      (w : ((M.vertexLink v).induce {Sum.inr M.exterior}ᶜ).Walk p q) :
      Relation.ReflTransGen M.shareMapEdge (M.linkProjection p) (M.linkProjection q) := by
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | cons h _ ih => exact Relation.ReflTransGen.head (M.link_projection_step v h) ih
  exact transfer w

/-- The bounded face dual is connected. At each vertex the exterior deletes
at most one node of the circular link, so a primal walk can be lifted to
a chain of bounded faces. -/
theorem interior_faces_connected (a b : M.InteriorFace) :
    Relation.ReflTransGen M.shareMapEdge a b := by
  obtain ⟨x,hx⟩ := M.face_nonempty a.val
  obtain ⟨y,hy⟩ := M.face_nonempty b.val
  obtain ⟨w⟩ := M.graph_connected.preconnected x y
  have liftWalk {u v : V} (w : G.Walk u v) :
      ∀ a b : M.InteriorFace, M.onFace a.val u → M.onFace b.val v →
        Relation.ReflTransGen M.shareMapEdge a b := by
    induction w with
    | nil =>
      intro a b ha hb
      exact M.local_face_reachable ha hb
    | @cons u t v adj _ ih =>
      intro a b ha hb
      obtain ⟨e,_,hu,ht⟩ := (M.graph_edges u t).mp adj
      let f := M.edgeInterior e
      have edge := M.edgeInterior_has e
      exact (M.local_face_reachable ha (M.edge_onFace f.val e u hu edge)).trans
        (ih f b (M.edge_onFace f.val e t ht edge) hb)
  exact liftWalk w a b hx hy

private theorem other_endpoint {e : E} {v : V} (atV : M.endpointOf v e) :
    ∃ w, v ≠ w ∧ ((v = M.source e ∧ w = M.target e) ∨
      (v = M.target e ∧ w = M.source e)) := by
  rcases atV with h | h
  · exact ⟨M.target e, h.symm ▸ M.ends_distinct e, Or.inl ⟨h,rfl⟩⟩
  · exact ⟨M.source e, h.symm ▸ (M.ends_distinct e).symm, Or.inr ⟨h,rfl⟩⟩

theorem face_edge_of_three {f : F} (size : ({v | M.onFace f v} : Set V).ncard = 3)
    {v w : V} (hv : M.onFace f v) (hw : M.onFace f w) (ne : v ≠ w) :
    ∃ e : E, (f = M.firstFace e ∨ f = M.secondFace e) ∧
      (v = M.source e ∨ v = M.target e) ∧ (w = M.source e ∨ w = M.target e) := by
  obtain ⟨a,b,hab,d⟩ := (M.face_incidence f v).mp hv
  have ha := (d a).mpr (Or.inl rfl)
  have hb := (d b).mpr (Or.inr rfl)
  obtain ⟨x,hvx,ax⟩ := M.other_endpoint ha.1
  obtain ⟨y,hvy,by'⟩ := M.other_endpoint hb.1
  have epX : M.endpointOf x a := ax.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have epY : M.endpointOf y b := by'.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have xy : x ≠ y := by
    intro eq
    subst y
    apply hab
    apply M.edges_unique
    rcases ax with ⟨va,xa⟩ | ⟨va,xa⟩ <;> rcases by' with ⟨vb,xb⟩ | ⟨vb,xb⟩
    · exact Or.inl ⟨va.symm.trans vb, xa.symm.trans xb⟩
    · exact Or.inr ⟨va.symm.trans vb, xa.symm.trans xb⟩
    · exact Or.inr ⟨xa.symm.trans xb, va.symm.trans vb⟩
    · exact Or.inl ⟨xa.symm.trans xb, va.symm.trans vb⟩
  have xOn := M.edge_onFace f a x epX ha.2
  have yOn := M.edge_onFace f b y epY hb.2
  have sub : ({v,x,y} : Set V) ⊆ {u | M.onFace f u} := by
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact hv
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact xOn
    · exact Set.mem_singleton_iff.mp hu ▸ yOn
  have card : ({v,x,y} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (show v ∉ ({x,y} : Set V) by simp [hvx,hvy]),
      Set.ncard_pair xy]
  have all := Set.eq_of_subset_of_ncard_le sub (by rw [size,card])
  have hw' : w ∈ ({v,x,y} : Set V) := all.symm ▸ (show w ∈ {u | M.onFace f u} from hw)
  rcases Set.mem_insert_iff.mp hw' with h | h
  · exact (ne h.symm).elim
  rcases Set.mem_insert_iff.mp h with h | h
  · subst w
    exact ⟨a,ha.2,ha.1,epX⟩
  · have eq : w = y := Set.mem_singleton_iff.mp h
    subst w
    exact ⟨b,hb.2,hb.1,epY⟩

private theorem face_adjacent_of_three {f : F} (size : ({v | M.onFace f v} : Set V).ncard = 3)
    {v w : V} (hv : M.onFace f v) (hw : M.onFace f w) (ne : v ≠ w) : G.Adj v w := by
  obtain ⟨e,_,left,right⟩ := M.face_edge_of_three size hv hw ne
  exact (M.graph_edges _ _).mpr ⟨e,ne,left,right⟩

/-- The three vertices of a bounded polygon of size three form its triangle. -/
noncomputable def hueTriangle {f : F} (size : ({v | M.onFace f v} : Set V).ncard = 3) :
    HueTriangle G := by
  classical
  let S : Set V := {v | M.onFace f v}
  let _ : Fintype S := Fintype.ofFinite S
  let code := (Fintype.equivFinOfCardEq (show Fintype.card S = 3 by
    rw [Set.fintypeCard_eq_ncard]
    exact size)).symm
  refine ⟨fun i => (code i).val, ?_⟩
  intro i j ne
  exact M.face_adjacent_of_three size (code i).property (code j).property
    (fun eq => ne (code.injective (Subtype.ext eq)))

theorem mem_hueTriangle {f : F} (size : ({v | M.onFace f v} : Set V).ncard = 3)
    (v : V) : v ∈ (M.hueTriangle size).vertices ↔ M.onFace f v := by
  classical
  let S : Set V := {v | M.onFace f v}
  let _ : Fintype S := Fintype.ofFinite S
  let code := (Fintype.equivFinOfCardEq (show Fintype.card S = 3 by
    rw [Set.fintypeCard_eq_ncard]
    exact size)).symm
  change (∃ i : Fin 3, (code i).val = v) ↔ M.onFace f v
  constructor
  · rintro ⟨i,rfl⟩
    exact (code i).property
  · intro hv
    exact ⟨code.symm ⟨v,hv⟩, congrArg Subtype.val (code.apply_symm_apply ⟨v,hv⟩)⟩

private theorem boundary_vertex_has_interior_face {n : Nat} (C : Boundary G n) (i : Fin n) :
    ∃ f : M.InteriorFace, M.onFace f.val (C.label i) := by
  obtain ⟨e,_,hi,_⟩ := (M.graph_edges _ _).mp (C.edge i)
  exact ⟨M.edgeInterior e, M.edge_onFace _ _ _ hi (M.edgeInterior_has e)⟩

/-- Bounded triangles provide the connected hue cover of the four-cycle. -/
noncomputable def fourBoundaryTriangleCover (C : Boundary G 4)
    (triangular : ∀ f : M.InteriorFace, ({v | M.onFace f.val v} : Set V).ncard = 3) :
    HueTriangleCover G (Set.range C.label) := by
  classical
  let T (f : M.InteriorFace) := M.hueTriangle (triangular f)
  let start := (M.boundary_vertex_has_interior_face C 0).choose
  refine ⟨M.InteriorFace, T, start, ?_, ?_⟩
  · intro f
    have move {a b : M.InteriorFace} (e : M.shareMapEdge a b) :
        (T a).sharesEdge (T b) := by
      obtain ⟨edge, ha, hb⟩ := e
      let u := M.source edge
      let v := M.target edge
      have uEnd : M.endpointOf u edge := Or.inl rfl
      have vEnd : M.endpointOf v edge := Or.inr rfl
      exact ⟨u, v, M.ends_distinct edge,
        (M.mem_hueTriangle (triangular a) u).mpr (M.edge_onFace _ _ _ uEnd ha),
        (M.mem_hueTriangle (triangular a) v).mpr (M.edge_onFace _ _ _ vEnd ha),
        (M.mem_hueTriangle (triangular b) u).mpr (M.edge_onFace _ _ _ uEnd hb),
        (M.mem_hueTriangle (triangular b) v).mpr (M.edge_onFace _ _ _ vEnd hb)⟩
    induction M.interior_faces_connected start f with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ he ih => exact ih.tail (move he)
  · rintro _ ⟨i,rfl⟩
    obtain ⟨f,h⟩ := M.boundary_vertex_has_interior_face C i
    exact ⟨f, (M.mem_hueTriangle (triangular f) _).mpr h⟩

/-- Proposition 5.1 in the spherical polygon model, using exactly a
bipartite skeleton after independent interior deletion and triangular
bounded faces. The four-cycle may be the exterior boundary. -/
theorem four_boundary_extends {C : Boundary G 4} {h : G.Coloring Hue} {p : Fin 4 → Color}
    (triangular : ∀ f : M.InteriorFace, ({v | M.onFace f.val v} : Set V).ncard = 3)
    (U : Set V) (rimOutside : ∀ i, C.label i ∉ U) (indep : G.IsIndepSet U)
    (bipartite : (G.induce Uᶜ).Colorable 2) (viable : Viable C h p) : Extends C p :=
  four_boundary_extends_of_bipartite_skeleton U rimOutside indep bipartite
    (M.fourBoundaryTriangleCover C triangular) viable

end NearEuler.SphericalPolygonMap

