import NearEuler.FourBoundarySurface
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace NearEuler.SphericalPolygonMap

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable {G : SimpleGraph V} (M : SphericalPolygonMap G E F)

def faceEdge (f : F) (e : E) : Prop := f = M.firstFace e ∨ f = M.secondFace e

/-- Exactly the boundary edges of a polygon, keeping the ambient vertex type. -/
def polygon (f : F) : SimpleGraph V where
  Adj u v := ∃ e, u ≠ v ∧
    (u = M.source e ∨ u = M.target e) ∧ (v = M.source e ∨ v = M.target e) ∧ M.faceEdge f e
  symm := ⟨by rintro u v ⟨e,ne,a,b,h⟩; exact ⟨e,ne.symm,b,a,h⟩⟩
  loopless := ⟨by rintro v ⟨e,ne,_,_,_⟩; exact ne rfl⟩

theorem polygon_le (f : F) : M.polygon f ≤ G :=
  fun _ _ ⟨e,ne,x,y,_⟩ => (M.graph_edges _ _).mpr ⟨e,ne,x,y⟩

theorem polygon_fromLabel {f : F} {e : E} (fy : M.faceEdge f e) :
    (M.polygon f).Adj (M.source e) (M.target e) :=
  ⟨e,M.ends_distinct e,Or.inl rfl,Or.inr rfl,fy⟩

private theorem endpoint {e : E} {x : V} (on : x = M.source e ∨ x = M.target e) :
    ∃ y, x ≠ y ∧ ((x = M.source e ∧ y = M.target e) ∨ (x = M.target e ∧ y = M.source e)) := by
  rcases on with h|h
  · exact ⟨M.target e,h.symm ▸ M.ends_distinct e,Or.inl ⟨h,rfl⟩⟩
  · exact ⟨M.source e,h.symm ▸ (M.ends_distinct e).symm,Or.inr ⟨h,rfl⟩⟩

theorem polygon_cycles (f : F) : (M.polygon f).IsCycles := by
  classical
  intro v nonempty
  obtain ⟨w,e,_,u,vw,lab⟩ := nonempty
  obtain ⟨a,b,ab,codes⟩ := (M.face_incidence f v).mp (M.edge_onFace f e v u lab)
  have aCode := (codes a).mpr (Or.inl rfl)
  have bCode := (codes b).mpr (Or.inr rfl)
  obtain ⟨x,neX,xCode⟩ := M.endpoint aCode.1
  obtain ⟨y,neY,yCode⟩ := M.endpoint bCode.1
  have xBelongs : (M.polygon f).Adj v x := by
    refine ⟨a,neX,aCode.1,?_,aCode.2⟩
    rcases xCode with h|h
    · exact Or.inr h.2
    · exact Or.inl h.2
  have yBelongs : (M.polygon f).Adj v y := by
    refine ⟨b,neY,bCode.1,?_,bCode.2⟩
    rcases yCode with h|h
    · exact Or.inr h.2
    · exact Or.inl h.2
  have distinct : x ≠ y := by
    intro same
    subst y
    apply ab
    apply M.edges_unique
    rcases xCode with ⟨va,xa⟩|⟨va,xa⟩ <;> rcases yCode with ⟨vb,xb⟩|⟨vb,xb⟩
    · exact Or.inl ⟨va.symm.trans vb,xa.symm.trans xb⟩
    · exact Or.inr ⟨va.symm.trans vb,xa.symm.trans xb⟩
    · exact Or.inr ⟨xa.symm.trans xb,va.symm.trans vb⟩
    · exact Or.inl ⟨xa.symm.trans xb,va.symm.trans vb⟩
  have exact_set : (M.polygon f).neighborSet v = {x,y} := by
    ext z
    constructor
    · rintro ⟨d,ne,hd,hz,hf⟩
      rcases (codes d).mp ⟨hd,hf⟩ with rfl | rfl
      · have same : z = x := by
          rcases xCode with ⟨r,s⟩|⟨r,s⟩ <;> rcases hz with hz|hz
          · exact (ne (r.trans hz.symm)).elim
          · exact hz.trans s.symm
          · exact hz.trans s.symm
          · exact (ne (r.trans hz.symm)).elim
        exact Set.mem_insert_iff.mpr (Or.inl same)
      · have same : z = y := by
          rcases yCode with ⟨r,s⟩|⟨r,s⟩ <;> rcases hz with hz|hz
          · exact (ne (r.trans hz.symm)).elim
          · exact hz.trans s.symm
          · exact hz.trans s.symm
          · exact (ne (r.trans hz.symm)).elim
        exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr same))
    · intro h
      rcases Set.mem_insert_iff.mp h with eq|eq
      · exact eq.symm ▸ xBelongs
      · exact (Set.mem_singleton_iff.mp eq).symm ▸ yBelongs
  rw [exact_set,Set.ncard_pair distinct]

theorem polygon_reachable {f : F} {u v : V} (hu : M.onFace f u) (hv : M.onFace f v) :
    (M.polygon f).Reachable u v := by
  have path := M.face_connected f hu hv
  clear hu hv
  induction path with
  | refl => exact SimpleGraph.Reachable.rfl
  | tail a e ih => exact ih.trans (SimpleGraph.Adj.reachable e)

theorem polygon_avoids_edge {f : F} {e : E} (on : M.faceEdge f e) :
    ((M.polygon f).deleteEdges {s(M.source e,M.target e)}).Reachable (M.source e) (M.target e) :=
  (M.polygon_cycles f).reachable_deleteEdges (M.polygon_fromLabel on)

end NearEuler.SphericalPolygonMap
