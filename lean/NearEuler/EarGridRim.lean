import NearEuler.EarGridMap
import NearEuler.Strengthened

noncomputable section

namespace NearEuler.EarGrid

open EarStrip

variable (P : Parameters)

theorem edge_injective : Function.Injective (edge P) :=
  fun _ _ eq => Sum.inl.inj (Sum.inl.inj (Sum.inl.inj eq))

theorem old_face_edges (f : P.Face) (s : f ≠ P.smallFace) (l : f ≠ P.wideFace) (a : BaseE P) :
    (M₂ P).faceEdge (face P f s l) a ↔ ∃ e, a = edge P e ∧ P.HasEdge f e := by
  rcases a with ((e|⟨⟩)|v)|v
  · change FaceCone.Side (M₁ P) (long₁ P) (.inl (.inl (.inl e))) (face P f s l) ↔ _
    unfold face
    rw [FaceCone.side_old_old]
    change FaceCone.Side (M₀ P) (short P) (.inl (.inl e)) _ ↔ _
    rw [FaceCone.side_old_old]
    change (cut P).Side (.inl f) (.inl e) ↔ _
    rw [(cut P).side_unchanged s]
    simp [edge]; rfl
  · change FaceCone.Side (M₁ P) (long₁ P) (.inl (.inl (.inr ()))) (face P f s l) ↔ _
    unfold face
    rw [FaceCone.side_old_old]
    change FaceCone.Side (M₀ P) (short P) (.inl (.inr ())) _ ↔ _
    rw [FaceCone.side_old_old]
    change (cut P).Side (.inl f) FaceCut.chord ↔ _
    simp [edge,(cut P).chord_not_unchanged s]
  · change FaceCone.Side (M₁ P) (long₁ P) (.inl (.inr v)) (face P f s l) ↔ _
    unfold face
    rw [FaceCone.side_old_old]
    change FaceCone.Side (M₀ P) (short P) (.inr v) _ ↔ _
    simp [edge, FaceCone.side_spoke_old]
  · change FaceCone.Side (M₁ P) (long₁ P) (.inr v) (face P f s l) ↔ _
    unfold face
    simp [edge, FaceCone.side_spoke_old]

theorem old_face_vertices (f : P.Face) (s : f ≠ P.smallFace) (l : f ≠ P.wideFace) (x : V P) :
    (S P).onFace (face P f s l) x ↔ ∃ v, old P v = x ∧ P.OnFace f v := by
  constructor
  · intro on
    rcases x with (((v|⟨⟩)|⟨⟩)|⟨a,i⟩)
    · exact ⟨v,rfl,(cut P).on_unchanged s v |>.mp on⟩
    · cases on
    · cases on
    · change (M₂ P).faceEdge (face P f s l) a at on
      obtain ⟨e,rfl,_⟩ := (old_face_edges P f s l a).mp on
      exact i.elim0
  · rintro ⟨v,rfl,on⟩
    exact (cut P).on_unchanged s v |>.mpr on

theorem ext_eq : (S P).exterior =
    face P P.exterior (fun h => by cases h) (fun h => by cases h) := rfl

theorem outer_vertices (v : V P) : (S P).onFace (S P).exterior v ↔ v ∈ (boundary P).vertices := by
  rw [ext_eq,old_face_vertices]
  constructor
  · rintro ⟨u,rfl,on⟩
    obtain ⟨i,rfl⟩ : ∃ i, P.rim i = u := (show u ∈ P.outer.vertices from on)
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨P.rim i,rfl,⟨i,rfl⟩⟩

def oldEdge (e : P.Edge) : E P := EdgeInflation.initial (extra P) (edge P e)

theorem oldEdge_injective : Function.Injective (oldEdge P) :=
  fun _ _ eq => edge_injective P (congrArg Sigma.fst eq)

theorem oldEdge_face (f : P.Face) (s : f ≠ P.smallFace) (l : f ≠ P.wideFace) (e : P.Edge) :
    (S P).faceEdge (face P f s l) (oldEdge P e) ↔ P.HasEdge f e := by
  change (M₂ P).faceEdge (face P f s l) (edge P e) ↔ _
  rw [old_face_edges]
  constructor
  · rintro ⟨x,eq,h⟩
    exact (edge_injective P eq).symm ▸ h
  · exact fun h => ⟨e,rfl,h⟩

@[simp] theorem oldEdge_source (e : P.Edge) : (S P).source (oldEdge P e) = old P (P.source e) :=
  EdgeInflation.pathAt_zero (M₂ P) (extra P) (edge P e)

@[simp] theorem oldEdge_target (e : P.Edge) : (S P).target (oldEdge P e) = old P (P.target e) :=
  EdgeInflation.pathAt_last (M₂ P) (extra P) (edge P e)

theorem outer_edges (a : E P) :
    (S P).faceEdge (S P).exterior a ↔
      (boundary P).edgeVertices ((S P).source a) ((S P).target a) := by
  constructor
  · rcases a with ⟨a,i⟩
    rw [ext_eq]
    intro on
    change (M₂ P).faceEdge _ a at on
    obtain ⟨e,rfl,side⟩ := (old_face_edges P _ _ _ a).mp on
    have eq : i = 0 := Fin.ext (by have hi : i.val < 1 := i.isLt; change i.val = 0; omega)
    subst i
    obtain ⟨j,h|h⟩ := (P.rimEquivalent_face e).mp side
    · exact ⟨j,Or.inl ⟨congrArg (old P) h.1,congrArg (old P) h.2⟩⟩
    · exact ⟨j,Or.inr ⟨congrArg (old P) h.1,congrArg (old P) h.2⟩⟩
  · rintro ⟨i,h⟩
    let r := oldEdge P (P.ringEdge i)
    have src : (S P).source r = (boundary P).label i := oldEdge_source P _
    have dst : (S P).target r = (boundary P).label (next i) := oldEdge_target P _
    rcases h with forward|reverse
    · have same : a = r := (S P).edges_unique a r
        (Or.inl ⟨forward.1.trans src.symm,forward.2.trans dst.symm⟩)
      rw [same,ext_eq,oldEdge_face]
      exact Or.inl rfl
    · have same : a = r := (S P).edges_unique a r
        (Or.inr ⟨reverse.2.trans dst.symm,reverse.1.trans src.symm⟩)
      rw [same,ext_eq,oldEdge_face]
      exact Or.inl rfl

theorem adj_base {u v : BaseV P} (adj : (H P).Adj (.inl u) (.inl v)) :
    ∃ a b, u = vertex P a ∧ v = vertex P b ∧ P.graph.Adj a b := by
  obtain ⟨e,sz,ends⟩ := (EdgeInflation.adj_old (M₂ P) (extra P)).mp adj
  rcases e with ((e|⟨⟩)|w)|w
  · rcases ends with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨P.source e,P.target e,a,b,P.source_target_adj e⟩
    · exact ⟨P.target e,P.source e,a,b,(P.source_target_adj e).symm⟩
  · have eq : 2 = 0 := sz
    omega
  · have := extra_first_spoke P w
    rw [sz] at this
    omega
  · have := extra_second_spoke P w
    rw [sz] at this
    omega

theorem old_adj_iff {u v : P.Vertex} : (H P).Adj (old P u) (old P v) ↔ P.graph.Adj u v := by
  constructor
  · intro adj
    obtain ⟨a,b,ha,hb,e⟩ := adj_base P adj
    exact (vertex_injective P ha).symm ▸ (vertex_injective P hb).symm ▸ e
  · exact old_adj P

theorem chordless : (boundary P).Chordless := by
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ adj
  have h := (old_adj_iff P).mp adj
  rcases P.rim_neighbors_without_paths i h ⟨j,rfl⟩ with a|a
  · exact ⟨previous i,Or.inr ⟨congrArg (old P) a,
      (congrArg (old P ∘ P.rim) (next_previous i)).symm⟩⟩
  · exact ⟨i,Or.inl ⟨rfl,congrArg (old P) a⟩⟩

end NearEuler.EarGrid

#print axioms NearEuler.EarGrid.outer_vertices
#print axioms NearEuler.EarGrid.outer_edges
#print axioms NearEuler.EarGrid.chordless
