import NearEuler.Stellation

namespace NearEuler.EarStrip.Parameters

variable (P : Parameters)

abbrev Edge := Fin P.perimeter ⊕ (Fin P.spineLength ⊕ (Fin P.faces × Fin P.earLength))

def ringEdge (i : Fin P.perimeter) : P.Edge := .inl i
def spineEdge (i : Fin P.spineLength) : P.Edge := .inr (.inl i)
def earEdge (j : Fin P.faces) (i : Fin P.earLength) : P.Edge := .inr (.inr (j,i))

def source : P.Edge → P.Vertex
  | .inl i => P.rim i
  | .inr (.inl i) => P.spineAt ⟨i.val,by have := i.isLt; omega⟩
  | .inr (.inr (j,i)) => P.earAt j ⟨i.val,by have := i.isLt; omega⟩

def target : P.Edge → P.Vertex
  | .inl i => P.rim (next i)
  | .inr (.inl i) => P.spineAt ⟨i.val+1,by have := i.isLt; omega⟩
  | .inr (.inr (j,i)) => P.earAt j ⟨i.val+1,by have := i.isLt; omega⟩

theorem source_target_adj (e : P.Edge) : P.graph.Adj (P.source e) (P.target e) := by
  rcases e with i | (i | ⟨j,i⟩)
  · exact P.outer.edge i
  · exact P.spine_step i
  · exact P.ear_step j i

theorem source_ne_target (e : P.Edge) : P.source e ≠ P.target e :=
  (P.source_target_adj e).ne

def Incident (e : P.Edge) (v : P.Vertex) : Prop := v = P.source e ∨ v = P.target e

instance : DecidableRel P.Incident := fun e v =>
  show Decidable (v = P.source e ∨ v = P.target e) from inferInstance

theorem graph_edges {u v : P.Vertex} :
    P.graph.Adj u v ↔ ∃ e, P.Incident e u ∧ P.Incident e v ∧ u ≠ v := by
  constructor
  · intro adj
    have ne := adj.ne
    rcases adj with ⟨i,h | h⟩ | ⟨a,b,steps,rfl,rfl⟩ | ⟨j,a,b,steps,rfl,rfl⟩
    · exact ⟨P.ringEdge i,Or.inl h.1,Or.inr h.2,ne⟩
    · exact ⟨P.ringEdge i,Or.inr h.2,Or.inl h.1,ne⟩
    · have ha := a.isLt
      have hb := b.isLt
      rcases steps with h | h
      · have below : a.val < P.spineLength := by omega
        refine ⟨P.spineEdge ⟨a.val,below⟩, Or.inl rfl, Or.inr ?_, ne⟩
        exact congrArg P.spineAt (Fin.ext h.symm)
      · have below : b.val < P.spineLength := by omega
        refine ⟨P.spineEdge ⟨b.val,below⟩, Or.inr ?_, Or.inl rfl, ne⟩
        exact congrArg P.spineAt (Fin.ext h.symm)
    · have ha := a.isLt
      have hb := b.isLt
      rcases steps with h | h
      · have below : a.val < P.earLength := by omega
        refine ⟨P.earEdge j ⟨a.val,below⟩, Or.inl rfl, Or.inr ?_, ne⟩
        exact congrArg (P.earAt j) (Fin.ext h.symm)
      · have below : b.val < P.earLength := by omega
        refine ⟨P.earEdge j ⟨b.val,below⟩, Or.inr ?_, Or.inl rfl, ne⟩
        exact congrArg (P.earAt j) (Fin.ext h.symm)
  · rintro ⟨e,he | he,hv | hv,ne⟩ <;> try exact (ne (he.trans hv.symm)).elim
    · rw [he,hv]; exact P.source_target_adj e
    · rw [he,hv]; exact P.graph.adj_symm (P.source_target_adj e)

theorem marker_unique {j k : Fin P.faces} (e : P.attach j = P.attach k) : j = k := by
  rcases lt_trichotomy j k with ord | ord | ord
  · have h := P.attach_spacing ord
    omega
  · exact ord
  · have h := P.attach_spacing ord
    omega

theorem markers_disjoint {j k : Fin P.faces} (e : P.attach j = P.attach k + 1) : False := by
  rcases lt_trichotomy j k with ord | ord | ord
  · have h := P.attach_spacing ord
    omega
  · exact Nat.ne_of_lt (Nat.lt_succ_self _) (ord ▸ e)
  · have h := P.attach_spacing ord
    omega

def markedIndex (j : Fin P.faces) : Fin P.spineLength :=
  ⟨P.attach j, by have := P.attach_bound j; unfold spineLength; omega⟩

theorem markedIndex_injective : Function.Injective P.markedIndex := fun _ _ eq =>
  P.marker_unique (congrArg Fin.val eq)

noncomputable def marker (i : Fin P.spineLength) : Option (Fin P.faces) := by
  classical
  exact if h : ∃ j, P.markedIndex j = i then some (Classical.choose h) else none

theorem marker_eq_some {i : Fin P.spineLength} {j : Fin P.faces} :
    P.marker i = some j ↔ P.markedIndex j = i := by
  classical
  unfold marker
  split
  · rename_i h
    have witness := Classical.choose_spec h
    simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact witness
    · intro eq
      exact P.markedIndex_injective (witness.trans eq.symm)
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun w => h ⟨j,w⟩

theorem marker_eq_none {i : Fin P.spineLength} :
    P.marker i = none ↔ ∀ j, P.markedIndex j ≠ i := by
  cases e : P.marker i with
  | none =>
    simp only [true_iff]
    intro j eq
    have h := P.marker_eq_some.mpr eq
    rw [e] at h
    cases h
  | some j =>
    simp only [reduceCtorEq, false_iff]
    exact fun h => h j (P.marker_eq_some.mp e)

abbrev Face := Option P.BoundedFace

def exterior : P.Face := none
def smallFace : P.Face := some P.shortSide
def wideFace : P.Face := some P.longSide
def pocket (j : Fin P.faces) : P.Face := some (P.earFace j)

def firstFace : P.Edge → P.Face
  | .inl _ => P.exterior
  | .inr (.inl _) => P.smallFace
  | .inr (.inr _) => P.wideFace

noncomputable def secondFace : P.Edge → P.Face
  | .inl i => if i.val < 3 then P.smallFace else P.wideFace
  | .inr (.inl i) => (P.marker i).elim P.wideFace P.pocket
  | .inr (.inr (j,_)) => P.pocket j

theorem two_faces_distinct (e : P.Edge) : P.firstFace e ≠ P.secondFace e := by
  rcases e with i | (i | ⟨j,i⟩)
  · change P.exterior ≠ (if i.val < 3 then P.smallFace else P.wideFace)
    split <;> simp [exterior, smallFace, wideFace]
  · change P.smallFace ≠ (P.marker i).elim P.wideFace P.pocket
    cases P.marker i <;> simp [smallFace,wideFace,pocket,shortSide,longSide,earFace]
  · simp [firstFace,secondFace,wideFace,pocket,longSide,earFace]

def HasEdge (f : P.Face) (e : P.Edge) : Prop := f = P.firstFace e ∨ f = P.secondFace e

noncomputable instance : DecidableRel P.HasEdge := fun f e =>
  show Decidable (f = P.firstFace e ∨ f = P.secondFace e) from inferInstance

def OnFace : P.Face → P.Vertex → Prop
  | none, v => v ∈ P.outer.vertices
  | some f, v => P.onFace f v

@[simp] theorem hasEdge_ring {i : Fin P.perimeter} {f : P.Face} :
    P.HasEdge f (P.ringEdge i) ↔
    f = P.exterior ∨ (i.val < 3 ∧ f = P.smallFace) ∨ (3 ≤ i.val ∧ f = P.wideFace) := by
  by_cases hi : i.val < 3
  · simp [HasEdge,ringEdge,firstFace,secondFace,hi,show ¬ (3 ≤ i.val) by omega]
  · simp [HasEdge,ringEdge,firstFace,secondFace,hi,show 3 ≤ i.val by omega]

@[simp] theorem hasEdge_spine {i : Fin P.spineLength} {f : P.Face} :
    P.HasEdge f (P.spineEdge i) ↔ f = P.smallFace ∨
      (P.marker i = none ∧ f = P.wideFace) ∨
      (∃ j, P.markedIndex j = i ∧ f = P.pocket j) := by
  cases eq : P.marker i with
  | none =>
    have no := P.marker_eq_none.mp eq
    simp [HasEdge,spineEdge,firstFace,secondFace,eq,no]
  | some j =>
    have marked := P.marker_eq_some.mp eq
    have only (k : Fin P.faces) : P.markedIndex k = i ↔ k = j :=
      ⟨fun h => P.markedIndex_injective (h.trans marked.symm), fun h => h ▸ marked⟩
    simp [HasEdge,spineEdge,firstFace,secondFace,eq,only]

@[simp] theorem hasEdge_ear {j : Fin P.faces} {i : Fin P.earLength} {f : P.Face} :
    P.HasEdge f (P.earEdge j i) ↔ f = P.wideFace ∨ f = P.pocket j := Iff.rfl

end NearEuler.EarStrip.Parameters
