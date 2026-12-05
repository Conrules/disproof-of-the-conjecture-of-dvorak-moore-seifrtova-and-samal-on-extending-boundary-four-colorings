import NearEuler.Edges

namespace NearEuler.EarStrip.Parameters

variable (P : Parameters)

theorem spine_at_eq_rim (i : Fin (P.spineLength+1)) (k : Fin P.perimeter) :
    P.spineAt i = P.rim k ↔
      (i.val=0 ∧ k.val=0) ∨ (i.val=P.spineLength ∧ k.val=3) := by
  have pos : P.spineLength ≠ 0 := by simp [spineLength]
  by_cases h0 : i.val = 0
  · simp [spineAt,h0,start,rim,Fin.ext_iff,pos.symm]
    exact eq_comm
  · by_cases hn : i.val = P.spineLength
    · simp [spineAt,hn,pos,finish,rim,Fin.ext_iff]
      exact eq_comm
    · have hi := i.isLt
      rw [P.spine_at_inner _ (by omega) (by omega)]
      simp [onSpine,rim,h0,hn]

theorem attach_vertex_inner (j : Fin P.faces) (k : Fin (P.spineLength-1)) :
    P.attachVertex j = P.onSpine k ↔ P.attach j = k.val+1 :=
  P.spine_at_eq_inner _ _

theorem depart_vertex_inner (j : Fin P.faces) (k : Fin (P.spineLength-1)) :
    P.departVertex j = P.onSpine k ↔ P.attach j = k.val := by
  change P.spineAt _ = P.onSpine k ↔ _
  rw [P.spine_at_eq_inner]
  change P.attach j + 1 = k.val + 1 ↔ P.attach j = k.val
  omega

theorem ear_at_eq_spine (j : Fin P.faces) (i : Fin (P.earLength+1))
    (k : Fin (P.spineLength-1)) :
    P.earAt j i = P.onSpine k ↔
      (i.val = 0 ∧ P.attach j = k.val+1) ∨ (i.val = P.earLength ∧ P.attach j = k.val) := by
  have pos : P.earLength ≠ 0 := by simp [earLength]
  by_cases h0 : i.val = 0
  · simp [earAt,h0,pos.symm,P.attach_vertex_inner]
  · by_cases hn : i.val = P.earLength
    · simp [earAt,hn,pos,P.depart_vertex_inner]
    · have hi := i.isLt
      rw [P.ear_at_inner _ _ (by omega) (by omega)]
      simp [onSpine,onEar,h0,hn]

@[simp] theorem incident_ring_rim {i k : Fin P.perimeter} :
    P.Incident (P.ringEdge i) (P.rim k) ↔ i = previous k ∨ i = k := by
  change P.rim k = P.rim i ∨ P.rim k = P.rim (next i) ↔ _
  constructor
  · rintro (l|r)
    · right
      exact (Sum.inl.inj l).symm
    · left
      have eq := congrArg previous (Sum.inl.inj r)
      simpa only [previous_next] using eq.symm
  · rintro (rfl|rfl)
    · exact Or.inr (congrArg P.rim (next_previous k).symm)
    · exact Or.inl rfl

@[simp] theorem incident_ring_spine {i : Fin P.perimeter} {k : Fin (P.spineLength-1)} :
    ¬ P.Incident (P.ringEdge i) (P.onSpine k) := by
  simp [Incident,ringEdge,onSpine,rim,source,target]

@[simp] theorem incident_ring_ear {i : Fin P.perimeter} {j : Fin P.faces}
    {k : Fin (P.earLength-1)} :
    ¬ P.Incident (P.ringEdge i) (P.onEar j k) := by
  simp [Incident,ringEdge,onEar,rim,source,target]

@[simp] theorem incident_spine_rim {i : Fin P.spineLength} {k : Fin P.perimeter} :
    P.Incident (P.spineEdge i) (P.rim k) ↔
      (i.val=0 ∧ k.val=0) ∨ (i.val+1=P.spineLength ∧ k.val=3) := by
  have hi := i.isLt
  change P.rim k = P.spineAt ⟨i.val,_⟩ ∨ P.rim k = P.spineAt ⟨i.val+1,_⟩ ↔ _
  rw [eq_comm, P.spine_at_eq_rim, eq_comm (a := P.rim k), P.spine_at_eq_rim]
  have im : i.val ≠ P.spineLength := by omega
  simp only [im, false_and, or_false, Nat.add_one_ne_zero, false_or]

@[simp] theorem incident_spine_spine {i : Fin P.spineLength} {k : Fin (P.spineLength-1)} :
    P.Incident (P.spineEdge i) (P.onSpine k) ↔ i.val = k.val ∨ i.val = k.val+1 := by
  change P.onSpine k = P.spineAt ⟨i.val,_⟩ ∨ P.onSpine k = P.spineAt ⟨i.val+1,_⟩ ↔ _
  rw [eq_comm, P.spine_at_eq_inner, eq_comm (a := P.onSpine k), P.spine_at_eq_inner]
  change i.val = k.val+1 ∨ i.val+1 = k.val+1 ↔ _
  omega

@[simp] theorem incident_spine_ear {i : Fin P.spineLength} {j : Fin P.faces}
    {k : Fin (P.earLength-1)} :
    ¬ P.Incident (P.spineEdge i) (P.onEar j k) := by
  rintro (h|h)
  · exact P.spine_at_ne_ear ⟨i.val,_⟩ j k h.symm
  · exact P.spine_at_ne_ear ⟨i.val+1,_⟩ j k h.symm

@[simp] theorem incident_ear_rim {j : Fin P.faces} {i : Fin P.earLength} {k : Fin P.perimeter} :
    ¬ P.Incident (P.earEdge j i) (P.rim k) := by
  rintro (h|h)
  · exact P.ear_at_ne_rim j ⟨i.val,_⟩ k h.symm
  · exact P.ear_at_ne_rim j ⟨i.val+1,_⟩ k h.symm

@[simp] theorem incident_ear_spine {j : Fin P.faces} {i : Fin P.earLength}
    {k : Fin (P.spineLength-1)} :
    P.Incident (P.earEdge j i) (P.onSpine k) ↔
      (i.val=0 ∧ P.attach j = k.val+1) ∨ (i.val+1=P.earLength ∧ P.attach j = k.val) := by
  have hi := i.isLt
  change P.onSpine k = P.earAt j ⟨i.val,_⟩ ∨ P.onSpine k = P.earAt j ⟨i.val+1,_⟩ ↔ _
  rw [eq_comm, P.ear_at_eq_spine, eq_comm (a := P.onSpine k), P.ear_at_eq_spine]
  have im : i.val ≠ P.earLength := by omega
  simp only [im, false_and, or_false, Nat.add_one_ne_zero, false_or]

@[simp] theorem incident_ear_ear {j t : Fin P.faces} {i : Fin P.earLength} {k : Fin (P.earLength-1)} :
    P.Incident (P.earEdge j i) (P.onEar t k) ↔
      j = t ∧ (i.val = k.val ∨ i.val = k.val+1) := by
  change P.onEar t k = P.earAt j ⟨i.val,_⟩ ∨ P.onEar t k = P.earAt j ⟨i.val+1,_⟩ ↔ _
  rw [eq_comm, P.ear_at_eq_inner, eq_comm (a := P.onEar t k), P.ear_at_eq_inner]
  change (j=t ∧ i.val=k.val+1) ∨ (j=t ∧ i.val+1=k.val+1) ↔ _
  omega

@[simp] theorem pocket_rim {j : Fin P.faces} {k : Fin P.perimeter} :
    ¬ P.OnFace (P.pocket j) (P.rim k) := by
  rintro ⟨i,e⟩
  exact P.ear_at_ne_rim j i k e

@[simp] theorem pocket_spine {j : Fin P.faces} {k : Fin (P.spineLength-1)} :
    P.OnFace (P.pocket j) (P.onSpine k) ↔
      P.attach j = k.val+1 ∨ P.attach j = k.val := by
  constructor
  · rintro ⟨i,hi⟩
    rcases (P.ear_at_eq_spine j i k).mp hi with h|h
    · exact Or.inl h.2
    · exact Or.inr h.2
  · rintro (h|h)
    · let i : Fin (P.earLength+1) := ⟨0,by omega⟩
      exact ⟨i,(P.ear_at_eq_spine j i k).mpr (Or.inl ⟨rfl,h⟩)⟩
    · let i : Fin (P.earLength+1) := ⟨P.earLength,by omega⟩
      exact ⟨i,(P.ear_at_eq_spine j i k).mpr (Or.inr ⟨rfl,h⟩)⟩

@[simp] theorem pocket_ear {j t : Fin P.faces} {k : Fin (P.earLength-1)} :
    P.OnFace (P.pocket j) (P.onEar t k) ↔ j = t := by
  constructor
  · rintro ⟨i,hi⟩
    exact ((P.ear_at_eq_inner j t i k).mp hi).1
  · intro eq
    have hi := k.isLt
    let i : Fin (P.earLength+1) := ⟨k.val+1,by omega⟩
    exact ⟨i,(P.ear_at_eq_inner j t i k).mpr ⟨eq,rfl⟩⟩

end NearEuler.EarStrip.Parameters
