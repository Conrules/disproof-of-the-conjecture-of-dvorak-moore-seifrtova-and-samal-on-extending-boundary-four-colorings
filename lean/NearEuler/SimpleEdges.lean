import NearEuler.EdgeIncidence

namespace NearEuler.EarStrip.Parameters

variable (P : Parameters)

theorem spine_edge_has_internal_end (i : Fin P.spineLength) :
    ∃ k : Fin (P.spineLength-1), P.Incident (P.spineEdge i) (P.onSpine k) := by
  have il := i.isLt
  have long := P.spine_long
  by_cases zero : i.val=0
  · refine ⟨⟨0,by omega⟩,P.incident_spine_spine.mpr (Or.inl zero)⟩
  · let k : Fin (P.spineLength-1) := ⟨i.val-1,by omega⟩
    exact ⟨k,P.incident_spine_spine.mpr (Or.inr (by change i.val = i.val-1+1; omega))⟩

theorem ear_edge_has_internal_end (j : Fin P.faces) (i : Fin P.earLength) :
    ∃ k : Fin (P.earLength-1), P.Incident (P.earEdge j i) (P.onEar j k) := by
  have il := i.isLt
  have long := P.ear_long
  by_cases zero : i.val=0
  · exact ⟨⟨0,by omega⟩,P.incident_ear_ear.mpr ⟨rfl,Or.inl zero⟩⟩
  · let k : Fin (P.earLength-1) := ⟨i.val-1,by omega⟩
    exact ⟨k,P.incident_ear_ear.mpr ⟨rfl,Or.inr (by change i.val = i.val-1+1; omega)⟩⟩

def SameEnds (e f : P.Edge) : Prop :=
  (P.source e = P.source f ∧ P.target e = P.target f) ∨
    (P.source e = P.target f ∧ P.target e = P.source f)

theorem sameEnds_iff_incident {e f : P.Edge} (same : P.SameEnds e f) (v : P.Vertex) :
    P.Incident e v ↔ P.Incident f v := by
  rcases same with ⟨hs,ht⟩|⟨hs,ht⟩
  · simp [Incident,hs,ht]
  · simp [Incident,hs,ht,or_comm]

theorem sameEnds_ring {i k : Fin P.perimeter}
    (same : P.SameEnds (P.ringEdge i) (P.ringEdge k)) : i = k := by
  rcases same with ⟨hs,ht⟩|⟨hs,ht⟩
  · exact Sum.inl.inj hs
  · have e1 : i = next k := Sum.inl.inj hs
    have e2 : next i = k := Sum.inl.inj ht
    have e3 : previous i = k := by rw [e1,previous_next]
    exact (next_ne_previous (by have := P.perimeter_large; omega) i (e2.trans e3.symm)).elim

theorem sameEnds_spine {i k : Fin P.spineLength}
    (same : P.SameEnds (P.spineEdge i) (P.spineEdge k)) : i = k := by
  rcases same with ⟨hs,ht⟩|⟨hs,ht⟩
  · have e : i.val = k.val := congrArg (@Fin.val (P.spineLength+1)) (P.spineAt_injective hs)
    exact Fin.ext e
  · have e1 : i.val = k.val+1 := congrArg Fin.val (P.spineAt_injective hs)
    have e2 : i.val+1 = k.val := congrArg Fin.val (P.spineAt_injective ht)
    omega

theorem sameEnds_ear {j t : Fin P.faces} {i k : Fin P.earLength}
    (same : P.SameEnds (P.earEdge j i) (P.earEdge t k)) : j = t ∧ i = k := by
  obtain ⟨w,hw⟩ := P.ear_edge_has_internal_end j i
  have atOther := (P.sameEnds_iff_incident same (P.onEar j w)).mp hw
  have e := (P.incident_ear_ear.mp atOther).1
  subst t
  refine ⟨rfl,?_⟩
  rcases same with ⟨hs,ht⟩|⟨hs,ht⟩
  · have e : i.val = k.val := congrArg (@Fin.val (P.earLength+1)) (P.earAt_injective j hs)
    exact Fin.ext e
  · have e1 : i.val = k.val+1 := congrArg Fin.val (P.earAt_injective j hs)
    have e2 : i.val+1 = k.val := congrArg Fin.val (P.earAt_injective j ht)
    omega

theorem simple_edge_labels {e f : P.Edge} (same : P.SameEnds e f) : e = f := by
  have transfer := P.sameEnds_iff_incident same
  rcases e with i | (i | ⟨j,i⟩) <;> rcases f with k | (k | ⟨t,k⟩)
  · exact congrArg Sum.inl (P.sameEnds_ring same)
  · obtain ⟨w,hw⟩ := P.spine_edge_has_internal_end k
    exact (P.incident_ring_spine ((transfer (P.onSpine w)).mpr hw)).elim
  · obtain ⟨w,hw⟩ := P.ear_edge_has_internal_end t k
    exact (P.incident_ring_ear ((transfer (P.onEar t w)).mpr hw)).elim
  · obtain ⟨w,hw⟩ := P.spine_edge_has_internal_end i
    exact (P.incident_ring_spine ((transfer (P.onSpine w)).mp hw)).elim
  · exact congrArg P.spineEdge (P.sameEnds_spine same)
  · obtain ⟨w,hw⟩ := P.ear_edge_has_internal_end t k
    exact (P.incident_spine_ear ((transfer (P.onEar t w)).mpr hw)).elim
  · obtain ⟨w,hw⟩ := P.ear_edge_has_internal_end j i
    exact (P.incident_ring_ear ((transfer (P.onEar j w)).mp hw)).elim
  · obtain ⟨w,hw⟩ := P.ear_edge_has_internal_end j i
    exact (P.incident_spine_ear ((transfer (P.onEar j w)).mp hw)).elim
  · obtain ⟨rfl,rfl⟩ := P.sameEnds_ear same
    rfl

end NearEuler.EarStrip.Parameters
