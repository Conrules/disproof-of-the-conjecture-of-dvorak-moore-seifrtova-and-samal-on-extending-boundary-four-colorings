import NearEuler.Corners

namespace NearEuler.EarStrip.Parameters

variable (P : Parameters)

def beforeSpine (k : Fin (P.spineLength-1)) : Fin P.spineLength :=
  ⟨k.val, by have := k.isLt; omega⟩
def afterSpine (k : Fin (P.spineLength-1)) : Fin P.spineLength :=
  ⟨k.val+1, by have := k.isLt; omega⟩

theorem mark_before {k : Fin (P.spineLength-1)} {j : Fin P.faces} :
    P.marker (P.beforeSpine k) = some j ↔ P.attach j = k.val := by
  rw [P.marker_eq_some,Fin.ext_iff]
  rfl

theorem mark_after {k : Fin (P.spineLength-1)} {j : Fin P.faces} :
    P.marker (P.afterSpine k) = some j ↔ P.attach j = k.val+1 := by
  rw [P.marker_eq_some,Fin.ext_iff]
  rfl

theorem not_two_marks {k : Fin (P.spineLength-1)} {j t : Fin P.faces}
    (b : P.marker (P.beforeSpine k) = some j) (a : P.marker (P.afterSpine k) = some t) :
    False := P.markers_disjoint ((P.mark_after.mp a).trans (congrArg (·+1) (P.mark_before.mp b).symm))

noncomputable def spineExtra (k : Fin (P.spineLength-1)) : Option P.Edge :=
  match P.marker (P.beforeSpine k) with
  | some j => some (P.lastEar j)
  | none => (P.marker (P.afterSpine k)).map P.firstEar

noncomputable def farFace (i : Fin P.spineLength) : P.Face :=
  (P.marker i).elim P.wideFace P.pocket

theorem far_ne_small (i : Fin P.spineLength) : P.farFace i ≠ P.smallFace := by
  unfold farFace
  cases P.marker i <;> simp [wideFace,pocket,smallFace,longSide,shortSide,earFace]

theorem incident_spine (k : Fin (P.spineLength-1)) (e : P.Edge) :
    P.Incident e (P.onSpine k) ↔ e = P.spineEdge (P.beforeSpine k) ∨
      e = P.spineEdge (P.afterSpine k) ∨ P.spineExtra k = some e := by
  have rule {w : P.Edge}
      (notEar : ∀ j, P.firstEar j ≠ w ∧ P.lastEar j ≠ w) :
      P.spineExtra k ≠ some w := by
    unfold spineExtra
    cases P.marker (P.beforeSpine k) with
    | some j => exact fun e => (notEar j).2 (Option.some.inj e)
    | none =>
      cases P.marker (P.afterSpine k) with
      | some j => exact fun e => (notEar j).1 (Option.some.inj e)
      | none => simp
  rcases e with i | (i | ⟨j,i⟩)
  · have no := rule (w := Sum.inl i) (fun _ => by simp [firstEar,lastEar,earEdge])
    change P.Incident (P.ringEdge i) (P.onSpine k) ↔ _
    simp [P.incident_ring_spine,spineEdge,no]
  · have no := rule (w := Sum.inr (.inl i)) (fun _ => by simp [firstEar,lastEar,earEdge])
    change P.Incident (P.spineEdge i) (P.onSpine k) ↔ _
    rw [P.incident_spine_spine]
    simp [spineEdge,Fin.ext_iff,beforeSpine,afterSpine,no]
  · have len : 0 < P.earLength := by simp [earLength]
    have sameFirst (t : Fin P.faces) :
        P.firstEar t = P.earEdge j i ↔ t = j ∧ i.val = 0 := by
      simp only [firstEar,earEdge,Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff]
      exact and_congr_right' eq_comm
    have sameLast (t : Fin P.faces) :
        P.lastEar t = P.earEdge j i ↔ t = j ∧ i.val+1 = P.earLength := by
      simp only [lastEar,earEdge,Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff]
      apply and_congr_right'
      omega
    change P.Incident (P.earEdge j i) (P.onSpine k) ↔ _
    rw [P.incident_ear_spine]
    simp only [spineEdge,Sum.inr.injEq,reduceCtorEq,false_or]
    change _ ↔ P.spineExtra k = some (P.earEdge j i)
    cases hb : P.marker (P.beforeSpine k) with
    | some t =>
      have only : P.attach j = k.val ↔ t = j := by
        rw [← P.mark_before,hb,Option.some.injEq]
      have no : P.attach j ≠ k.val+1 := fun h => P.not_two_marks hb (P.mark_after.mpr h)
      simpa only [spineExtra,hb,Option.some.injEq,sameLast,only,no,and_false,false_or] using
        (and_comm : (i.val+1=P.earLength ∧ t=j) ↔ _)
    | none =>
      have no : P.attach j ≠ k.val := by intro h; have b := P.mark_before.mpr h; rw [hb] at b; cases b
      cases ha : P.marker (P.afterSpine k) with
      | some t =>
        have only : P.attach j = k.val+1 ↔ t = j := by
          rw [← P.mark_after,ha,Option.some.injEq]
        simpa only [spineExtra,hb,ha,Option.map_some,Option.some.injEq,sameFirst,
          only,no,and_false,or_false] using
          (and_comm : (i.val=0 ∧ t=j) ↔ _)
      | none =>
        have no' : P.attach j ≠ k.val+1 := by
          intro h; have a := P.mark_after.mpr h; rw [ha] at a; cases a
        simp [spineExtra,hb,ha,no,no']

theorem spine_faces (k : Fin (P.spineLength-1)) (f : P.Face) :
    P.OnFace f (P.onSpine k) ↔
      f = P.smallFace ∨ f = P.farFace (P.beforeSpine k) ∨ f = P.farFace (P.afterSpine k) := by
  have casesFace : P.OnFace f (P.onSpine k) ↔
      f = P.smallFace ∨ f = P.wideFace ∨
        ∃ j, f = P.pocket j ∧ (P.attach j = k.val ∨ P.attach j = k.val+1) := by
    rcases f with _ | (b | j)
    · change (∃ i, P.rim i = P.onSpine k) ↔ _
      simp [rim,onSpine,smallFace,wideFace,pocket,shortSide,longSide,earFace]
    · cases b <;> simp [OnFace,onFace,onSpine,smallFace,wideFace,shortSide,longSide]
    · change P.OnFace (P.pocket j) (P.onSpine k) ↔ _
      rw [P.pocket_spine]
      simp [smallFace,wideFace,pocket,shortSide,longSide,earFace,or_comm]
  rw [casesFace]
  have left {j : Fin P.faces} : P.attach j = k.val ↔ P.marker (P.beforeSpine k) = some j :=
    P.mark_before.symm
  have right {j : Fin P.faces} : P.attach j = k.val+1 ↔ P.marker (P.afterSpine k) = some j :=
    P.mark_after.symm
  simp only [left,right]
  cases hb : P.marker (P.beforeSpine k) with
  | none =>
    cases ha : P.marker (P.afterSpine k) with
    | none => simp [farFace,hb,ha]
    | some t => simp [farFace,hb,ha]
  | some j =>
    cases ha : P.marker (P.afterSpine k) with
    | none =>
      simp [farFace,hb,ha]
      tauto
    | some t => exact False.elim (P.not_two_marks hb ha)

noncomputable def spineCorner (k : Fin (P.spineLength-1)) : P.Corner (P.onSpine k) where
  before := P.spineEdge (P.beforeSpine k)
  after := P.spineEdge (P.afterSpine k)
  extra := P.spineExtra k
  between := P.smallFace
  left := P.farFace (P.beforeSpine k)
  right := P.farFace (P.afterSpine k)
  different := by
    intro eq
    have e := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj eq))
    change k.val = k.val+1 at e
    omega
  left_ne := P.far_ne_small _
  right_ne := P.far_ne_small _
  before_faces := fun _ => Iff.rfl
  after_faces := fun _ => Iff.rfl
  incident := P.incident_spine k
  onFace := P.spine_faces k
  two := by
    intro h
    cases hb : P.marker (P.beforeSpine k) with
    | none =>
      cases ha : P.marker (P.afterSpine k)
      · simp [farFace,hb,ha]
      · simp [spineExtra,hb,ha] at h
    | some j => simp [spineExtra,hb] at h
  three := by
    intro e h
    cases hb : P.marker (P.beforeSpine k) with
    | none =>
      cases ha : P.marker (P.afterSpine k) with
      | none => simp [spineExtra,hb,ha] at h
      | some j =>
        simp [spineExtra,hb,ha] at h
        subst e
        refine ⟨by simp [firstEar,earEdge,spineEdge],by simp [firstEar,earEdge,spineEdge],?_,?_⟩
        · simp [farFace,hb,ha,wideFace,pocket,longSide,earFace]
        · intro f
          change (f = P.wideFace ∨ f = P.pocket j) ↔ _
          simp [farFace,hb,ha]
    | some j =>
      cases ha : P.marker (P.afterSpine k) with
      | none =>
        simp [spineExtra,hb] at h
        subst e
        refine ⟨by simp [lastEar,earEdge,spineEdge],by simp [lastEar,earEdge,spineEdge],?_,?_⟩
        · simp [farFace,hb,ha,wideFace,pocket,longSide,earFace]
        · intro f
          change (f = P.wideFace ∨ f = P.pocket j) ↔ _
          simp [farFace,hb,ha,or_comm]
      | some t => exact False.elim (P.not_two_marks hb ha)

noncomputable def corner : (v : P.Vertex) → P.Corner v
  | .inl i => P.rimCorner i
  | .inr (.inl k) => P.spineCorner k
  | .inr (.inr (j,k)) => P.earCorner j k

end NearEuler.EarStrip.Parameters
