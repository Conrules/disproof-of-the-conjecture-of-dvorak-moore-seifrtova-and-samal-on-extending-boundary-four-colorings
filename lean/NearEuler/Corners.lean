import NearEuler.EdgeIncidence

namespace NearEuler.EarStrip.Parameters

variable (P : Parameters)

/-- The complete vertex link, recording its two or three incident edges
and the faces between successive edges. -/
structure Corner (v : P.Vertex) where
  before : P.Edge
  after : P.Edge
  extra : Option P.Edge
  between : P.Face
  left : P.Face
  right : P.Face
  different : before ≠ after
  left_ne : left ≠ between
  right_ne : right ≠ between
  before_faces : ∀ f, P.HasEdge f before ↔ f = between ∨ f = left
  after_faces : ∀ f, P.HasEdge f after ↔ f = between ∨ f = right
  incident : ∀ e, P.Incident e v ↔ e = before ∨ e = after ∨ extra = some e
  onFace : ∀ f, P.OnFace f v ↔ f = between ∨ f = left ∨ f = right
  two : extra = none → left = right
  three : ∀ {e}, extra = some e →
    e ≠ before ∧ e ≠ after ∧ left ≠ right ∧
      (∀ f, P.HasEdge f e ↔ f = left ∨ f = right)

def priorRim (i : Fin P.perimeter) : P.Edge := P.ringEdge (previous i)
def laterRim (i : Fin P.perimeter) : P.Edge := P.ringEdge i
def ringInnerFace (i : Fin P.perimeter) : P.Face :=
  if i.val < 3 then P.smallFace else P.wideFace

theorem ring_faces (i : Fin P.perimeter) (f : P.Face) :
    P.HasEdge f (P.ringEdge i) ↔ f = P.exterior ∨ f = P.ringInnerFace i := Iff.rfl

theorem ring_face_ne_exterior (i : Fin P.perimeter) : P.ringInnerFace i ≠ P.exterior := by
  unfold ringInnerFace
  split <;> simp [smallFace,wideFace,exterior]

theorem previous_rim_ne (i : Fin P.perimeter) : previous i ≠ i := by
  intro h
  have eq := congrArg Fin.val h
  have large := P.perimeter_large
  by_cases hz : i.val = 0
  · simp [previous,hz] at eq
    omega
  · simp [previous,hz] at eq
    omega

def spineFirst : Fin P.spineLength :=
  ⟨0, by unfold spineLength; omega⟩
def spineLast : Fin P.spineLength :=
  ⟨P.spineLength-1, by unfold spineLength; omega⟩

theorem marker_spineFirst : P.marker P.spineFirst = none := by
  apply P.marker_eq_none.mpr
  intro j e
  have eq : P.attach j = 0 := congrArg Fin.val e
  have pos := P.attach_pos j
  omega

theorem marker_spineLast : P.marker P.spineLast = none := by
  apply P.marker_eq_none.mpr
  intro j e
  have bound := P.attach_bound j
  have eq : P.attach j = P.spineLength-1 := congrArg Fin.val e
  unfold spineLength at eq
  omega

def rimExtra (i : Fin P.perimeter) : Option P.Edge :=
  if i.val = 0 then some (P.spineEdge P.spineFirst)
  else if i.val = 3 then some (P.spineEdge P.spineLast)
  else none

theorem incident_rim (i : Fin P.perimeter) (e : P.Edge) :
    P.Incident e (P.rim i) ↔ e = P.priorRim i ∨ e = P.laterRim i ∨ P.rimExtra i = some e := by
  rcases e with k | (k | ⟨j,k⟩)
  · have no : P.rimExtra i ≠ some (P.ringEdge k) := by
      unfold rimExtra
      split
      · simp [spineEdge,ringEdge]
      · split <;> simp [spineEdge,ringEdge]
    change P.Incident (P.ringEdge k) (P.rim i) ↔ _
    rw [P.incident_ring_rim]
    simp [priorRim,laterRim,ringEdge,show P.rimExtra i ≠ some (.inl k) from no]
  · have large : 0 < P.spineLength := by simp [spineLength]
    change P.Incident (P.spineEdge k) (P.rim i) ↔ _
    have e0 : P.spineFirst = k ↔ k.val = 0 :=
      ⟨fun e => (congrArg Fin.val e).symm, fun e => Fin.ext e.symm⟩
    have eN : P.spineLast = k ↔ k.val+1 = P.spineLength := by
      rw [Fin.ext_iff]
      change P.spineLength-1 = k.val ↔ _
      omega
    rw [P.incident_spine_rim]
    by_cases h0 : i.val=0
    · simp [priorRim,laterRim,rimExtra,ringEdge,spineEdge,h0]
      simpa [spineEdge] using e0.symm
    · by_cases h3 : i.val=3
      · simp [priorRim,laterRim,rimExtra,ringEdge,spineEdge,h3]
        simpa [spineEdge] using eN.symm
      · simp [priorRim,laterRim,rimExtra,ringEdge,h0,h3]
  · change P.Incident (P.earEdge j k) (P.rim i) ↔ _
    rw [iff_false_left]
    · simp only [priorRim,laterRim,ringEdge,reduceCtorEq,false_or]
      unfold rimExtra
      split
      · simp [spineEdge]
      · split <;> simp [spineEdge]
    · exact P.incident_ear_rim

theorem rim_sides (i : Fin P.perimeter) :
    (P.ringInnerFace (previous i),P.ringInnerFace i) =
      if i.val=0 then (P.wideFace,P.smallFace)
      else if i.val=3 then (P.smallFace,P.wideFace)
      else if i.val<3 then (P.smallFace,P.smallFace)
      else (P.wideFace,P.wideFace) := by
  have large := P.perimeter_large
  by_cases h0 : i.val=0
  · simp [previous,ringInnerFace,h0,show ¬(P.perimeter-1 < 3) by omega]
  · by_cases h3 : i.val=3
    · simp [previous,ringInnerFace,h3]
    · by_cases less : i.val<3
      · simp [previous,ringInnerFace,h0,h3,less,show i.val-1<3 by omega]
      · simp [previous,ringInnerFace,h0,h3,less,show ¬(i.val-1<3) by omega]

theorem onFace_rim (i : Fin P.perimeter) (f : P.Face) :
    P.OnFace f (P.rim i) ↔
      f = P.exterior ∨ (i.val≤3 ∧ f = P.smallFace) ∨
        ((i.val=0 ∨ 3 ≤ i.val) ∧ f = P.wideFace) := by
  rcases f with _ | (b | j)
  · have e : P.OnFace P.exterior (P.rim i) := ⟨i,rfl⟩
    simp [exterior] at e ⊢
    exact e
  · cases b <;> simp [OnFace,onFace,rim,exterior,smallFace,wideFace,shortSide,longSide]
  · change P.OnFace (P.pocket j) (P.rim i) ↔ _
    simp [P.pocket_rim,exterior,smallFace,wideFace,shortSide,longSide]

def rimCorner (i : Fin P.perimeter) : P.Corner (P.rim i) where
  before := P.priorRim i
  after := P.laterRim i
  extra := P.rimExtra i
  between := P.exterior
  left := P.ringInnerFace (previous i)
  right := P.ringInnerFace i
  different := fun h => P.previous_rim_ne i (Sum.inl.inj h)
  left_ne := P.ring_face_ne_exterior _
  right_ne := P.ring_face_ne_exterior _
  before_faces := P.ring_faces _
  after_faces := P.ring_faces _
  incident := P.incident_rim i
  onFace := by
    intro f
    rw [P.onFace_rim]
    have sides := P.rim_sides i
    by_cases h0 : i.val=0
    · rw [if_pos h0] at sides
      rw [(Prod.mk.inj sides).1,(Prod.mk.inj sides).2]
      simp [h0]
      tauto
    · rw [if_neg h0] at sides
      by_cases h3 : i.val=3
      · rw [if_pos h3] at sides
        rw [(Prod.mk.inj sides).1,(Prod.mk.inj sides).2]
        simp [h3]
      · rw [if_neg h3] at sides
        by_cases less : i.val<3
        · rw [if_pos less] at sides
          rw [(Prod.mk.inj sides).1,(Prod.mk.inj sides).2]
          simp [h0,show i.val ≤ 3 by omega,show ¬(3 ≤ i.val) by omega]
        · rw [if_neg less] at sides
          rw [(Prod.mk.inj sides).1,(Prod.mk.inj sides).2]
          simp [h0,show ¬(i.val ≤ 3) by omega,show 3 ≤ i.val by omega]
  two := by
    intro h
    have sides := P.rim_sides i
    by_cases h0 : i.val=0
    · simp [rimExtra,h0] at h
    · by_cases h3 : i.val=3
      · simp [rimExtra,h3] at h
      · simp only [h0,h3,if_false] at sides
        split at sides <;> exact (Prod.mk.inj sides).1.trans (Prod.mk.inj sides).2.symm
  three := by
    intro e h
    have sides := P.rim_sides i
    by_cases h0 : i.val=0
    · simp only [rimExtra,h0,if_true,Option.some.injEq] at h sides
      subst e
      refine ⟨by simp [spineEdge,priorRim,ringEdge],by simp [spineEdge,laterRim,ringEdge],?_,?_⟩
      · rw [(Prod.mk.inj sides).1,(Prod.mk.inj sides).2]
        simp [wideFace,smallFace,shortSide,longSide]
      · intro f
        rw [(Prod.mk.inj sides).1,(Prod.mk.inj sides).2]
        change (f = P.smallFace ∨ f = (P.marker P.spineFirst).elim P.wideFace P.pocket) ↔ _
        rw [P.marker_spineFirst]
        exact or_comm
    · by_cases h3 : i.val=3
      · simp [rimExtra,h3] at h sides
        subst e
        refine ⟨by simp [spineEdge,priorRim,ringEdge],by simp [spineEdge,laterRim,ringEdge],?_,?_⟩
        · rw [sides.1,sides.2]
          simp [wideFace,smallFace,shortSide,longSide]
        · intro f
          rw [sides.1,sides.2]
          change (f = P.smallFace ∨ f = (P.marker P.spineLast).elim P.wideFace P.pocket) ↔ _
          rw [P.marker_spineLast]
          rfl
      · simp [rimExtra,h0,h3] at h

def firstEar (j : Fin P.faces) : P.Edge :=
  P.earEdge j ⟨0,by unfold earLength; omega⟩
def lastEar (j : Fin P.faces) : P.Edge :=
  P.earEdge j ⟨P.earLength-1,by unfold earLength; omega⟩

def earPrior (j : Fin P.faces) (i : Fin (P.earLength-1)) : P.Edge :=
  P.earEdge j ⟨i.val,by have := i.isLt; omega⟩
def earLater (j : Fin P.faces) (i : Fin (P.earLength-1)) : P.Edge :=
  P.earEdge j ⟨i.val+1,by have := i.isLt; omega⟩

def earCorner (j : Fin P.faces) (i : Fin (P.earLength-1)) : P.Corner (P.onEar j i) where
  before := P.earPrior j i
  after := P.earLater j i
  extra := none
  between := P.wideFace
  left := P.pocket j
  right := P.pocket j
  different := by
    intro eq
    have absurd := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj eq))).2
    change i.val = i.val + 1 at absurd
    omega
  left_ne := by simp [wideFace,pocket,longSide,earFace]
  right_ne := by simp [wideFace,pocket,longSide,earFace]
  before_faces := fun _ => Iff.rfl
  after_faces := fun _ => Iff.rfl
  incident := by
    intro e
    rcases e with k | (k | ⟨t,k⟩)
    · change P.Incident (P.ringEdge k) (P.onEar j i) ↔ _
      simp [P.incident_ring_ear,earPrior,earLater,earEdge]
    · change P.Incident (P.spineEdge k) (P.onEar j i) ↔ _
      simp [P.incident_spine_ear,earPrior,earLater,earEdge]
    · change P.Incident (P.earEdge t k) (P.onEar j i) ↔ _
      simpa only [earPrior,earLater,earEdge,Sum.inr.injEq,Prod.mk.injEq,
        Fin.ext_iff,reduceCtorEq,or_false] using
        (P.incident_ear_ear.trans and_or_left)
  onFace := by
    intro f
    rcases f with _ | (b | t)
    · change (∃ k, P.rim k = P.onEar j i) ↔ _
      simp [rim,onEar,wideFace,pocket,longSide,earFace]
    · cases b <;> simp [OnFace,onFace,onEar,wideFace,pocket,longSide,earFace]
    · change P.OnFace (P.pocket t) (P.onEar j i) ↔ _
      rw [P.pocket_ear]
      simp [wideFace,pocket,longSide,earFace]
  two := fun _ => rfl
  three := by intro e h; cases h

end NearEuler.EarStrip.Parameters
