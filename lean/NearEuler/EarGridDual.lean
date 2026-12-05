import NearEuler.EarGridRim
import NearEuler.ConeDual

noncomputable section

namespace NearEuler.EarGrid

open EarStrip EarStrip.Parameters

variable (P : Parameters)

def shortSector (e : FaceCone.RimEdge (M₀ P) (short P)) : BaseF P :=
  .inl ⟨.inr e,fun h => by cases h⟩

def wideSector (e : FaceCone.RimEdge (M₁ P) (long₁ P)) : BaseF P := .inr e

private theorem shortSector_side (e : FaceCone.RimEdge (M₀ P) (short P)) :
    (M₂ P).faceEdge (shortSector P e) (.inl (.inl e.val)) := by
  change FaceCone.Side (M₁ P) (long₁ P) (.inl (.inl e.val)) (.inl ⟨.inr e,_⟩)
  apply (FaceCone.side_old_old (M₁ P) (long₁ P) _ _).mpr
  exact (FaceCone.side_old_new (M₀ P) (short P) _ _).mpr rfl

private theorem wideSector_side (e : FaceCone.RimEdge (M₁ P) (long₁ P)) :
    (M₂ P).faceEdge (wideSector P e) (.inl e.val) :=
  (FaceCone.side_old_new (M₁ P) (long₁ P) _ _).mpr rfl

private theorem middle_side (e : FaceCut.Edge (E := P.Edge))
    (on : (M₀ P).faceEdge (middle P) e) :
    (M₂ P).faceEdge (middleFace P) (.inl (.inl e)) := by
  change FaceCone.Side (M₁ P) (long₁ P) (.inl (.inl e)) (.inl ⟨.inl ⟨middle P,_⟩,_⟩)
  apply (FaceCone.side_old_old (M₁ P) (long₁ P) _ _).mpr
  exact (FaceCone.side_old_old (M₀ P) (short P) _ _).mpr on

private theorem shortRim_side (i : Fin P.perimeter) (small : i.val < 3) :
    (M₀ P).faceEdge (short P) (.inl (P.ringEdge i)) := by
  change (cut P).Side ((cut P).tagged false) (.inl (P.ringEdge i))
  apply ((cut P).side_old false _).mpr
  have inc : P.HasEdge P.smallFace (P.ringEdge i) := by
    rw [P.hasEdge_ring]
    exact Or.inr (Or.inl ⟨small,rfl⟩)
  exact ⟨inc,rfl⟩

private def wideRimEdge (e : P.Edge) (on : P.HasEdge P.wideFace e) :
    FaceCone.RimEdge (M₁ P) (long₁ P) :=
  ⟨.inl (.inl e), (FaceCone.side_old_old (M₀ P) (short P) _ _).mpr
    (((cut P).side_unchanged (fun h : P.wideFace = P.smallFace => by cases h) e).mpr on)⟩

private theorem spine_middle (i : Fin P.spineLength) :
    (M₀ P).faceEdge (middle P) (.inl (P.spineEdge i)) := by
  change (cut P).Side ((cut P).tagged true) (.inl (P.spineEdge i))
  exact ((cut P).side_old true _).mpr ⟨Or.inl rfl,rfl⟩

private theorem short_sector_connected (blocked : List (Sym2 (V P))) (shortList : blocked.length < P.perimeter)
    (a b : FaceCone.RimEdge (M₀ P) (short P)) :
    ((S P).dualAway blocked).Reachable (shortSector P a) (shortSector P b) := by
  apply FaceCone.sector_transitive (M₀ P) (short P) (R := fun q t =>
    ((S P).dualAway blocked).Reachable (shortSector P q) (shortSector P t))
    (fun _ => SimpleGraph.Reachable.rfl) (fun _ _ _ h j => h.trans j) ?_ a b
  intro v
  have length := extra_first_spoke P v
  have reach := EdgeInflation.across_long (M₂ P) (extra P) blocked (.inl (.inr v)) (by omega)
  have atFirst : (M₂ P).faceEdge (shortSector P (FaceCone.first (M₀ P) (short P) v)) (.inl (.inr v)) :=
    (FaceCone.side_old_old (M₁ P) (long₁ P) _ _).mpr (Or.inl rfl)
  have atSecond : (M₂ P).faceEdge (shortSector P (FaceCone.second (M₀ P) (short P) v)) (.inl (.inr v)) :=
    (FaceCone.side_old_old (M₁ P) (long₁ P) _ _).mpr (Or.inr rfl)
  have forward := (M₂ P).follow_sides reach atFirst atSecond
  exact ⟨forward,forward.symm⟩

private theorem wide_sector_connected (blocked : List (Sym2 (V P))) (shortList : blocked.length < P.perimeter)
    (a b : FaceCone.RimEdge (M₁ P) (long₁ P)) :
    ((S P).dualAway blocked).Reachable (wideSector P a) (wideSector P b) := by
  apply FaceCone.sector_transitive (M₁ P) (long₁ P) (R := fun q t =>
    ((S P).dualAway blocked).Reachable (wideSector P q) (wideSector P t))
    (fun _ => SimpleGraph.Reachable.rfl) (fun _ _ _ h j => h.trans j) ?_ a b
  intro v
  have length := extra_second_spoke P v
  have reach := EdgeInflation.across_long (M₂ P) (extra P) blocked (.inr v) (by omega)
  exact ⟨reach,reach.symm⟩

private theorem crossOld (blocked : List (Sym2 (V P))) {e : P.Edge} {f g : BaseF P}
    (openEdge : (S P).edgeLabel (oldEdge P e) ∉ blocked)
    (haveF : (M₂ P).faceEdge f (edge P e)) (haveG : (M₂ P).faceEdge g (edge P e)) :
    ((S P).dualAway blocked).Reachable f g :=
  (S P).follow_sides ((S P).across_edge openEdge) haveF haveG

private theorem exterior_ring (i : Fin P.perimeter) :
    (M₂ P).faceEdge (S P).exterior (edge P (P.ringEdge i)) := by
  change (S P).faceEdge (S P).exterior (oldEdge P (P.ringEdge i))
  rw [ext_eq,oldEdge_face]
  exact Or.inl rfl

private def longIndex (i : Fin (P.perimeter-3)) : Fin P.perimeter :=
  ⟨i.val+3,by have := i.isLt; omega⟩

private def barEdge (i : Fin 3) : E P := ⟨bar P,i⟩

theorem bar_in_middle (i : Fin 3) : (S P).faceEdge (middleFace P) (⟨bar P,i⟩ : E P) :=
  middle_side P FaceCut.chord (Or.inr rfl)

/-- The selected ears remain connected to the outer face even after the
edges of an arbitrary walk shorter than the boundary are removed. -/
theorem unseparated (blocked : List (Sym2 (V P))) (few : blocked.length < P.perimeter)
    (j : Fin P.faces) : ((S P).dualAway blocked).Reachable
      (face P (P.pocket j) (fun h => by cases h) (fun h => by cases h)) (S P).exterior := by
  have earFew : blocked.length < P.earLength := by
    have a := P.threshold_large
    have b := P.ear_long
    omega
  obtain ⟨k,kopen⟩ := omitted_edge (S P).edgeLabel (S P).edgeLabel_inj
    (fun a => oldEdge P (P.earEdge j a))
    (fun _ _ h => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (oldEdge_injective P h)))).2)
    blocked earFew
  let ear := wideRimEdge P (P.earEdge j k) (Or.inl rfl)
  have enter : ((S P).dualAway blocked).Reachable
      (face P (P.pocket j) (fun h => by cases h) (fun h => by cases h)) (wideSector P ear) :=
    crossOld P blocked kopen ((oldEdge_face P _ _ _ _).mpr (Or.inr rfl)) (wideSector_side P ear)
  by_cases exitB : ∃ i : Fin (P.perimeter-3),
      (S P).edgeLabel (oldEdge P (P.ringEdge (longIndex P i))) ∉ blocked
  · obtain ⟨i,openB⟩ := exitB
    let b := wideRimEdge P (P.ringEdge (longIndex P i)) (by
      rw [P.hasEdge_ring]
      exact Or.inr (Or.inr ⟨Nat.le_add_left 3 i.val,rfl⟩))
    have exit := crossOld P blocked openB (wideSector_side P b)
      (exterior_ring P _)
    exact enter.trans ((wide_sector_connected P blocked few ear b).trans exit)
  · obtain ⟨i,openR⟩ := omitted_edge (S P).edgeLabel (S P).edgeLabel_inj
      (fun i => oldEdge P (P.ringEdge i)) (fun _ _ h => Sum.inl.inj (oldEdge_injective P h)) blocked few
    have small : i.val < 3 := by
      by_contra! many
      let t : Fin (P.perimeter-3) := ⟨i.val-3,by have := i.isLt; omega⟩
      have eq : longIndex P t = i := Fin.ext (by change i.val-3+3 = i.val; omega)
      exact exitB ⟨t,eq.symm ▸ openR⟩
    obtain ⟨a,openA⟩ := omitted_disjoint_edges blocked
      (fun k => (S P).edgeLabel (oldEdge P (P.ringEdge (longIndex P k))))
      (fun k => (S P).edgeLabel (barEdge P k))
      (fun _ _ eq => Fin.ext (by
        have same := Sum.inl.inj (oldEdge_injective P ((S P).edgeLabel_inj eq))
        have := congrArg Fin.val same
        change _ + 3 = _ + 3 at this
        omega))
      (fun _ _ eq => (Sigma.mk.inj_iff.mp ((S P).edgeLabel_inj eq)).2 |> eq_of_heq)
      (fun _ _ eq => by cases (congrArg Sigma.fst ((S P).edgeLabel_inj eq)))
      (fun k => not_not.mp (fun h => exitB ⟨k,h⟩))
      (by have := P.perimeter_large; omega)
    obtain ⟨t,openSpine⟩ := omitted_edge (S P).edgeLabel (S P).edgeLabel_inj
      (fun k => oldEdge P (P.spineEdge (P.farSpine k)))
      (fun _ _ h => P.farSpine_inj (Sum.inl.inj (Sum.inr.inj (oldEdge_injective P h)))) blocked few
    let sp := wideRimEdge P (P.spineEdge (P.farSpine t)) (by
      change P.wideFace = P.smallFace ∨ P.wideFace = P.farFace (P.farSpine t)
      right
      simp [farFace,P.farSpine_unmarked t])
    have toMiddle := crossOld P blocked openSpine (wideSector_side P sp) (middle_side P _ (spine_middle P _))
    let shortBar : FaceCone.RimEdge (M₀ P) (short P) := ⟨FaceCut.chord,Or.inl rfl⟩
    have throughBar := (S P).follow_sides ((S P).across_edge openA)
      (middle_side P FaceCut.chord (Or.inr rfl)) (shortSector_side P shortBar)
    let r : FaceCone.RimEdge (M₀ P) (short P) := ⟨.inl (P.ringEdge i),shortRim_side P i small⟩
    have exit := crossOld P blocked openR (shortSector_side P r)
      (exterior_ring P i)
    exact enter.trans ((wide_sector_connected P blocked few ear sp).trans
      (toMiddle.trans (throughBar.trans ((short_sector_connected P blocked few shortBar r).trans exit))))

end NearEuler.EarGrid

#print axioms NearEuler.EarGrid.unseparated
