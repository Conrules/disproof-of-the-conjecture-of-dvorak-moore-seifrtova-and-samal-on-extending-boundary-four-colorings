import NearEuler.FaceCut
import NearEuler.FaceCone
import NearEuler.EdgeInflation
import NearEuler.Separation

namespace NearEuler.EarGridBase

open EarStrip EarStrip.Parameters
open FaceCut

variable (P : Parameters)

def moved : P.Edge → Bool
  | .inr (.inl _) => true
  | _ => false

private theorem rimSide (i : Fin P.perimeter) :
    P.spherical.faceEdge P.smallFace (P.ringEdge i) ↔ i.val < 3 := by
  change P.HasEdge P.smallFace (P.ringEdge i) ↔ _
  rw [P.hasEdge_ring]
  simp [smallFace,exterior,wideFace,earFace,shortSide,longSide]

private theorem spineSide (i : Fin P.spineLength) :
    P.spherical.faceEdge P.smallFace (P.spineEdge i) := Or.inl rfl

private theorem earOff (j : Fin P.faces) (i : Fin P.earLength) :
    ¬ P.spherical.faceEdge P.smallFace (P.earEdge j i) := by
  change ¬ P.HasEdge P.smallFace (P.earEdge j i)
  rw [P.hasEdge_ear]
  simp [smallFace,wideFace,pocket,earFace,shortSide,longSide]

theorem rim_arc (v : P.Vertex) :
    Arc P.spherical P.smallFace (moved P) false v ↔
      ∃ i : Fin P.perimeter, i.val ≤ 3 ∧ P.rim i = v := by
  constructor
  · rintro ⟨(i|(i|⟨j,i⟩)),atV,side,flag⟩
    · have limit := (rimSide P i).mp side
      rcases atV with left|right
      · exact ⟨i, by omega,left.symm⟩
      · refine ⟨next i, ?_, right.symm⟩
        have large := P.perimeter_large
        simp [next,Nat.mod_eq_of_lt (show i.val + 1 < P.perimeter by omega)]
        omega
    · cases flag
    · exact (earOff P j i side).elim
  · rintro ⟨i,bound,rfl⟩
    by_cases small : i.val < 3
    · exact ⟨P.ringEdge i,Or.inl rfl,(rimSide P i).mpr small,rfl⟩
    · let j : Fin P.perimeter := ⟨2,by have := P.perimeter_large; omega⟩
      have same : next j = i := by
        apply Fin.ext
        have large := P.perimeter_large
        simpa [j,next,Nat.mod_eq_of_lt (show 3 < P.perimeter by omega)] using (show 3 = i.val by omega)
      exact ⟨P.ringEdge j,Or.inr (congrArg P.rim same.symm),(rimSide P j).mpr (by change 2 < 3; decide),rfl⟩

theorem spine_arc (v : P.Vertex) :
    Arc P.spherical P.smallFace (moved P) true v ↔
      ∃ i : Fin (P.spineLength+1), P.spineAt i = v := by
  constructor
  · rintro ⟨(i|(i|⟨j,i⟩)),atV,_,flag⟩
    · cases flag
    · rcases atV with left|right
      · exact ⟨i.castSucc,left.symm⟩
      · exact ⟨i.succ,right.symm⟩
    · cases flag
  · rintro ⟨i,rfl⟩
    by_cases h : i.val < P.spineLength
    · let j : Fin P.spineLength := ⟨i.val,h⟩
      exact ⟨P.spineEdge j, Or.inl rfl,spineSide P j,rfl⟩
    · have hi := i.isLt
      have pos : 0 < P.spineLength := by simp [Parameters.spineLength]
      let j : Fin P.spineLength := ⟨P.spineLength-1,by omega⟩
      have e : j.succ = i := Fin.ext (by change P.spineLength - 1 + 1 = i.val; omega)
      exact ⟨P.spineEdge j, Or.inr (congrArg P.spineAt e.symm),spineSide P j,rfl⟩

private theorem meet (v : P.Vertex) :
    (Arc P.spherical P.smallFace (moved P) false v ∧ Arc P.spherical P.smallFace (moved P) true v) ↔
      v = P.start ∨ v = P.finish := by
  rw [rim_arc,spine_arc]
  constructor
  · rintro ⟨⟨k,_,rfl⟩,⟨i,same⟩⟩
    rcases (P.spine_at_eq_rim i k).mp same with h|h
    · exact Or.inl (congrArg P.rim (Fin.ext h.2))
    · exact Or.inr (congrArg P.rim (Fin.ext h.2))
  · rintro (rfl|rfl)
    · exact ⟨⟨_,by change 0 ≤ 3; decide,rfl⟩,⟨⟨0,by omega⟩,P.spine_at_zero⟩⟩
    · exact ⟨⟨_,by change 3 ≤ 3; decide,rfl⟩,⟨⟨P.spineLength,by omega⟩,P.spine_at_end⟩⟩

private def arcGraph (b : Bool) : SimpleGraph P.Vertex where
  Adj := ArcAdj P.spherical P.smallFace (moved P) b
  symm := ⟨fun _ _ ⟨e,ne,x,y,on,side⟩ => ⟨e,ne.symm,y,x,on,side⟩⟩
  loopless := ⟨fun _ ⟨_,ne,_,_,_,_⟩ => ne rfl⟩

private theorem reachArc (b : Bool) (v : P.Vertex)
    (h : Arc P.spherical P.smallFace (moved P) b v) :
    Relation.ReflTransGen (ArcAdj P.spherical P.smallFace (moved P) b) P.start v := by
  apply (SimpleGraph.reachable_iff_reflTransGen (G := arcGraph P b) _ _).mp
  cases b
  · obtain ⟨i,large,rfl⟩ := (rim_arc P v).mp h
    apply Parameters.path_reachable P.rim (i := ⟨0,by have := P.perimeter_large; omega⟩) (j := i)
      (Nat.zero_le _)
    intro k _ lt
    have hp := P.perimeter_large
    let j : Fin P.perimeter := ⟨k,by have := i.isLt; omega⟩
    have limits : j.val + 1 < P.perimeter := by change k + 1 < P.perimeter; omega
    have nextEq : next j = ⟨k+1,by have := i.isLt; omega⟩ := Fin.ext (Nat.mod_eq_of_lt limits)
    rw [← nextEq]
    exact SimpleGraph.Adj.reachable (show (arcGraph P false).Adj (P.rim j) (P.rim (next j)) from
      ⟨P.ringEdge j,P.source_ne_target (P.ringEdge j),Or.inl rfl,Or.inr rfl,(rimSide P j).mpr (by
        change k < 3
        omega),rfl⟩)
  · obtain ⟨i,rfl⟩ := (spine_arc P v).mp h
    rw [← P.spine_at_zero]
    apply Parameters.path_reachable P.spineAt (i := ⟨0,by omega⟩) (j := i) (Nat.zero_le _)
    intro k _ lt
    let j : Fin P.spineLength := ⟨k,by have := i.isLt; omega⟩
    exact SimpleGraph.Adj.reachable (show (arcGraph P true).Adj (P.spineAt j.castSucc) (P.spineAt j.succ) from
      ⟨P.spineEdge j,P.source_ne_target (P.spineEdge j),Or.inl rfl,Or.inr rfl,spineSide P j,rfl⟩)

private theorem no_chord : ¬ P.graph.Adj P.start P.finish := by
  intro h
  let zero : Fin P.perimeter := ⟨0,by have := P.perimeter_large; omega⟩
  let three : Fin P.perimeter := ⟨3,by have := P.perimeter_large; omega⟩
  have hp := P.perimeter_large
  rcases P.rim_neighbors_without_paths zero h ⟨three,rfl⟩ with prev | nxt
  · have eq := congrArg Fin.val (Sum.inl.inj prev)
    have diff : 3 = P.perimeter - 1 := by simpa [previous,zero] using eq
    omega
  · have eq := congrArg Fin.val (Sum.inl.inj nxt)
    change 3 = 1 % P.perimeter at eq
    rw [Nat.mod_eq_of_lt (by omega)] at eq
    contradiction

def splitData : FaceCut.Cut P.spherical where
  polygon := P.smallFace
  interior := by intro conflict; cases conflict
  first := P.start
  last := P.finish
  distinct := P.start_ne_finish
  no_chord := no_chord P
  moved := moved P
  meet := meet P
  reach := reachArc P

end NearEuler.EarGridBase

#print axioms NearEuler.EarGridBase.splitData
