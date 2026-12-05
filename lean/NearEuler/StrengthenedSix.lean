import NearEuler.StrengthenedSixFan
import Mathlib.Tactic.FinCases

namespace NearEuler.StrengthenedSix

set_option maxRecDepth 40000
set_option maxSynthPendingDepth 5000
set_option maxHeartbeats 0

def bEdge (j : Fin 3) : E := ⟨9+j.val,by have := j.isLt; omega⟩

def useB (u v : V) (j : Fin 3) : Bool :=
  let e := bEdge j
  decide ((u = src e ∧ v = dst e) ∨ (v = src e ∧ u = dst e))

private theorem useB_of_label {u v : V} {j : Fin 3}
    (same : map.edgeLabel (bEdge j) = s(u,v)) : useB u v j = true := by
  apply decide_eq_true_iff.mpr
  rcases Sym2.eq_iff.mp same with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact Or.inl ⟨hu.symm,hv.symm⟩
  · exact Or.inr ⟨hu.symm,hv.symm⟩

/-- The search records only which of the three edges on the long side of
the exterior have been traversed. The sole negative checks use length
less than six. -/
def coverSearch (origin : V) : ℕ → V → (Fin 3 → Bool) → Bool
  | 0, current, seen => current == origin && (List.finRange 3).all seen
  | k+1, current, seen => (List.finRange 30).any fun dest =>
      rimAdj current dest && coverSearch origin k dest (fun j => seen j || useB current dest j)

private theorem search_complete {u v : V} (w : H.Walk u v) (seen : Fin 3 → Bool)
    (coverage : ∀ j : Fin 3, seen j = true ∨ map.edgeLabel (bEdge j) ∈ w.edges) :
    coverSearch v w.length u seen = true := by
  induction w generalizing seen with
  | nil =>
    simp only [SimpleGraph.Walk.length_nil,coverSearch,beq_self_eq_true,Bool.true_and]
    exact List.all_eq_true.mpr (fun j _ => (coverage j).resolve_right List.not_mem_nil)
  | @cons a b z edge tail ih =>
    change (List.finRange 30).any (fun next =>
      rimAdj a next && coverSearch z tail.length next (fun j => seen j || useB a next j)) = true
    apply List.any_eq_true.mpr
    refine ⟨b,List.mem_finRange b,Bool.and_eq_true_iff.mpr ⟨edge,ih _ ?_⟩⟩
    intro j
    rcases coverage j with fromPrefix|fromWalk
    · exact Or.inl (by simp [fromPrefix])
    · change map.edgeLabel (bEdge j) ∈ s(a,b) :: tail.edges at fromWalk
      rcases List.mem_cons.mp fromWalk with first|remaining
      · exact Or.inl (by simp [useB_of_label first])
      · exact Or.inr remaining

private theorem short_check : ∀ u : V, ∀ k : Fin 6,
    coverSearch u k.val u (fun _ => false) = false := by decide +kernel

theorem open_boundary_edge {u : V} (w : H.Walk u u) (short : w.length < 6) :
    ∃ j : Fin 3, map.edgeLabel (bEdge j) ∉ w.edges := by
  classical
  by_contra none
  have all (j : Fin 3) : map.edgeLabel (bEdge j) ∈ w.edges := by
    by_contra missing
    exact none ⟨j,missing⟩
  have witness := search_complete w (fun _ => false) (fun j => Or.inr (all j))
  exact Bool.false_ne_true ((short_check u ⟨w.length,short⟩).symm.trans witness)

private def rung₁ (i : Fin 6) : E := ⟨24+i.val,by have := i.isLt; omega⟩
private def rung₂ (i : Fin 6) : E := ⟨30+i.val,by have := i.isLt; omega⟩

private theorem rung₁_sides : ∀ i : Fin 6, left (rung₁ i) = 5 ∧ right (rung₁ i) = 6 :=
  by decide +kernel
private theorem rung₂_sides : ∀ i : Fin 6, left (rung₂ i) = 6 ∧ right (rung₂ i) = 7 :=
  by decide +kernel
private theorem boundary_faces : ∀ j : Fin 3,
    left (bEdge j) = 0 ∧ right (bEdge j) = ⟨5+j.val,by have := j.isLt; omega⟩ := by
  decide +kernel

theorem selected_unseparated {u : V} (w : H.Walk u u) (short : w.length < 6) :
    (map.dualAway w.edges).Reachable 6 0 := by
  have fewer : w.edges.length < 6 := by simpa only [SimpleGraph.Walk.length_edges] using short
  obtain ⟨i,open₁⟩ := omitted_edge map.edgeLabel map.edgeLabel_inj rung₁
    (fun a b same => Fin.ext (by have h := congrArg Fin.val same; change 24+a.val = 24+b.val at h; omega))
    w.edges fewer
  obtain ⟨j,open₂⟩ := omitted_edge map.edgeLabel map.edgeLabel_inj rung₂
    (fun a b same => Fin.ext (by have h := congrArg Fin.val same; change 30+a.val = 30+b.val at h; omega))
    w.edges fewer
  obtain ⟨edge,exit⟩ := open_boundary_edge w short
  have reach₁ := (map.across_edge open₁).symm
  change (map.dualAway w.edges).Reachable (right (rung₁ i)) (left (rung₁ i)) at reach₁
  rw [(rung₁_sides i).1,(rung₁_sides i).2] at reach₁
  have reach₂ := map.across_edge open₂
  change (map.dualAway w.edges).Reachable (left (rung₂ j)) (right (rung₂ j)) at reach₂
  rw [(rung₂_sides j).1,(rung₂_sides j).2] at reach₂
  have out := (map.across_edge exit).symm
  change (map.dualAway w.edges).Reachable (right (bEdge edge)) (left (bEdge edge)) at out
  rw [(boundary_faces edge).1,(boundary_faces edge).2] at out
  fin_cases edge
  · exact reach₁.trans out
  · exact out
  · exact reach₂.trans out

def geometry : StrengthenedGeometry 6 1 where
  V := V
  W := W
  E := E
  F := F
  K := K
  H := H
  G := fanGraph
  boundary := rim
  skeleton := map
  triangulation := draw
  bipartite := bipartite
  chordless := chordless
  old_outer_neighbors := old_outer
  face_outer_neighbors := face_outer
  no_four_cycle := no_four_cycle
  selected := ⟨fun _ => 5,fun a b _ => Subsingleton.elim a b⟩
  face_length_six := fun _ => face6_large
  face_separation := fun i j ne => (ne (Subsingleton.elim i j)).elim
  no_short_separation := fun w lt _ => selected_unseparated w lt

/-- The smallest boundary case of the strengthened proposition has an
explicit 30-vertex skeleton and seven interior face centers. -/
theorem strengthened_six_one : Nonempty (StrengthenedRefutation 6 1) := by
  have path : fanGraph.Adj (.inl 0) (.inl 6) ∧ fanGraph.Adj (.inl 6) (.inl 7) ∧
      fanGraph.Adj (.inl 7) (.inl 3) := by decide +kernel
  have spokes : ∀ z ∈ ({(Sum.inl 0 : W),.inl 6,.inl 7,.inl 3} : Set W),
      fanGraph.Adj (.inr 3) z := by
    intro z membership
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at membership
    rcases membership with rfl|rfl|rfl|rfl <;> decide +kernel
  exact strengthened_of_bipartite_geometry geometry (by decide) (by decide)
    (6 : V) (7 : V) (3 : K) path spokes

end NearEuler.StrengthenedSix
