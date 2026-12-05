import NearEuler.EarGridRim

noncomputable section

namespace NearEuler.EarGrid

open EarStrip

variable (P : Parameters)

def barPath (i : Fin 4) : V P := EdgeInflation.pathAt (M₂ P) (extra P) (bar P) i

theorem barPath_injective : Function.Injective (barPath P) :=
  EdgeInflation.pathAt_injective (M₂ P) (extra P) (bar P)

@[simp] theorem bar_zero : barPath P 0 = old P P.start :=
  EdgeInflation.pathAt_zero (M₂ P) (extra P) (bar P)

@[simp] theorem bar_last : barPath P 3 = old P P.finish :=
  EdgeInflation.pathAt_last (M₂ P) (extra P) (bar P)

theorem bar_step (i : Fin 3) : (H P).Adj (barPath P i.castSucc) (barPath P i.succ) :=
  EdgeInflation.edge_adj (M₂ P) (extra P) ⟨bar P,i⟩

private theorem bar_not_diagonal : ¬ (H P).Adj (barPath P 0) (barPath P 2) := by
  intro adj
  have loc : barPath P 2 = .inr ⟨bar P,⟨1,by change 1 < 2; decide⟩⟩ :=
    EdgeInflation.pathAt_internal (M₂ P) (extra P) (bar P) (2 : Fin 4)
      (by change 0 < 2; decide) (by change 2 ≤ 2; decide)
  have hit := EdgeInflation.internal_neighbors (M₂ P) (extra P) (bar P)
    ⟨1,by change 1 < 2; decide⟩ (loc ▸ adj.symm)
  rcases hit with eq|eq
  · have same : barPath P 0 = barPath P 1 := eq
    have impossible := congrArg Fin.val (barPath_injective P same)
    change 0 = 1 at impossible
    omega
  · have same : barPath P 0 = barPath P 3 := eq
    have impossible := congrArg Fin.val (barPath_injective P same)
    change 0 = 3 at impossible
    omega

private theorem bar_not_closed : ¬ (H P).Adj (barPath P 0) (barPath P 3) := by
  rw [bar_zero,bar_last,old_adj_iff]
  exact (cut P).no_chord

private theorem four_cycle_cannot_use_bar (C : Boundary (H P) 4)
    (i : Fin (extra P (bar P))) (inside : Sum.inr ⟨bar P,i⟩ ∈ C.vertices) : False := by
  have contain : Set.range (barPath P) ⊆ C.vertices := by
    rintro _ ⟨k,rfl⟩
    exact EdgeInflation.whole_cycle_path (M₂ P) (extra P) C (by decide) (bar P) i inside k
  have cc : C.vertices.ncard = 4 := by
    change (Set.range C.label).ncard = 4
    rw [Set.ncard_range_of_injective C.label.injective,Nat.card_eq_fintype_card,Fintype.card_fin]
  have pc : (Set.range (barPath P)).ncard = 4 := by
    rw [Set.ncard_range_of_injective (barPath_injective P),Nat.card_eq_fintype_card,Fintype.card_fin]
  have equal : Set.range (barPath P) = C.vertices :=
    Set.eq_of_subset_of_ncard_le contain (by rw [cc,pc])
  have uniqueAdj {v : V P} (vC : v ∈ C.vertices) (adj : (H P).Adj (barPath P 0) v) :
      v = barPath P 1 := by
    rw [← equal] at vC
    obtain ⟨k,rfl⟩ := vC
    fin_cases k
    · exact (adj.ne rfl).elim
    · rfl
    · exact (bar_not_diagonal P adj).elim
    · exact (bar_not_closed P adj).elim
  obtain ⟨z,hz⟩ := contain ⟨0,rfl⟩
  have forward := C.edge z
  rw [hz] at forward
  have backward := C.edge (previous z)
  rw [next_previous,hz] at backward
  exact next_ne_previous (by decide : 3 ≤ 4) z
    (C.label.injective ((uniqueAdj ⟨next z,rfl⟩ forward).trans
      (uniqueAdj ⟨previous z,rfl⟩ backward.symm).symm))

private theorem four_cycle_base (C : Boundary (H P) 4)
    (onlyBase : ∀ k : Fin 4, ∃ u : BaseV P, C.label k = .inl u) : False := by
  classical
  have labels (k : Fin 4) : ∃ u : P.Vertex, C.label k = old P u := by
    obtain ⟨u,hu⟩ := onlyBase k
    obtain ⟨v,hv⟩ := onlyBase (next k)
    have adj := C.edge k
    rw [hu,hv] at adj
    obtain ⟨a,_,same,_,_⟩ := adj_base P adj
    exact ⟨a,hu.trans (congrArg Sum.inl same)⟩
  let lower (k : Fin 4) := (labels k).choose
  have label_eq (k : Fin 4) : C.label k = old P (lower k) := (labels k).choose_spec
  have inj : Function.Injective lower := by
    intro u v eq
    apply C.label.injective
    rw [label_eq,label_eq,eq]
  have cycle : Boundary P.graph 4 := ⟨⟨lower,inj⟩,fun k => by
    change P.graph.Adj (lower k) (lower (next k))
    exact (old_adj_iff P).mp (by simpa only [label_eq] using C.edge k)⟩
  exact P.no_four_cycle.false cycle

theorem no_four_cycle : IsEmpty (Boundary (H P) 4) := ⟨fun C => by
  apply four_cycle_base P C
  intro k
  cases eq : C.label k with
  | inl v => exact ⟨v,rfl⟩
  | inr idx =>
    obtain ⟨e,i⟩ := idx
    have hit : Sum.inr ⟨e,i⟩ ∈ C.vertices := ⟨k,eq⟩
    rcases e with ((e|q)|v)|v
    · exact i.elim0
    · cases q
      exact (four_cycle_cannot_use_bar P C i hit).elim
    · have bound := EdgeInflation.inflated_order_le_cycle (M₂ P) (extra P) C (by decide)
        (.inl (.inr v)) i hit
      have := extra_first_spoke P v
      have := P.perimeter_large
      omega
    · have bound := EdgeInflation.inflated_order_le_cycle (M₂ P) (extra P) C (by decide)
        (.inr v) i hit
      have := extra_second_spoke P v
      have := P.perimeter_large
      omega⟩

end NearEuler.EarGrid

#print axioms NearEuler.EarGrid.no_four_cycle
