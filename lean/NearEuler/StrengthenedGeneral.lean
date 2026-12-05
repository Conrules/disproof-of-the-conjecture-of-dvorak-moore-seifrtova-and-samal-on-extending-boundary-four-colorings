import NearEuler.EarGridBounds
import NearEuler.EarGridCycles
import NearEuler.EarGridDual

noncomputable section

namespace NearEuler.EarGrid

open EarStrip

variable (P : Parameters)

abbrev Bounded := {f : BaseF P // f ≠ (S P).exterior}
abbrev Expanded := V P ⊕ Bounded P

private def expandedAdj : Expanded P → Expanded P → Prop
  | .inl u, .inl v => (H P).Adj u v
  | .inr f, .inl v => (S P).onFace f.val v
  | .inl v, .inr f => (S P).onFace f.val v
  | .inr _, .inr _ => False

def graph : SimpleGraph (Expanded P) where
  Adj := expandedAdj P
  symm := ⟨by rintro (a|a) (b|b) h <;> first | exact (H P).adj_symm h | exact h⟩
  loopless := ⟨by rintro (a|a) h; exact (H P).irrefl h; exact h⟩

def rim : Boundary (graph P) P.perimeter where
  label := ⟨fun i => .inl ((boundary P).label i),fun _ _ eq => (boundary P).label.injective (Sum.inl.inj eq)⟩
  edge := (boundary P).edge

def fan : PlaneFan (K := Bounded P) (S P) (graph P) (rim P) where
  bounded := Equiv.refl _
  labels := Equiv.refl _
  boundary := boundary P
  outer_vertices := outer_vertices P
  outer_edges := outer_edges P
  boundary_label := fun _ => rfl
  adjacent_old := fun _ _ => Iff.rfl
  adjacent_center := fun _ _ => Iff.rfl
  adjacent_centers := fun _ _ h => h

def geometry : StrengthenedGeometry P.perimeter P.faces where
  V := V P
  W := Expanded P
  E := E P
  F := BaseF P
  K := Bounded P
  finiteW := by classical exact Fintype.ofFinite _
  H := H P
  G := graph P
  boundary := rim P
  skeleton := S P
  triangulation := fan P
  bipartite := bipartite P
  chordless := chordless P
  old_outer_neighbors := atMostTwoOuter P
  face_outer_neighbors := fun f => face_outer_bound P f.val f.property
  no_four_cycle := no_four_cycle P
  selected := ⟨fun j => ⟨selectedFace P j,selectedFace_off_exterior P j⟩,
    fun a b eq => selectedFace_injective P (congrArg Subtype.val eq)⟩
  face_length_six := selected_length P
  face_separation := fun _ _ distinct _ hv _ hw => selected_separation P distinct hv hw
  no_short_separation := by
    intro u w short j
    exact unseparated P w.edges (by simpa only [SimpleGraph.Walk.length_edges] using short) j

private theorem middle_bounded : middleFace P ≠ (S P).exterior := by
  rw [ext_eq]
  intro eq
  cases eq

private def center : Bounded P := ⟨middleFace P,middle_bounded P⟩

private theorem bar_on_middle (i : Fin 4) : (S P).onFace (middleFace P) (barPath P i) := by
  by_cases beforeEnd : i.val < 3
  · let j : Fin 3 := ⟨i.val,beforeEnd⟩
    have src : (S P).source (⟨bar P,j⟩ : E P) = barPath P i :=
      congrArg (barPath P) (Fin.ext rfl)
    exact (S P).edge_onFace _ _ _ (Or.inl src.symm) (bar_in_middle P j)
  · have eq : i = 3 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact (S P).edge_onFace _ (⟨bar P,2⟩ : E P) _ (Or.inr rfl) (bar_in_middle P 2)

private theorem middle_spokes :
    ∀ w ∈ ({Sum.inl (old P P.start),Sum.inl (barPath P 1),
      Sum.inl (barPath P 2),Sum.inl (old P P.finish)} : Set (Expanded P)),
      (graph P).Adj (.inr (center P)) w := by
  intro w hw
  rw [← bar_zero,← bar_last] at hw
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact bar_on_middle P 0
  · exact bar_on_middle P 1
  · exact bar_on_middle P 2
  · exact bar_on_middle P 3

theorem refutation : Nonempty (StrengthenedRefutation P.perimeter P.faces) := by
  have h := P.perimeter_large
  apply strengthened_of_bipartite_geometry (geometry P) h P.perimeter_even
    (barPath P 1) (barPath P 2) (center P)
  · change (H P).Adj (old P P.start) (barPath P 1) ∧
      (H P).Adj (barPath P 1) (barPath P 2) ∧
      (H P).Adj (barPath P 2) (old P P.finish)
    rw [← bar_zero,← bar_last]
    exact ⟨bar_step P 0, bar_step P 1, bar_step P 2⟩
  · exact middle_spokes P

end NearEuler.EarGrid

namespace NearEuler

/-- All-parameter form of Proposition 4.1 in the polygon-map model. -/
theorem strengthened_proposition4_1 (perimeter amount : ℕ) (large : 6 ≤ perimeter)
    (even : perimeter % 2 = 0) (positive : 0 < amount) :
    Nonempty (StrengthenedRefutation perimeter amount) :=
  EarGrid.refutation ⟨perimeter,amount,perimeter,large,even,positive,le_rfl⟩

end NearEuler

#print axioms NearEuler.strengthened_proposition4_1
