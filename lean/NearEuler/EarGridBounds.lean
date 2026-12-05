import NearEuler.EarGridRim

noncomputable section

namespace NearEuler.EarGrid

open EarStrip EarStrip.Parameters

variable (P : Parameters)

theorem two_from_labels {A : Type} {s : Set A} {a b : A}
    (contained : ∀ x ∈ s, x = a ∨ x = b) : s.ncard ≤ 2 := by
  have hs : s ⊆ {a,b} := fun x hx => by simpa using contained x hx
  have h := Set.ncard_le_ncard hs ((Set.finite_singleton b).insert a)
  by_cases eq : a = b
  · subst b
    simpa using h.trans (show ({a,a} : Set A).ncard ≤ 2 by simp)
  · simpa [Set.ncard_pair eq] using h

private theorem touching_rim {v : P.Vertex} (outside : v ∉ P.outer.vertices) (i : Fin P.perimeter)
    (adj : P.graph.Adj (P.rim i) v) : P.rim i = P.start ∨ P.rim i = P.finish := by
  rcases adj with ⟨j,a|a⟩ | ⟨a,b,_,src,_⟩ | ⟨j,a,b,_,src,_⟩
  · exact (outside ⟨next j,a.2.symm⟩).elim
  · exact (outside ⟨j,a.1.symm⟩).elim
  · rcases (P.spine_at_eq_rim a i).mp src.symm with h|h
    · exact Or.inl (congrArg P.rim (Fin.ext h.2))
    · exact Or.inr (congrArg P.rim (Fin.ext h.2))
  · exact (P.ear_at_ne_rim j a i src.symm).elim

theorem atMostTwoOuter : (boundary P).AtMostTwoOuterNeighbors := by
  intro v outside
  rcases v with base|⟨e,i⟩
  · apply two_from_labels (a := old P P.start) (b := old P P.finish)
    rintro x ⟨⟨j,rfl⟩,adj⟩
    have next : (H P).Adj (.inl base) (.inl (vertex P (P.rim j))) := adj
    obtain ⟨a,b,ha,hb,edge⟩ := adj_base P next
    have ev : b = P.rim j := (vertex_injective P hb).symm
    subst b
    have aOutside : a ∉ P.outer.vertices := by
      rintro ⟨k,rfl⟩
      exact outside ⟨k,congrArg Sum.inl ha.symm⟩
    rcases touching_rim P aOutside j edge.symm with eq|eq
    · exact Or.inl (congrArg (old P) eq)
    · exact Or.inr (congrArg (old P) eq)
  · apply two_from_labels (a := EdgeInflation.pathAt (M₂ P) (extra P) e i.castSucc.castSucc)
      (b := EdgeInflation.pathAt (M₂ P) (extra P) e i.succ.succ)
    rintro x ⟨_,adj⟩
    exact EdgeInflation.internal_neighbors (M₂ P) (extra P) e i adj

def selectedFace (j : Fin P.faces) : BaseF P := face P (P.pocket j)
  (fun h => by cases h) (fun h => by cases h)

theorem selectedFace_injective : Function.Injective (selectedFace P) := by
  intro i j same
  simpa [selectedFace,face,pocket,earFace] using same

theorem selectedFace_off_exterior (j : Fin P.faces) : selectedFace P j ≠ (S P).exterior := by
  rw [ext_eq]
  simp [selectedFace,face,pocket,exterior]

theorem selected_vertices (j : Fin P.faces) : {v | (S P).onFace (selectedFace P j) v} =
    old P '' (P.earBoundary j).vertices := by
  ext v
  change (S P).onFace (selectedFace P j) v ↔ _
  rw [selectedFace,old_face_vertices]
  simp only [Set.mem_image]
  tauto

theorem selected_length (j : Fin P.faces) :
    6 ≤ ({v | (S P).onFace (selectedFace P j) v} : Set (V P)).ncard := by
  rw [selected_vertices,Set.ncard_image_of_injective _ (old_injective P)]
  change 6 ≤ (Set.range (P.earBoundary j).label).ncard
  rw [Set.ncard_range_of_injective (P.earBoundary j).label.injective,Nat.card_eq_fintype_card,Fintype.card_fin]
  exact P.earBoundary_large

theorem selected_disjoint_from_boundary (j : Fin P.faces) :
    ({v | v ∈ (boundary P).vertices ∧ (S P).onFace (selectedFace P j) v} : Set (V P)) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨⟨i,rfl⟩,inside⟩
  change (old P (P.rim i)) ∈ {v : V P | (S P).onFace (selectedFace P j) v} at inside
  rw [selected_vertices] at inside
  obtain ⟨_,⟨k,rfl⟩,eq⟩ := inside
  exact P.ear_at_ne_rim j k i (old_injective P eq)

theorem selected_separation {i j : Fin P.faces} (different : i ≠ j) {u v : V P}
    (uFace : (S P).onFace (selectedFace P i) u) (vFace : (S P).onFace (selectedFace P j) v) :
    (P.faces : ENat) ≤ (H P).edist u v := by
  change _ ∈ {x | (S P).onFace (selectedFace P i) x} at uFace
  change _ ∈ {x | (S P).onFace (selectedFace P j) x} at vFace
  rw [selected_vertices] at uFace vFace
  obtain ⟨_,⟨a,rfl⟩,rfl⟩ := uFace
  obtain ⟨_,⟨b,rfl⟩,rfl⟩ := vFace
  change (P.faces : ENat) ≤ (H P).edist (old P (P.earAt i a)) (old P (P.earAt j b))
  rcases lt_or_gt_of_ne different with h|h
  · by_cases reach : (H P).Reachable (old P (P.earAt i a)) (old P (P.earAt j b))
    · obtain ⟨w,eq⟩ := reach.exists_walk_length_eq_edist
      rw [← eq]
      apply ENat.natCast_le_natCast.mpr
      have one := (P.height_ear i a).2
      have two := (P.height_ear j b).1
      have far := P.attach_spacing h
      have count := height_walk P w
      omega
    · rw [SimpleGraph.edist_eq_top_of_not_reachable reach]
      exact le_top
  · rw [SimpleGraph.edist_comm]
    by_cases reach : (H P).Reachable (old P (P.earAt j b)) (old P (P.earAt i a))
    · obtain ⟨w,eq⟩ := reach.exists_walk_length_eq_edist
      rw [← eq]
      apply ENat.natCast_le_natCast.mpr
      have one := (P.height_ear j b).2
      have two := (P.height_ear i a).1
      have far := P.attach_spacing h
      have count := height_walk P w
      omega
    · rw [SimpleGraph.edist_eq_top_of_not_reachable reach]
      exact le_top

private theorem middle_outer (v : P.Vertex) (on : (S P).onFace (middleFace P) (old P v)) :
    ∃ i, P.spineAt i = v := by
  change (cut P).on (cut P |>.tagged true) v at on
  exact (EarGridBase.spine_arc P v).mp (((cut P).on_tagged true v).mp on)

theorem face_outer_bound (f : BaseF P) (notExterior : f ≠ (S P).exterior) :
    ({v | v ∈ (boundary P).vertices ∧ (S P).onFace f v} : Set (V P)).ncard ≤ 2 := by
  rcases f with f|e
  · obtain ⟨f,k⟩ := f
    rcases f with f|e
    · obtain ⟨f,h⟩ := f
      rcases f with f|q
      · cases f with
        | none => exact (notExterior (ext_eq P).symm).elim
        | some tag =>
          rcases tag with s|j
          · cases s
            · exact (h rfl).elim
            · exact (k rfl).elim
          · change ({v | v ∈ (boundary P).vertices ∧ (S P).onFace (selectedFace P j) v} : Set (V P)).ncard ≤ 2
            rw [selected_disjoint_from_boundary]
            simp
      · cases q
        apply two_from_labels (a := old P P.start) (b := old P P.finish)
        rintro _ ⟨⟨i,rfl⟩,on⟩
        obtain ⟨j,same⟩ := middle_outer P (P.rim i) on
        rcases (P.spine_at_eq_rim j i).mp same with eq|eq
        · exact Or.inl (congrArg (old P ∘ P.rim) (Fin.ext eq.2))
        · exact Or.inr (congrArg (old P ∘ P.rim) (Fin.ext eq.2))
    · apply two_from_labels (a := old P ((M₀ P).source e.val)) (b := old P ((M₀ P).target e.val))
      rintro _ ⟨⟨i,rfl⟩,on⟩
      change FaceCone.At (M₀ P) e.val (P.rim i) at on
      exact on.imp (congrArg (old P)) (congrArg (old P))
  · apply two_from_labels (a := Sum.inl (Sum.inl ((M₁ P).source e.val)))
      (b := Sum.inl (Sum.inl ((M₁ P).target e.val)))
    rintro _ ⟨⟨i,rfl⟩,on⟩
    change FaceCone.At (M₁ P) e.val (.inl (P.rim i)) at on
    exact on.imp (congrArg (fun x => Sum.inl (Sum.inl x))) (congrArg (fun x => Sum.inl (Sum.inl x)))

end NearEuler.EarGrid

#print axioms NearEuler.EarGrid.atMostTwoOuter
#print axioms NearEuler.EarGrid.selected_separation
#print axioms NearEuler.EarGrid.face_outer_bound
