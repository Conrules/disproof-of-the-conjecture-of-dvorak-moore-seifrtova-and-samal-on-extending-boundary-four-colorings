import NearEuler.Counterexamples

namespace NearEuler

namespace SphericalPolygonMap

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F] {H : SimpleGraph V}

def edgeLabel (S : SphericalPolygonMap H E F) (e : E) : Sym2 V :=
  s(S.source e,S.target e)

theorem edgeLabel_inj (S : SphericalPolygonMap H E F) :
    Function.Injective S.edgeLabel :=
  fun _ _ h => S.edges_unique _ _ (Sym2.eq_iff.mp h)

/-- Dual adjacency with any boundary edges traversed by the walk suppressed. -/
def dualAway (S : SphericalPolygonMap H E F) (blocked : List (Sym2 V)) : SimpleGraph F where
  Adj f g := ∃ e, S.edgeLabel e ∉ blocked ∧
    ((f = S.firstFace e ∧ g = S.secondFace e) ∨ (g = S.firstFace e ∧ f = S.secondFace e))
  symm := ⟨by rintro _ _ ⟨e,h,sides⟩; exact ⟨e,h,sides.symm⟩⟩
  loopless := ⟨by
    rintro _ ⟨e,_,sides⟩
    have same := sides.elim id id
    exact S.faces_distinct e (same.1.symm.trans same.2)⟩

theorem across_edge (S : SphericalPolygonMap H E F) {blocked : List (Sym2 V)} {e : E}
    (openEdge : S.edgeLabel e ∉ blocked) :
    (S.dualAway blocked).Reachable (S.firstFace e) (S.secondFace e) :=
  SimpleGraph.Adj.reachable ⟨e,openEdge,Or.inl ⟨rfl,rfl⟩⟩

end SphericalPolygonMap

theorem omitted_edge {E V : Type} {n : Nat} (label : E → Sym2 V)
    (labelInj : Function.Injective label) (f : Fin n → E) (fInj : Function.Injective f)
    (blocked : List (Sym2 V)) (fewer : blocked.length < n) :
    ∃ i, label (f i) ∉ blocked := by
  classical
  by_contra! all
  let candidates : Finset (Sym2 V) := Finset.univ.image (fun i => label (f i))
  have subset : candidates ⊆ blocked.toFinset := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact List.mem_toFinset.mpr (all i)
  have card : candidates.card = n := by
    change (Finset.univ.image (label ∘ f)).card = n
    rw [Finset.card_image_of_injective _ (labelInj.comp fInj),Finset.card_univ,Fintype.card_fin]
  have h := Finset.card_le_card subset
  rw [card] at h
  have b := List.toFinset_card_le blocked
  omega

namespace EarStrip.Parameters

variable (P : Parameters)

def farSpine (i : Fin P.perimeter) : Fin P.spineLength :=
  ⟨P.span + 1 + i.val,by have := i.isLt; have := P.threshold_large; unfold spineLength span; omega⟩

theorem farSpine_unmarked (i : Fin P.perimeter) : P.marker (P.farSpine i) = none := by
  apply P.marker_eq_none.mpr
  intro j h
  have bound := P.attach_bound j
  have eq := congrArg Fin.val h
  change P.attach j = P.span + 1 + i.val at eq
  omega

theorem farSpine_inj : Function.Injective P.farSpine := by
  intro i j h
  have same := congrArg Fin.val h
  change P.span + 1 + i.val = P.span + 1 + j.val at same
  apply Fin.ext
  omega

/-- Every selected face remains connected to the exterior in the dual after
deleting the edges traversed by any walk shorter than the boundary.
The walk need not be closed. -/
theorem selected_face_unseparated {u v : P.Vertex} (walk : P.graph.Walk u v)
    (short : walk.length < P.perimeter) (j : Fin P.faces) :
    (P.spherical.dualAway walk.edges).Reachable (P.pocket j) P.exterior := by
  have rshort : walk.edges.length < P.perimeter := by simpa only [walk.length_edges] using short
  obtain ⟨i, hi⟩ := omitted_edge P.spherical.edgeLabel P.spherical.edgeLabel_inj
    P.ringEdge (fun _ _ h => Sum.inl.inj h) walk.edges rshort
  obtain ⟨k, hk⟩ := omitted_edge P.spherical.edgeLabel P.spherical.edgeLabel_inj
    (fun i => P.spineEdge (P.farSpine i))
    (fun _ _ h => P.farSpine_inj (Sum.inl.inj (Sum.inr.inj h))) walk.edges rshort
  have eshort : walk.edges.length < P.earLength := by
    have h := P.threshold_large
    have long := P.ear_long
    omega
  obtain ⟨a, ha⟩ := omitted_edge P.spherical.edgeLabel P.spherical.edgeLabel_inj
    (P.earEdge j) (fun _ _ h => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2)
    walk.edges eshort
  have fromPocket : (P.spherical.dualAway walk.edges).Reachable (P.pocket j) P.wideFace :=
    (P.spherical.across_edge ha).symm
  have cut := P.spherical.across_edge hk
  change (P.spherical.dualAway walk.edges).Reachable P.smallFace
    ((P.marker (P.farSpine k)).elim P.wideFace P.pocket) at cut
  rw [P.farSpine_unmarked] at cut
  have exit := P.spherical.across_edge hi
  change (P.spherical.dualAway walk.edges).Reachable P.exterior
    (if i.val < 3 then P.smallFace else P.wideFace) at exit
  split at exit
  · exact fromPocket.trans (cut.symm.trans exit.symm)
  · exact fromPocket.trans exit.symm

theorem no_four_cycle : IsEmpty (Boundary P.graph 4) := ⟨fun C => by
  have large := P.perimeter_large
  have threshold := P.threshold_large
  have eq := P.short_cycle C (by decide : 3 ≤ 4) (by omega)
  have counting := C.card_le_if_embeds_into_cycle P.outer.label P.outer.label.injective
    (fun i => eq ▸ (show P.outer.label i ∈ P.outer.vertices from ⟨i,rfl⟩))
  simp only [Fintype.card_fin] at counting
  omega⟩

end EarStrip.Parameters

/-- A witness to the geometric counterexample, with the original two
separation conditions expressed in the inherited face dual. -/
structure Refutation (perimeter amount : Nat) where
  witness : Counterexample perimeter amount perimeter
  no_four_cycle : IsEmpty (Boundary witness.H 4)
  no_short_separation :
    letI : Fintype witness.V := witness.finiteV
    letI : Fintype witness.E := witness.finiteE
    letI : Fintype witness.F := witness.finiteF
    ∀ {u v} (walk : witness.H.Walk u v), walk.length < perimeter →
      ∀ j, (witness.skeleton.dualAway walk.edges).Reachable
        (witness.triangulation.bounded (witness.selected j)).1 witness.skeleton.exterior

theorem conjecture4_counterexample (perimeter amount : Nat) (large : 6 ≤ perimeter)
    (even : perimeter % 2 = 0) (positive : 0 < amount) : Nonempty (Refutation perimeter amount) := by
  let P : EarStrip.Parameters := ⟨perimeter,amount,perimeter,large,even,positive,le_rfl⟩
  exact ⟨⟨P.counterexample,P.no_four_cycle,
    fun walk short j => P.selected_face_unseparated walk short j⟩⟩

end NearEuler
