import NearEuler.StrengthenedSixMap

namespace NearEuler.StrengthenedSix

set_option maxRecDepth 40000
set_option maxSynthPendingDepth 5000
set_option maxHeartbeats 0

def rimOld : Boundary H 6 where
  label := ⟨fun i => i.castLE (by decide),
    fun _ _ eq => Fin.ext (congrArg (fun u : V => u.val) eq)⟩
  edge := by decide +kernel

def centerFace (f : K) : F := ⟨f.val+1,by have := f.isLt; omega⟩

def fanGraph : SimpleGraph W where
  Adj a b := match a,b with
    | .inl u,.inl v => H.Adj u v
    | .inl u,.inr f | .inr f,.inl u => on (centerFace f) u
    | .inr _,.inr _ => False
  symm := ⟨by rintro (a|a) (b|b) h; exacts [h.symm,h,h,h]⟩
  loopless := ⟨by rintro (a|a) h; exacts [H.loopless.irrefl a h,h]⟩

instance : DecidableRel fanGraph.Adj := by
  intro u v
  rcases u with a|a <;> rcases v with b|b
  · exact inferInstanceAs (Decidable (H.Adj a b))
  · exact inferInstanceAs (Decidable (on (centerFace b) a))
  · exact inferInstanceAs (Decidable (on (centerFace a) b))
  · exact inferInstanceAs (Decidable False)

def rim : Boundary fanGraph 6 where
  label := ⟨fun i => .inl (rimOld.label i),fun _ _ e => rimOld.label.injective (Sum.inl.inj e)⟩
  edge i := rimOld.edge i

def draw : PlaneFan (K := K) map fanGraph rim where
  bounded :=
    { toFun := fun f => ⟨centerFace f,fun e => by
        have h := congrArg Fin.val e
        change f.val + 1 = 0 at h
        omega⟩
      invFun := fun f => ⟨f.val.val-1,by have := f.val.isLt; omega⟩
      left_inv := fun f => Fin.ext (by simp [centerFace])
      right_inv := by
        intro f
        have a : f.val.val ≠ 0 := fun z => f.property (Fin.ext z)
        apply Subtype.ext
        apply Fin.ext
        simp only [centerFace]
        omega }
  labels := Equiv.refl _
  boundary := rimOld
  outer_vertices := by
    change ∀ v, on 0 v ↔ ∃ i : Fin 6, rimOld.label i = v
    decide +kernel
  outer_edges := by
    change ∀ e, atFace e 0 ↔ ∃ i : Fin 6,
      (src e = rimOld.label i ∧ dst e = rimOld.label (next i)) ∨
      (dst e = rimOld.label i ∧ src e = rimOld.label (next i))
    decide +kernel
  boundary_label := fun _ => rfl
  adjacent_old := fun _ _ => Iff.rfl
  adjacent_center := fun _ _ => Iff.rfl
  adjacent_centers := fun _ _ h => h

def shade (u : V) : Fin 2 := sidesColor[u.val]?.getD 0

theorem bipartite : H.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk shade (by
    have valid : ∀ u v, H.Adj u v → shade u ≠ shade v := by decide +kernel
    exact fun {_ _} => valid _ _)⟩

private def rimSet : Finset V := (List.finRange 6).toFinset.image rimOld.label

private theorem rim_vertices : rimOld.vertices = (rimSet : Set V) := by
  ext v
  simp [Boundary.vertices,rimSet,eq_comm]

instance (u v : V) : Decidable (rimOld.edgeVertices u v) := by
  unfold Boundary.edgeVertices
  infer_instance

theorem chordless : rimOld.Chordless := by
  have finiteCheck : ∀ u v, u ∈ rimSet → v ∈ rimSet → H.Adj u v → rimOld.edgeVertices u v := by
    decide +kernel
  intro u v a b edge
  rw [rim_vertices] at a b
  exact finiteCheck u v a b edge

theorem old_outer : rimOld.AtMostTwoOuterNeighbors := by
  have finiteCheck : ∀ v, v ∉ rimSet → (rimSet.filter (H.Adj v)).card ≤ 2 := by
    decide +kernel
  intro v inside
  rw [rim_vertices] at inside
  have set : ({u | u ∈ rimOld.vertices ∧ H.Adj v u} : Set V) =
      (rimSet.filter (H.Adj v) : Set V) := by
    ext w
    simp [rim_vertices]
  rw [set,Set.ncard_coe_finset]
  exact finiteCheck v inside

theorem face_outer (f : K) :
    ({v | v ∈ rimOld.vertices ∧ on (centerFace f) v} : Set V).ncard ≤ 2 := by
  have finiteCheck : ∀ f : K, (rimSet.filter (on (centerFace f))).card ≤ 2 := by
    decide +kernel
  have set : ({v | v ∈ rimOld.vertices ∧ on (centerFace f) v} : Set V) =
      (rimSet.filter (on (centerFace f)) : Set V) := by
    ext w
    simp [rim_vertices]
  rw [set,Set.ncard_coe_finset]
  exact finiteCheck f

theorem face6_large : 6 ≤ ({v | on 6 v} : Set V).ncard := by
  have onSet : ({v | on 6 v} : Set V) = ((polygons[6]?.getD []).toFinset : Set V) := by
    ext v
    simp [on]
  rw [onSet,Set.ncard_coe_finset]
  decide +kernel

private theorem common_unique : ∀ a b : V, a ≠ b → ∀ x, H.Adj a x → H.Adj b x →
    ∀ y, H.Adj a y → H.Adj b y → x = y := by decide +kernel

theorem no_four_cycle : IsEmpty (Boundary H 4) := ⟨fun C => by
  have fromZero : H.Adj (C.label 0) (C.label 1) :=
    show H.Adj (C.label 0) (C.label (next 0)) from C.edge 0
  have oneTwo : H.Adj (C.label 1) (C.label 2) :=
    show H.Adj (C.label 1) (C.label (next 1)) from C.edge 1
  have twoThree : H.Adj (C.label 2) (C.label 3) :=
    show H.Adj (C.label 2) (C.label (next 2)) from C.edge 2
  have threeZero : H.Adj (C.label 3) (C.label 0) :=
    show H.Adj (C.label 3) (C.label (next 3)) from C.edge 3
  have ne : C.label 0 ≠ C.label 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (C.label.injective h)
  have eq := common_unique _ _ ne _ fromZero oneTwo.symm _ threeZero.symm twoThree
  exact (by decide : (1 : Fin 4) ≠ 3) (C.label.injective eq)⟩

end NearEuler.StrengthenedSix
