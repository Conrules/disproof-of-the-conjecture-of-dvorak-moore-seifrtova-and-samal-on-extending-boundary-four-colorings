import NearEuler.Profile
import NearEuler.Grid

namespace NearEuler.EarStrip.Parameters

variable (P : Parameters)

/-- The face on the short three-edge side, the opposite face, then the ears. -/
abbrev BoundedFace := Bool ⊕ Fin P.faces

def shortSide : P.BoundedFace := .inl false
def longSide : P.BoundedFace := .inl true
def earFace (j : Fin P.faces) : P.BoundedFace := .inr j

def onFace : P.BoundedFace → P.Vertex → Prop
  | .inl false, .inl i => i.val ≤ 3
  | .inl true, .inl i => i.val = 0 ∨ 3 ≤ i.val
  | .inl _, .inr (.inl _) => True
  | .inl true, .inr (.inr _) => True
  | .inl false, .inr (.inr _) => False
  | .inr j, v => v ∈ (P.earBoundary j).vertices

abbrev ExpandedVertex := P.Vertex ⊕ P.BoundedFace

def expandedAdj : P.ExpandedVertex → P.ExpandedVertex → Prop
  | .inl x, .inl y => P.graph.Adj x y
  | .inl x, .inr f => P.onFace f x
  | .inr f, .inl x => P.onFace f x
  | .inr _, .inr _ => False

def expanded : SimpleGraph P.ExpandedVertex where
  Adj := P.expandedAdj
  symm := ⟨by
    rintro (a|a) (b|b) h
    · exact P.graph.adj_symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (a|a) h
    · exact P.graph.irrefl h
    · exact h⟩

def center (f : P.BoundedFace) : P.ExpandedVertex := .inr f
def old (v : P.Vertex) : P.ExpandedVertex := .inl v

def centers : Set P.ExpandedVertex := Set.range P.center

def rimExpanded : Boundary P.expanded P.perimeter where
  label := ⟨fun i => P.old (P.rim i), fun _ _ eq => Sum.inl.inj (Sum.inl.inj eq)⟩
  edge i := P.outer.edge i

theorem centers_independent : P.expanded.IsIndepSet P.centers := by
  rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩ _ h
  exact h

theorem centers_interior : Disjoint P.centers P.rimExpanded.vertices := by
  rw [Set.disjoint_left]
  rintro _ ⟨f,rfl⟩ ⟨i,e⟩
  cases e

/-- Induced deletion of the face centers is exactly the skeleton. -/
def deleteCenters : P.graph ≃g P.expanded.induce P.centersᶜ where
  toFun v := ⟨P.old v, by rintro ⟨f,h⟩; cases h⟩
  invFun x := match x with
    | ⟨.inl v,_⟩ => v
    | ⟨.inr f,h⟩ => (h ⟨f,rfl⟩).elim
  left_inv _ := rfl
  right_inv := by
    rintro ⟨v|f,h⟩
    · rfl
    · exact (h ⟨f,rfl⟩).elim
  map_rel_iff' := Iff.rfl

def expandedHue (v : P.ExpandedVertex) : Hue :=
  match v with
  | .inl x => if P.parity x = 0 then 0 else 1
  | .inr _ => 2

private theorem h01 : (0 : Hue) ≠ 1 := by decide
private theorem h02 : (0 : Hue) ≠ 2 := by decide
private theorem h12 : (1 : Hue) ≠ 2 := by decide

def coloring : P.expanded.Coloring Hue := SimpleGraph.Coloring.mk P.expandedHue (by
  rintro (a|a) (b|b) adj
  · have ne := P.parity_adj adj
    have ka := P.parity_lt a
    have kb := P.parity_lt b
    change (if P.parity a = 0 then (0 : Hue) else 1) ≠
      (if P.parity b = 0 then 0 else 1)
    split <;> split
    · omega
    · exact h01
    · exact h01.symm
    · omega
  · change (if P.parity a = 0 then (0 : Hue) else 1) ≠ (2 : Hue)
    split
    · exact h02
    · exact h12
  · change (2 : Hue) ≠ (if P.parity b = 0 then 0 else 1)
    split
    · exact h02.symm
    · exact h12.symm
  · exact False.elim adj)

theorem rim_hue (i : Fin P.perimeter) :
    P.coloring (P.rimExpanded.label i) = alternatingHue i.val := rfl

theorem viable : Viable P.rimExpanded P.coloring (Grid.chosenColors P.perimeter) :=
  Grid.chosen_viable _ _ P.perimeter_large P.perimeter_even (P.rim_hue)

theorem no_extension : ¬ Extends P.rimExpanded (Grid.chosenColors P.perimeter) :=
  Grid.blocks_at_common_neighbor _ P.perimeter_large (P.center P.shortSide) (fun i => by
    have hi := i.isLt
    change i.val ≤ 3
    omega)

end NearEuler.EarStrip.Parameters
