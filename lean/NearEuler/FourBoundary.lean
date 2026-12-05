import NearEuler.Grid
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

namespace NearEuler

private def displacement (p q : Point) : Point := (q.1 - p.1, q.2 - p.2)

private theorem displacement_hue (p q : Point) :
    gridHue (displacement p q) = gridHue q - gridHue p := by
  simp only [gridHue, displacement, Int.cast_add, Int.cast_sub]
  ring

private theorem displacement_color (p q : Point) :
    gridColor (displacement p q) = gridColor q - gridColor p := by
  ext <;> simp [gridColor, displacement, Int.cast_sub]

/-- The two labels together distinguish each of the six direction vectors. -/
private theorem step_determined {s t : Point} (hs : s ∈ gridSteps) (ht : t ∈ gridSteps)
    (hue : gridHue s = gridHue t) (color : gridColor s = gridColor t) : s = t := by
  simp only [gridSteps, List.mem_cons, List.not_mem_nil, or_false] at hs ht
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact False.elim (absurd hue (by decide)) |
      exact False.elim (absurd color (by decide))

private theorem step_nonzero_color {s : Point} (hs : s ∈ gridSteps) : gridColor s ≠ 0 := by
  simp only [gridSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem grid_adjacent_color {p q : Point} (h : GridAdjacent p q) :
    gridColor p ≠ gridColor q := by
  intro eq
  have nz := step_nonzero_color (show displacement p q ∈ gridSteps from h)
  exact nz (by rw [displacement_color, eq, sub_self])

private theorem rainbow_differences :
    ∀ a b c d : Color, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      b - a = d - c ∧ c - b = a - d := by
  let code : Fin 4 → Color := ![(0,0), (0,1), (1,0), (1,1)]
  have onto : Function.Surjective code := by
    rintro ⟨x,y⟩
    change Fin 2 at x y
    fin_cases x <;> fin_cases y
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  have finite : ∀ a b c d : Fin 4,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      code b - code a = code d - code c ∧ code c - code b = code a - code d := by decide
  intro a b c d
  obtain ⟨i, rfl⟩ := onto a
  obtain ⟨j, rfl⟩ := onto b
  obtain ⟨k, rfl⟩ := onto c
  obtain ⟨l, rfl⟩ := onto d
  intro hij hik hil hjk hjl hkl
  exact finite i j k l (hij ∘ congrArg code) (hik ∘ congrArg code) (hil ∘ congrArg code)
    (hjk ∘ congrArg code) (hjl ∘ congrArg code) (hkl ∘ congrArg code)

/-- A closed walk of length four in the triangular lattice with equal
opposite hues cannot use four different parity colors. -/
theorem grid_four_not_rainbow (q : Fin 4 → Point)
    (edge : ∀ i : Fin 4, GridAdjacent (q i) (q (next i)))
    (opposite_even : gridHue (q 0) = gridHue (q 2))
    (opposite_odd : gridHue (q 1) = gridHue (q 3)) :
    ¬ Function.Injective (gridColor ∘ q) := by
  intro inj
  have hColor := rainbow_differences _ _ _ _
    (inj.ne (by decide : (0 : Fin 4) ≠ 1)) (inj.ne (by decide : (0 : Fin 4) ≠ 2))
    (inj.ne (by decide : (0 : Fin 4) ≠ 3)) (inj.ne (by decide : (1 : Fin 4) ≠ 2))
    (inj.ne (by decide : (1 : Fin 4) ≠ 3)) (inj.ne (by decide : (2 : Fin 4) ≠ 3))
  have step (i : Fin 4) : displacement (q i) (q (next i)) ∈ gridSteps := edge i
  have h02 := step_determined (step 0) (step 2)
    (by change gridHue (displacement (q 0) (q 1)) = gridHue (displacement (q 2) (q 3))
        rw [displacement_hue, displacement_hue, opposite_even, opposite_odd])
    (by change gridColor (displacement (q 0) (q 1)) = gridColor (displacement (q 2) (q 3))
        rw [displacement_color, displacement_color]
        exact hColor.1)
  have h13 := step_determined (step 1) (step 3)
    (by change gridHue (displacement (q 1) (q 2)) = gridHue (displacement (q 3) (q 0))
        rw [displacement_hue, displacement_hue, opposite_even, opposite_odd])
    (by change gridColor (displacement (q 1) (q 2)) = gridColor (displacement (q 3) (q 0))
        rw [displacement_color, displacement_color]
        exact hColor.2)
  have eq : q 0 = q 2 := by
    apply Prod.ext
    · have hA := congrArg Prod.fst h02
      have hB := congrArg Prod.fst h13
      change (q 1).1 - (q 0).1 = (q 3).1 - (q 2).1 at hA
      change (q 2).1 - (q 1).1 = (q 0).1 - (q 3).1 at hB
      omega
    · have hA := congrArg Prod.snd h02
      have hB := congrArg Prod.snd h13
      change (q 1).2 - (q 0).2 = (q 3).2 - (q 2).2 at hA
      change (q 2).2 - (q 1).2 = (q 0).2 - (q 3).2 at hB
      omega
  exact inj.ne (by decide : (0 : Fin 4) ≠ 2) (congrArg gridColor eq)

variable {V : Type*} {G : SimpleGraph V} {C : Boundary G 4}
variable {h : G.Coloring Hue} {p : Fin 4 → Color}

private theorem viable_adjacent_distinct (viable : Viable C h p) (i : Fin 4) :
    p i ≠ p (next i) := by
  obtain ⟨q, along, hue, shade⟩ := viable
  rw [← shade i, ← shade (next i)]
  exact grid_adjacent_color (along i)

theorem viable_four_missing_color
    (he : h (C.label 0) = h (C.label 2)) (ho : h (C.label 1) = h (C.label 3))
    (viable : Viable C h p) : ∃ c : Color, ∀ i : Fin 4, p i ≠ c := by
  classical
  by_contra! all
  have surj : Function.Surjective p := fun c => all c
  have card : Fintype.card (Fin 4) = Fintype.card Color := by decide
  have inj := ((Fintype.bijective_iff_surjective_and_card p).mpr ⟨surj, card⟩).1
  obtain ⟨q, along, hue, shade⟩ := viable
  have eh : gridHue (q 0) = gridHue (q 2) := (hue 0).trans (he.trans (hue 2).symm)
  have oh : gridHue (q 1) = gridHue (q 3) := (hue 1).trans (ho.trans (hue 3).symm)
  apply grid_four_not_rainbow q along eh oh
  intro i j eq
  apply inj
  exact (shade i).symm.trans (eq.trans (shade j))

private theorem cross_or_opposite :
    ∀ i j : Fin 4, j = next i ∨ i = next j ∨ i = j ∨
      (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by
  decide

private theorem third_hue_unique :
    ∀ a b x y : Hue, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by
  exact (by decide : ∀ a b x y : Fin 3,
    a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y)

/-- Four-boundary extension needs only a proper hue in which opposite
boundary vertices agree. In particular, planarity is unnecessary under
this hue hypothesis. -/
theorem four_boundary_extends
    (he : h (C.label 0) = h (C.label 2)) (ho : h (C.label 1) = h (C.label 3))
    (viable : Viable C h p) : Extends C p := by
  classical
  obtain ⟨spare, hSpare⟩ := viable_four_missing_color he ho viable
  let s := h (C.label 0)
  let t := h (C.label 1)
  have hst : s ≠ t := h.valid (C.edge 0)
  let f : V → Color := fun v =>
    if on : ∃ i : Fin 4, C.label i = v then p on.choose
    else if h v = s then p 0 else if h v = t then p 1 else spare
  have fCase (v : V) :
      (∃ i : Fin 4, h v = h (C.label i) ∧ f v = p i) ∨
        (h v ≠ s ∧ h v ≠ t ∧ f v = spare) := by
    unfold f
    split
    · rename_i on
      exact Or.inl ⟨on.choose, congrArg h on.choose_spec.symm, rfl⟩
    · split
      · rename_i hs
        exact Or.inl ⟨0, hs, rfl⟩
      · rename_i hs
        split
        · rename_i ht
          exact Or.inl ⟨1, ht, rfl⟩
        · rename_i ht
          exact Or.inr ⟨hs, ht, rfl⟩
  have rimSameHue {i j : Fin 4} (eq : p i = p j) :
      h (C.label i) = h (C.label j) := by
    rcases cross_or_opposite i j with e | e | e | ⟨rfl,rfl⟩ |
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · subst j
      exact (viable_adjacent_distinct viable i eq).elim
    · subst i
      exact (viable_adjacent_distinct viable j eq.symm).elim
    · rw [e]
    · exact he
    · exact he.symm
    · exact ho
    · exact ho.symm
  have valid ⦃v w : V⦄ (adj : G.Adj v w) : f v ≠ f w := by
    intro eq
    rcases fCase v with ⟨i, vi, ei⟩ | ⟨vs, vt, ev⟩ <;>
      rcases fCase w with ⟨j, wj, ej⟩ | ⟨ws, wt, ew⟩
    · exact h.valid adj (vi.trans ((rimSameHue (ei.symm.trans (eq.trans ej))).trans wj.symm))
    · exact hSpare i (ei.symm.trans (eq.trans ew))
    · exact hSpare j (ej.symm.trans (eq.symm.trans ev))
    · exact h.valid adj (third_hue_unique s t _ _ hst vs vt ws wt)
  refine ⟨SimpleGraph.Coloring.mk f (fun adj => valid adj), ?_⟩
  intro i
  change f (C.label i) = p i
  have on : ∃ j : Fin 4, C.label j = C.label i := ⟨i,rfl⟩
  have ei : on.choose = i := C.label.injective on.choose_spec
  simp only [f, dif_pos on, ei]

/-- Bounded triangles may be represented by their three vertex labels. -/
structure HueTriangle (G : SimpleGraph V) where
  label : Fin 3 → V
  adj : ∀ ⦃i j⦄, i ≠ j → G.Adj (label i) (label j)

namespace HueTriangle

def vertices (T : HueTriangle G) : Set V := Set.range T.label

def sharesEdge (A B : HueTriangle G) : Prop :=
  ∃ x y : V, x ≠ y ∧ x ∈ A.vertices ∧ y ∈ A.vertices ∧ x ∈ B.vertices ∧ y ∈ B.vertices

theorem vertices_adj (T : HueTriangle G) {x y : V}
    (hx : x ∈ T.vertices) (hy : y ∈ T.vertices) (hne : x ≠ y) : G.Adj x y := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact T.adj (fun e => hne (congrArg T.label e))

private theorem perm_of_two_hues (T : HueTriangle G) (a b : G.Coloring Hue) :
    ∃ σ : Equiv.Perm Hue, ∀ v ∈ T.vertices, a v = σ (b v) := by
  classical
  have colorBijective (c : G.Coloring Hue) : Function.Bijective (fun i => c (T.label i)) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by decide⟩
    intro i j eq
    by_contra hne
    exact c.valid (T.adj hne) eq
  let a' := Equiv.ofBijective _ (colorBijective a)
  let b' := Equiv.ofBijective _ (colorBijective b)
  refine ⟨b'.symm.trans a', ?_⟩
  rintro _ ⟨i, rfl⟩
  change a' i = a' (b'.symm (b' i))
  rw [b'.symm_apply_apply]

private theorem propagate_hue (A B : HueTriangle G) (e : A.sharesEdge B)
    (a b : G.Coloring Hue) (σ : Equiv.Perm Hue)
    (agree : ∀ v ∈ A.vertices, a v = σ (b v)) :
    ∀ v ∈ B.vertices, a v = σ (b v) := by
  obtain ⟨x, y, hne, xA, yA, xB, yB⟩ := e
  intro z zB
  by_cases ezx : z = x
  · subst z
    exact agree x xA
  by_cases ezy : z = y
  · subst z
    exact agree y yA
  have xy := B.vertices_adj xB yB hne
  have zx := B.vertices_adj zB xB ezx
  have zy := B.vertices_adj zB yB ezy
  have ax := agree x xA
  have ay := agree y yA
  exact third_hue_unique (a x) (a y) (a z) (σ (b z)) (a.valid xy)
    (a.valid zx) (a.valid zy) (ax.symm ▸ σ.injective.ne (b.valid zx))
    (ay.symm ▸ σ.injective.ne (b.valid zy))

end HueTriangle

/-- Only the connected family of triangles covering the relevant vertices
is needed for uniqueness of the hue on those vertices. -/
structure HueTriangleCover (G : SimpleGraph V) (S : Set V) where
  Face : Type*
  triangle : Face → HueTriangle G
  start : Face
  connected : ∀ f, Relation.ReflTransGen (fun a b => (triangle a).sharesEdge (triangle b)) start f
  covers : ∀ v ∈ S, ∃ f, v ∈ (triangle f).vertices

theorem HueTriangleCover.hue_permutation {S : Set V} (F : HueTriangleCover G S)
    (a b : G.Coloring Hue) : ∃ σ : Equiv.Perm Hue, ∀ v ∈ S, a v = σ (b v) := by
  obtain ⟨σ, root⟩ := HueTriangle.perm_of_two_hues (F.triangle F.start) a b
  have all (f : F.Face) : ∀ v ∈ (F.triangle f).vertices, a v = σ (b v) := by
    induction F.connected f with
    | refl => exact root
    | tail _ he ih => exact HueTriangle.propagate_hue _ _ he a b σ ih
  exact ⟨σ, fun v hv => by
    obtain ⟨f, mem⟩ := F.covers v hv
    exact all f v mem⟩

def bitHue (i : Fin 2) : Hue := show Fin 3 from i.castLE (by decide)

private theorem bitHue_inj : Function.Injective bitHue := by
  intro i j eq
  exact Fin.ext (congrArg (fun q : Fin 3 => q.val) eq)

private theorem bitHue_ne_two (i : Fin 2) : bitHue i ≠ 2 := by
  intro eq
  have hv := congrArg (fun q : Fin 3 => q.val) eq
  change i.val = 2 at hv
  have := i.isLt
  omega

/-- Combine the two bipartition hues with a third hue on an independent set. -/
noncomputable def skeletonHue (U : Set V) (indep : G.IsIndepSet U)
    (b : (G.induce Uᶜ).Coloring (Fin 2)) : G.Coloring Hue := by
  classical
  let f (v : V) := if hu : v ∈ U then (2 : Hue) else bitHue (b ⟨v, hu⟩)
  refine SimpleGraph.Coloring.mk f ?_
  intro u v adj
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
  · exact False.elim (indep hu hv (G.ne_of_adj adj) adj)
  · simpa only [f, dif_pos hu, dif_neg hv] using (bitHue_ne_two (b ⟨v, hv⟩)).symm
  · simpa only [f, dif_neg hu, dif_pos hv] using bitHue_ne_two (b ⟨u, hu⟩)
  · simpa only [f, dif_neg hu, dif_neg hv] using bitHue_inj.ne
      (b.valid (show (G.induce Uᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from adj))

@[simp] theorem skeletonHue_outside (U : Set V) (indep : G.IsIndepSet U)
    (b : (G.induce Uᶜ).Coloring (Fin 2)) {v : V} (hv : v ∉ U) :
    skeletonHue U indep b v = bitHue (b ⟨v, hv⟩) := by
  classical
  change (if hu : v ∈ U then (2 : Hue) else bitHue (b ⟨v, hu⟩)) = bitHue (b ⟨v, hv⟩)
  simp only [dif_neg hv]

private theorem two_hue_opposites :
    ∀ a b c : Fin 2, a ≠ b → b ≠ c → a = c := by
  decide

/-- Proposition 5.1 with the shared-edge connectivity of the bounded
triangles expressed as a triangle cover. The viable hue can be arbitrary. -/
theorem four_boundary_extends_of_bipartite_skeleton (U : Set V)
    (rimOutside : ∀ i, C.label i ∉ U) (indep : G.IsIndepSet U)
    (bipartite : (G.induce Uᶜ).Colorable 2)
    (faces : HueTriangleCover G (Set.range C.label))
    (viable : Viable C h p) : Extends C p := by
  obtain ⟨b⟩ := bipartite
  let k := skeletonHue U indep b
  let t (i : Fin 4) : ↥(Uᶜ : Set V) := ⟨C.label i, rimOutside i⟩
  have edge (i : Fin 4) : b (t i) ≠ b (t (next i)) := b.valid (C.edge i)
  have eqEven : b (t 0) = b (t 2) := two_hue_opposites _ _ _ (edge 0) (edge 1)
  have eqOdd : b (t 1) = b (t 3) := two_hue_opposites _ _ _ (edge 1) (edge 2)
  obtain ⟨σ, aligns⟩ := faces.hue_permutation h k
  have rimAlign (i : Fin 4) : h (C.label i) = σ (bitHue (b (t i))) := by
    rw [aligns _ (Set.mem_range_self i)]
    exact congrArg σ (skeletonHue_outside U indep b (rimOutside i))
  apply four_boundary_extends _ _ viable
  · rw [rimAlign, rimAlign, eqEven]
  · rw [rimAlign, rimAlign, eqOdd]

end NearEuler

