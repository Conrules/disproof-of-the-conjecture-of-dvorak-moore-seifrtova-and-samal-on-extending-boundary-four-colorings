import NearEuler.FanGridLift

namespace NearEuler.Grid

def forwardSteps : List Point := [(1,0),(0,1),(-1,-1)]

theorem forward_of_hue :
    ∀ p ∈ gridSteps, gridHue p = 1 → p ∈ forwardSteps := by
  decide +kernel

theorem forward_rigidity :
    ∀ x ∈ forwardSteps, ∀ y ∈ forwardSteps, ∀ z ∈ forwardSteps,
      x-y+z = d → x = (1,0) ∧ y = (0,1) ∧ z = (1,0) := by
  decide +kernel

theorem hue_of_mark {p q : Point} (hp : gridHue p = 0) (hq : gridHue q = 1)
    (adj : GridAdjacent p q) : q-p ∈ forwardSteps := by
  apply forward_of_hue (q-p) (show q-p ∈ gridSteps from adj)
  have hue := congrArg Prod.fst (mark_sub q p)
  change gridHue (q-p) = gridHue q - gridHue p at hue
  simpa [hp,hq] using hue

theorem first_colors_exhaust (x : Color) :
    x = gridColor a ∨ x = gridColor b ∨ x = gridColor c ∨ x = gridColor d := by
  have finite : ∀ y : Color, y = gridColor a ∨ y = gridColor b ∨ y = gridColor c ∨
      y = gridColor d := by decide +kernel
  exact finite x

theorem rigid_three {u v : Point}
    (hU : gridHue u = 1) (hV : gridHue v = 0)
    (e₁ : GridAdjacent a u) (e₂ : GridAdjacent v u) (e₃ : GridAdjacent v d) :
    u = b ∧ v = c := by
  have fromA := hue_of_mark (show gridHue a = 0 by decide) hU e₁
  have middle := hue_of_mark hV hU e₂
  have toD := hue_of_mark hV (show gridHue d = 1 by decide) e₃
  have totals : (u-a)-(u-v)+(d-v) = d := by
    rw [show a = 0 by rfl]
    abel
  obtain ⟨first,second,_⟩ := forward_rigidity _ fromA _ middle _ toD totals
  have uEq : u = b := by
    have ha : a = 0 := rfl
    simpa [ha,b] using first
  refine ⟨uEq,?_⟩
  have vEq : v = u - (0,1) := by
    apply eq_sub_of_add_eq
    rw [add_comm]
    exact (sub_eq_iff_eq_add.mp second).symm
  rw [vEq,uEq]
  rfl

variable {W : Type} {G : SimpleGraph W}

/-- The fixed boundary path and another length-three alternating path
have the same grid image. A vertex adjacent to the four vertices of
the latter path then has no available fourth color. -/
theorem no_coloring_of_paired_paths {h : G.Coloring Hue} {c₄ : G.Coloring Color}
    {s r₁ r₂ t p₁ p₂ x : W} {f : W → Point}
    (lift : Lift G h c₄ s a f)
    (rEdges : G.Adj s r₁ ∧ G.Adj r₁ r₂ ∧ G.Adj r₂ t)
    (rMarks : (h r₁,c₄ r₁) = mark b ∧ (h r₂,c₄ r₂) = mark c ∧ (h t,c₄ t) = mark d)
    (pEdges : G.Adj s p₁ ∧ G.Adj p₁ p₂ ∧ G.Adj p₂ t)
    (pHues : h p₁ = 1 ∧ h p₂ = 0)
    (spokes : G.Adj x s ∧ G.Adj x p₁ ∧ G.Adj x p₂ ∧ G.Adj x t) : False := by
  obtain ⟨start,adj,marks⟩ := lift
  have force {v w : W} {y z : Point} (edge : G.Adj v w) (vAt : f v = y)
      (candidate : GridAdjacent y z) (wanted : (h w,c₄ w) = mark z) : f w = z := by
    have actual := adj edge
    rw [vAt] at actual
    have sameMark : mark (f w-y) = mark (z-y) := by
      rw [mark_sub,mark_sub,marks w,wanted]
    have equal := step_injective_on_grid (f w-y) actual (z-y) candidate sameMark
    simpa using congrArg (fun p : Point => p+y) equal
  have first := force rEdges.1 start (show GridAdjacent a b by decide) rMarks.1
  have second := force rEdges.2.1 first (show GridAdjacent b c by decide) rMarks.2.1
  have third := force rEdges.2.2 second (show GridAdjacent c d by decide) rMarks.2.2
  have h₁ : gridHue (f p₁) = 1 := (congrArg Prod.fst (marks p₁)).trans pHues.1
  have h₂ : gridHue (f p₂) = 0 := (congrArg Prod.fst (marks p₂)).trans pHues.2
  have p₁step := adj pEdges.1
  have p₃step := adj pEdges.2.2
  rw [start] at p₁step
  rw [third] at p₃step
  obtain ⟨p₁At,p₂At⟩ := rigid_three h₁ h₂ p₁step (adj pEdges.2.1.symm) p₃step
  have atColor {w : W} {p : Point} (wp : f w = p) : c₄ w = gridColor p :=
    (congrArg Prod.snd (marks w)).symm.trans (congrArg gridColor wp)
  rcases first_colors_exhaust (c₄ x) with col|col|col|col
  · exact c₄.valid spokes.1 (col.trans (atColor start).symm)
  · exact c₄.valid spokes.2.1 (col.trans (atColor p₁At).symm)
  · exact c₄.valid spokes.2.2.1 (col.trans (atColor p₂At).symm)
  · exact c₄.valid spokes.2.2.2 (col.trans (atColor third).symm)

end NearEuler.Grid

namespace NearEuler.PlaneFan

variable {V W E F K : Type} [Fintype V] [Fintype E] [Fintype F]
  {H : SimpleGraph V} {S : SphericalPolygonMap H E F} {G : SimpleGraph W}
  {n : ℕ} {C : Boundary G n}

/-- The coloring part of the strengthened counterexample. The geometry
supplies the interior path and the central face incident with it. -/
theorem paired_path_obstruction (D : PlaneFan (K := K) S G C) (h : G.Coloring Hue)
    (size : 6 ≤ n) (even : n % 2 = 0)
    (align : ∀ i : Fin n, h (C.label i) = alternatingHue i.val)
    (p₁ p₂ : W) (center : K)
    (path : G.Adj (C.label ⟨0,by omega⟩) p₁ ∧ G.Adj p₁ p₂ ∧ G.Adj p₂ (C.label ⟨3,by omega⟩))
    (hues : h p₁ = 1 ∧ h p₂ = 0)
    (incidence : ∀ w ∈ ({C.label ⟨0,by omega⟩,p₁,p₂,C.label ⟨3,by omega⟩} : Set W),
      G.Adj (D.labels (.inr center)) w) :
    Viable C h (Grid.chosenColors n) ∧ ¬ Extends C (Grid.chosenColors n) := by
  refine ⟨Grid.chosen_viable C h size even align,?_⟩
  rintro ⟨c,agrees⟩
  let v (i : Fin 4) : W := C.label (i.castLE (by omega : 4 ≤ n))
  have fromLift (i : Fin 4) : (h (v i),c (v i)) = Grid.mark (Grid.firstPath i) := by
    let j : Fin n := i.castLE (by omega : 4 ≤ n)
    change (h (C.label j),c (C.label j)) = _
    rw [align j,agrees j]
    unfold Grid.chosenColors
    have first := Grid.lift_first size i
    have hue := Grid.lift_hue even j.val
    change Grid.lift n j.val = Grid.firstPath i at first
    change _ = (gridHue (Grid.firstPath i),gridColor (Grid.firstPath i))
    rw [← first,hue]
  obtain ⟨f,model,_⟩ := D.grid_lift_existsUnique h c (v 0) Grid.a (fromLift 0).symm
  have boundaryPath : G.Adj (v 0) (v 1) ∧ G.Adj (v 1) (v 2) ∧ G.Adj (v 2) (v 3) := by
    constructor
    · have eq : next (⟨0,by omega⟩ : Fin n) = ⟨1,by omega⟩ :=
        Fin.ext (show 1 % n = 1 from Nat.mod_eq_of_lt (by omega))
      rw [← show C.label (⟨0,by omega⟩ : Fin n) = v 0 from rfl,
        ← show C.label (⟨1,by omega⟩ : Fin n) = v 1 from rfl, ← eq]
      exact C.edge _
    constructor
    · have eq : next (⟨1,by omega⟩ : Fin n) = ⟨2,by omega⟩ :=
        Fin.ext (show 2 % n = 2 from Nat.mod_eq_of_lt (by omega))
      rw [← show C.label (⟨1,by omega⟩ : Fin n) = v 1 from rfl,
        ← show C.label (⟨2,by omega⟩ : Fin n) = v 2 from rfl, ← eq]
      exact C.edge _
    · have eq : next (⟨2,by omega⟩ : Fin n) = ⟨3,by omega⟩ :=
        Fin.ext (show 3 % n = 3 from Nat.mod_eq_of_lt (by omega))
      rw [← show C.label (⟨2,by omega⟩ : Fin n) = v 2 from rfl,
        ← show C.label (⟨3,by omega⟩ : Fin n) = v 3 from rfl, ← eq]
      exact C.edge _
  exact Grid.no_coloring_of_paired_paths model boundaryPath
    ⟨fromLift 1,fromLift 2,fromLift 3⟩ path hues
    ⟨incidence (C.label ⟨0,by omega⟩) (by simp),
      incidence _ (by simp),incidence _ (by simp),incidence (C.label ⟨3,by omega⟩) (by simp)⟩

end NearEuler.PlaneFan
