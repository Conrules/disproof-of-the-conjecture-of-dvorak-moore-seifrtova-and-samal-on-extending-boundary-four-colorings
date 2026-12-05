import NearEuler.DiskPotential
import NearEuler.Grid
import Mathlib.Tactic.Abel

namespace NearEuler.Grid

abbrev Mark := Hue × Color

def mark (p : Point) : Mark := (gridHue p,gridColor p)

def positiveStep (c : Color) : Point :=
  if c = (1,0) then (1,0) else if c = (0,1) then (0,1) else (-1,-1)

/-- The directed edge step with the prescribed hue and parity differences. -/
def step (a b : Mark) : Point :=
  if b.1-a.1 = 1 then positiveStep (b.2-a.2) else -positiveStep (b.2-a.2)

theorem marked_step :
    ∀ a b : Mark, a.1 ≠ b.1 → a.2 ≠ b.2 →
      step a b ∈ gridSteps ∧ mark (step a b) = b-a ∧ step b a = -step a b := by
  decide +kernel

set_option maxSynthPendingDepth 100 in
set_option synthInstance.maxHeartbeats 40000 in
private theorem triangle_step_check :
    ∀ a b c : Mark, (a.1 ≠ b.1 ∧ b.1 ≠ c.1 ∧ c.1 ≠ a.1 ∧
      a.2 ≠ b.2 ∧ b.2 ≠ c.2 ∧ c.2 ≠ a.2) →
      step a b + step b c + step c a = 0 := by
  decide +kernel

theorem triangle_steps (a b c : Mark) (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hca : c.1 ≠ a.1)
    (cab : a.2 ≠ b.2) (cbc : b.2 ≠ c.2) (cca : c.2 ≠ a.2) :
    step a b + step b c + step c a = 0 :=
  triangle_step_check a b c ⟨hab,hbc,hca,cab,cbc,cca⟩

theorem step_injective_on_grid :
    ∀ a ∈ gridSteps, ∀ b ∈ gridSteps, mark a = mark b → a = b := by
  decide +kernel

theorem mark_add (a b : Point) : mark (a+b) = mark a + mark b := by
  change ((↑(a.1 + b.1 + (a.2 + b.2)) : Hue),
    ((↑(a.1+b.1) : ZMod 2),(↑(a.2+b.2) : ZMod 2))) =
    (((↑(a.1+a.2) : Hue) + ↑(b.1+b.2)),
      (((↑a.1 : ZMod 2) + ↑b.1),((↑a.2 : ZMod 2) + ↑b.2)))
  simp only [Int.cast_add]
  congr 1
  abel

theorem mark_sub (a b : Point) : mark (a-b) = mark a - mark b := by
  have h := mark_add (a-b) b
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem adjacent_for_step {p q : Point} (h : q-p ∈ gridSteps) : GridAdjacent p q := h

theorem lifted_step {p q : Point} (adj : GridAdjacent p q)
    (hue : (mark p).1 ≠ (mark q).1) (color : (mark p).2 ≠ (mark q).2) :
    q = p + step (mark p) (mark q) := by
  have eq : q-p = step (mark p) (mark q) :=
    step_injective_on_grid _ adj _ (marked_step _ _ hue color).1
      ((mark_sub q p).trans (marked_step _ _ hue color).2.1.symm)
  rw [← eq,add_sub_cancel]

variable {V : Type} {G : SimpleGraph V}

def Lift (G : SimpleGraph V) (h : G.Coloring Hue) (c : G.Coloring Color)
    (root : V) (initial : Point) (f : V → Point) : Prop :=
  f root = initial ∧ (∀ ⦃u v⦄, G.Adj u v → GridAdjacent (f u) (f v)) ∧
    ∀ v, mark (f v) = (h v,c v)

theorem lift_of_potential (connected : G.Connected)
    (h : G.Coloring Hue) (c : G.Coloring Color) (root : V) (initial : Point)
    (atRoot : mark initial = (h root,c root))
    (potential : ∃ f : V → Point, f root = initial ∧
      Integrates G (fun u v => step (h u,c u) (h v,c v)) f) :
    ∃! f : V → Point, Lift G h c root initial f := by
  let labels (v : V) : Mark := (h v,c v)
  let steps (u v : V) := step (labels u) (labels v)
  have directed {u v : V} (e : G.Adj u v) :=
    marked_step (labels u) (labels v) (h.valid e) (c.valid e)
  obtain ⟨f,rootValue,integrates⟩ := potential
  have byEdge {u v : V} (e : G.Adj u v) (up : mark (f u) = labels u) :
      mark (f v) = labels v := by
    rw [integrates e,mark_add,up,(directed e).2.1,add_sub_cancel]
  have byWalk {u v : V} (p : G.Walk u v) : mark (f u) = labels u → mark (f v) = labels v := by
    induction p with
    | nil => exact id
    | cons e p ih => exact fun fromStart => ih (byEdge e fromStart)
  have agrees (v : V) : mark (f v) = labels v := by
    obtain ⟨w⟩ := connected root v
    exact byWalk w (rootValue.symm ▸ atRoot)
  have adj {u v : V} (e : G.Adj u v) : GridAdjacent (f u) (f v) := by
    apply adjacent_for_step
    rw [integrates e,add_sub_cancel_left]
    exact (directed e).1
  refine ⟨f,⟨rootValue,fun {_ _} e => adj e,agrees⟩,?_⟩
  intro g hex
  have integrated : Integrates G steps g := by
    intro u v e
    have hu := hex.2.2 u
    have hv := hex.2.2 v
    have hue : (mark (g u)).1 ≠ (mark (g v)).1 := by rw [hu,hv]; exact h.valid e
    have color : (mark (g u)).2 ≠ (mark (g v)).2 := by rw [hu,hv]; exact c.valid e
    simpa only [hu,hv] using lifted_step (hex.2.1 e) hue color
  exact potential_unique connected integrated integrates (hex.1.trans rootValue.symm)

theorem lift_existsUnique {E F : Type} [Fintype V] [Fintype E] [Fintype F]
    (M : SphericalPolygonMap G E F)
    (triangles : ∀ f ≠ M.exterior, ({v | M.onFace f v} : Set V).ncard = 3)
    (h : G.Coloring Hue) (c : G.Coloring Color) (root : V) (initial : Point)
    (atRoot : mark initial = (h root,c root)) :
    ∃! f : V → Point, Lift G h c root initial f := by
  apply lift_of_potential M.graph_connected h c root initial atRoot
  exact M.disk_potential triangles (fun u v => step (h u,c u) (h v,c v))
    (fun {_ _} e => (marked_step _ _ (h.valid e) (c.valid e)).2.2)
    (fun {_ _ _} e d z => triangle_steps _ _ _ (h.valid e) (h.valid d) (h.valid z)
      (c.valid e) (c.valid d) (c.valid z)) root initial

end NearEuler.Grid
