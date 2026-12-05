import NearEuler.FanPotential
import NearEuler.GridLift

namespace NearEuler.PlaneFan

variable {V W E F K : Type} [Fintype V] [Fintype E] [Fintype F]
  {H : SimpleGraph V} {S : SphericalPolygonMap H E F} {G : SimpleGraph W}
  {n : ℕ} {C : Boundary G n}

theorem grid_lift_existsUnique (D : PlaneFan (K := K) S G C)
    (h : G.Coloring Hue) (c : G.Coloring Color) (root : W) (initial : Point)
    (atRoot : Grid.mark initial = (h root,c root)) :
    ∃! f : W → Point, Grid.Lift G h c root initial f := by
  apply Grid.lift_of_potential D.connected h c root initial atRoot
  exact D.integrates_of_triangles (fun u v => Grid.step (h u,c u) (h v,c v))
    (fun {_ _} e => (Grid.marked_step _ _ (h.valid e) (c.valid e)).2.2)
    (fun {_ _ _} e d z => Grid.triangle_steps _ _ _ (h.valid e) (h.valid d) (h.valid z)
      (c.valid e) (c.valid d) (c.valid z)) root initial

end NearEuler.PlaneFan
