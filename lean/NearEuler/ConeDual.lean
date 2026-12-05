import NearEuler.FaceCone
import NearEuler.InflationGeometry

namespace NearEuler

namespace SphericalPolygonMap

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F] {G : SimpleGraph V}

theorem follow_sides (M : SphericalPolygonMap G E F) {D : SimpleGraph F} {e : E} {f g : F}
    (cross : D.Reachable (M.firstFace e) (M.secondFace e))
    (hf : M.faceEdge f e) (hg : M.faceEdge g e) : D.Reachable f g := by
  rcases hf with rfl|rfl <;> rcases hg with rfl|rfl
  · exact SimpleGraph.Reachable.rfl
  · exact cross
  · exact cross.symm
  · exact SimpleGraph.Reachable.rfl

end SphericalPolygonMap

namespace FaceCone

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F] {G : SimpleGraph V}
variable (M : SphericalPolygonMap G E F) (p : F)

/-- Relations that can move between the two sectors at every rim vertex
can move between any two sectors of the cone. -/
theorem sector_transitive {R : RimEdge M p → RimEdge M p → Prop}
    (refl : Reflexive R) (trans : Transitive R)
    (adjacent : ∀ v, R (first M p v) (second M p v) ∧ R (second M p v) (first M p v))
    (a b : RimEdge M p) : R a b := by
  have across {u : V} {e f : RimEdge M p} (atU : At M e.val u) (also : At M f.val u) : R e f := by
    have on : M.onFace p u := M.edge_onFace p e.val u atU e.property
    let v : RimVertex M p := ⟨u,on⟩
    rcases ((two M p v).2 e).mp atU with rfl|rfl <;>
      rcases ((two M p v).2 f).mp also with rfl|rfl
    · exact refl _
    · exact (adjacent v).1
    · exact (adjacent v).2
    · exact refl _
  have along {u v : V} (w : (M.polygon p).Walk u v) :
      ∀ {e f : RimEdge M p}, At M e.val u → At M f.val v → R e f := by
    induction w with
    | nil => intro e f h j; exact across h j
    | cons arc tail ih =>
      obtain ⟨m,_,atStart,atNext,on⟩ := arc
      exact fun h j => trans (across (f := ⟨m,on⟩) h atStart) (ih (e := ⟨m,on⟩) atNext j)
  have path := M.polygon_reachable
    (M.edge_onFace p a.val _ (Or.inl rfl) a.property)
    (M.edge_onFace p b.val _ (Or.inl rfl) b.property)
  obtain ⟨w⟩ := path
  exact along w (e := a) (f := b) (Or.inl rfl) (Or.inl rfl)

end FaceCone

/-- A short list cannot contain both families of edges when they are
injectively labelled and disjoint and their combined size exceeds its length. -/
theorem omitted_disjoint_edges {V : Type} {n m : ℕ} (blocked : List (Sym2 V))
    (a : Fin n → Sym2 V) (b : Fin m → Sym2 V)
    (ia : Function.Injective a) (ib : Function.Injective b)
    (cross : ∀ i j, a i ≠ b j) (allA : ∀ i, a i ∈ blocked)
    (short : blocked.length < n + m) : ∃ j, b j ∉ blocked := by
  classical
  by_contra! allB
  let A := Finset.univ.image a
  let B := Finset.univ.image b
  have disj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hy
    exact cross i j eq.symm
  have covered : A ∪ B ⊆ blocked.toFinset := by
    intro x hx
    rcases Finset.mem_union.mp hx with ha|hb
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact List.mem_toFinset.mpr (allA i)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
      exact List.mem_toFinset.mpr (allB i)
  have ca : A.card = n := by simp [A,Finset.card_image_of_injective _ ia]
  have cb : B.card = m := by simp [B,Finset.card_image_of_injective _ ib]
  have bound := Finset.card_le_card covered
  rw [Finset.card_union_of_disjoint disj,ca,cb] at bound
  have total := List.toFinset_card_le blocked
  omega

end NearEuler

#print axioms NearEuler.FaceCone.sector_transitive
#print axioms NearEuler.omitted_disjoint_edges
