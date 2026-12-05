import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace NearEuler

open SimpleGraph

variable {V A : Type*} [AddCommGroup A] {G : SimpleGraph V}

/-- The sum of directed edge weights along a graph walk. -/
def walkWeight (weight : V → V → A) : {u v : V} → G.Walk u v → A
  | _,_,.nil => 0
  | _,_,@Walk.cons _ _ u v _ _ tail => weight u v + walkWeight weight tail

@[simp] theorem weight_append (weight : V → V → A) {u v z : V}
    (p : G.Walk u v) (q : G.Walk v z) :
    walkWeight weight (p.append q) = walkWeight weight p + walkWeight weight q := by
  induction p with
  | nil => simp [walkWeight]
  | cons _ p ih => simp [walkWeight,ih,add_assoc]

/-- A normalized potential on the vertices, integrating the weights on
each oriented edge. -/
def Integrates (G : SimpleGraph V) (weight : V → V → A) (f : V → A) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → f v = f u + weight u v

theorem Integrates.along_walk {weight : V → V → A} {f : V → A}
    (valid : Integrates G weight f) {u v} (p : G.Walk u v) :
    f v = f u + walkWeight weight p := by
  induction p with
  | nil => simp [walkWeight]
  | cons e tail ih => rw [ih,valid e]; simp [walkWeight,add_assoc]

theorem potential_unique {weight : V → V → A} {f g : V → A}
    (conn : G.Connected) (hf : Integrates G weight f) (hg : Integrates G weight g)
    {root : V} (agree : f root = g root) : f = g := by
  funext v
  obtain ⟨walk⟩ := conn root v
  rw [hf.along_walk walk,hg.along_walk walk,agree]

theorem tree_potential (tree : G.IsTree) (weight : V → V → A)
    (antisymmetric : ∀ ⦃u v⦄, G.Adj u v → weight v u = -weight u v)
    (root : V) (initial : A) :
    ∃ f : V → A, f root = initial ∧ Integrates G weight f := by
  classical
  choose path isPath unique using tree.existsUnique_path root
  have shortest (v : V) : (path v).length = G.dist root v := by
    obtain ⟨p,hp,dist⟩ := tree.connected.exists_path_of_dist root v
    rw [← unique v p hp]
    exact dist
  have along {u v : V} (adj : G.Adj u v) (distance : G.dist root v = G.dist root u + 1) :
      path v = (path u).concat adj := by
    symm
    apply unique
    apply Walk.isPath_of_length_eq_dist
    simp [shortest,distance]
  let f (x : V) := initial + walkWeight weight (path x)
  refine ⟨f,?_,?_⟩
  · have empty := unique root (.nil : G.Walk root root) Walk.IsPath.nil
    simp [f,← empty,walkWeight]
  · intro u v e
    rcases tree.dist_eq_dist_add_one_of_adj root e with up|down
    · have h : f u = f v + weight v u := by
        change initial + walkWeight weight (path u) =
          initial + walkWeight weight (path v) + weight v u
        rw [along e.symm up]
        simp [Walk.concat,walkWeight,add_assoc]
      rw [h,antisymmetric e]
      simp [add_assoc]
    · change initial + walkWeight weight (path v) =
          initial + walkWeight weight (path u) + weight u v
      rw [along e down]
      simp [Walk.concat,walkWeight,add_assoc]

end NearEuler
