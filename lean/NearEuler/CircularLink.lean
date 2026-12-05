import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace NearEuler

variable {X : Type*} {A : SimpleGraph X}

/-- Every nonisolated vertex of a circular link has exactly two neighbors. -/
def LinkDegreeTwo (A : SimpleGraph X) : Prop :=
  ∀ u : X, u ∈ A.support → ∃ a b : X, a ≠ b ∧ A.neighborSet u = {a, b}

private theorem mem_support_of_adj {x y : X} (h : A.Adj x y) : x ∈ A.support := ⟨y, h⟩

private theorem exactly_two_at (reg : LinkDegreeTwo A) {c a b : X}
    (ha : A.Adj c a) (hb : A.Adj c b) (hab : a ≠ b) :
    A.neighborSet c = {a, b} := by
  obtain ⟨x, y, hxy, eq⟩ := reg c (mem_support_of_adj ha)
  have aIn : a ∈ ({x, y} : Set X) := eq ▸ (show a ∈ A.neighborSet c from ha)
  have bIn : b ∈ ({x, y} : Set X) := eq ▸ (show b ∈ A.neighborSet c from hb)
  rw [eq]
  rcases Set.mem_insert_iff.mp aIn with ax | ay <;>
    rcases Set.mem_insert_iff.mp bIn with bx | by'
  · exact (hab (ax.trans bx.symm)).elim
  · rw [ax, Set.mem_singleton_iff.mp by']
  · rw [Set.mem_singleton_iff.mp ay, bx, Set.pair_comm]
  · exact (hab ((Set.mem_singleton_iff.mp ay).trans (Set.mem_singleton_iff.mp by').symm)).elim

/-- The two neighbors of a vertex in a finite circular link still reach
each other after deletion of that vertex, by parity of the sum of degrees
in the remaining component. -/
private theorem link_neighbors_reach [Fintype X] (reg : LinkDegreeTwo A)
    {c a b : X} (ha : A.Adj c a) (hb : A.Adj c b) (hab : a ≠ b) :
    (A.induce {c}ᶜ).Reachable ⟨a,A.ne_of_adj ha |>.symm⟩ ⟨b,A.ne_of_adj hb |>.symm⟩ := by
  classical
  by_contra notReach
  -- The remaining component of a would contain exactly one odd-degree vertex.
  let U : Set X := {c}ᶜ
  let H := A.induce U
  let aU : U := ⟨a,(A.ne_of_adj ha).symm⟩
  let bU : U := ⟨b,(A.ne_of_adj hb).symm⟩
  let R : Set U := {x | H.Reachable aU x}
  let K := H.induce R
  let root : R := ⟨aU, SimpleGraph.Reachable.refl aU⟩
  let _ : DecidableRel K.Adj := Classical.decRel _
  let _ : Fintype R := Fintype.ofFinite R
  have degree (x : R) :
      K.degree x = (A.neighborSet x.val.val ∩ U).ncard := by
    let e : ↥(K.neighborSet x) ≃ ↥(A.neighborSet x.val.val ∩ U) :=
      { toFun := fun z => ⟨z.val.val.val, z.property, z.val.val.property⟩
        invFun := fun z =>
          let y : U := ⟨z.val,z.property.2⟩
          let adj : H.Adj x.val y := z.property.1
          ⟨⟨y, x.property.trans adj.reachable⟩, z.property.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← K.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
    simpa only [Nat.card_coe_set_eq] using Nat.card_congr e
  have rootDegree : K.degree root = 1 := by
    have cMem : c ∈ A.neighborSet a := A.adj_symm ha
    obtain ⟨x,y,hxy,eq⟩ := reg a (mem_support_of_adj (A.adj_symm ha))
    have cin : c ∈ ({x,y} : Set X) := eq ▸ cMem
    have inter_card (v : X) (hv : v ≠ c) : (({c,v} : Set X) ∩ U).ncard = 1 := by
      have he : (({c,v} : Set X) ∩ U) = {v} := by
        ext z
        simp only [U, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_compl_iff]
        constructor
        · rintro ⟨h | h, hn⟩
          · exact (hn h).elim
          · exact h
        · rintro rfl
          exact ⟨Or.inr rfl, hv⟩
      rw [he, Set.ncard_singleton]
    have value := degree root
    change K.degree root = (A.neighborSet a ∩ U).ncard at value
    rw [value, eq]
    rcases Set.mem_insert_iff.mp cin with he | he
    · subst x
      exact inter_card y hxy.symm
    · have eq' := Set.mem_singleton_iff.mp he
      subst y
      rw [Set.pair_comm x c]
      exact inter_card x hxy
  obtain ⟨x, xne, xodd⟩ :=
    K.exists_ne_odd_degree_of_exists_odd_degree root (rootDegree.symm ▸ (by decide : Odd (1 : Nat)))
  have xNotA : x.val.val ≠ a := fun e => xne (Subtype.ext (Subtype.ext e))
  have xNotB : x.val.val ≠ b := by
    intro e
    have he : x.val = bU := Subtype.ext e
    apply notReach
    change H.Reachable aU bU
    rw [← he]
    exact x.property
  have notC : ¬ A.Adj x.val.val c := by
    intro e
    have hm : x.val.val ∈ A.neighborSet c := A.adj_symm e
    rw [exactly_two_at reg ha hb hab] at hm
    exact (Set.mem_insert_iff.mp hm).elim xNotA (fun h => xNotB (Set.mem_singleton_iff.mp h))
  have allOutside : A.neighborSet x.val.val ∩ U = A.neighborSet x.val.val := by
    apply Set.inter_eq_left.mpr
    intro y hy
    change y ≠ c
    exact fun he => notC (he ▸ hy)
  by_cases supported : x.val.val ∈ A.support
  · obtain ⟨u,v,uv,eq⟩ := reg x.val.val supported
    have two : K.degree x = 2 := by
      rw [degree x, allOutside, eq, Set.ncard_pair uv]
    rw [two] at xodd
    exact (by decide : ¬ Odd (2 : Nat)) xodd
  · have empty : A.neighborSet x.val.val = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun y hy => supported ⟨y,hy⟩)
    have zero : K.degree x = 0 := by rw [degree x, allOutside, empty, Set.ncard_empty]
    rw [zero] at xodd
    exact (by decide : ¬ Odd (0 : Nat)) xodd

/-- Removing one vertex from a circular link does not disconnect any of
the other vertices that could originally reach one another. -/
theorem circular_link_reachable_delete [Fintype X] (reg : LinkDegreeTwo A)
    {c x y : X} (hx : x ≠ c) (hy : y ≠ c) (reach : A.Reachable x y) :
    (A.induce {c}ᶜ).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  let U : Set X := {c}ᶜ
  let H := A.induce U
  let xU : U := ⟨x,hx⟩
  let R : Set X := {v | ∃ hv : v ≠ c, H.Reachable xU ⟨v,hv⟩}
  let W : Set X := {v | v ∈ R ∨ v = c ∧ ∃ u ∈ R, A.Adj c u}
  have rstep {u v : X} (hu : u ∈ R) (hv : v ≠ c) (e : A.Adj u v) : v ∈ R := by
    obtain ⟨hu,hr⟩ := hu
    have step : H.Adj ⟨u,hu⟩ ⟨v,hv⟩ := e
    exact ⟨hv, hr.trans step.reachable⟩
  have closed {u v : X} (hu : u ∈ W) (e : A.Adj u v) : v ∈ W := by
    rcases hu with hu | ⟨rfl, a, ha, edge⟩
    · by_cases eq : v = c
      · subst v
        exact Or.inr ⟨rfl,u,hu,A.adj_symm e⟩
      · exact Or.inl (rstep hu eq e)
    · by_cases eq : a = v
      · subst v
        exact Or.inl ha
      · obtain ⟨_,ra⟩ := ha
        exact Or.inl ⟨(A.ne_of_adj e).symm,ra.trans (link_neighbors_reach reg edge e eq)⟩
  have walk_closed {u v : X} (p : A.Walk u v) (hu : u ∈ W) : v ∈ W := by
    induction p with
    | nil => exact hu
    | cons e _ ih => exact ih (closed hu e)
  obtain ⟨p⟩ := reach
  have wY := walk_closed p (Or.inl ⟨hx, SimpleGraph.Reachable.refl xU⟩)
  rcases wY with ⟨_, hY⟩ | ⟨eq,_⟩
  · exact hY
  · exact (hy eq).elim

end NearEuler

