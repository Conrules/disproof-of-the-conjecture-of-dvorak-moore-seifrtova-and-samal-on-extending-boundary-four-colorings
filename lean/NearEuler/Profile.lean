import NearEuler.EarStripFacts
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop

namespace NearEuler.EarStrip.Parameters

variable (P : Parameters)

theorem attach_spacing {j k : Fin P.faces} (h : j < k) :
    P.attach j + (P.faces + 2) ≤ P.attach k := by
  have e : j.val < k.val := h
  unfold attach
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)

def height : P.Vertex → Nat
  | .inl _ => 0
  | .inr (.inl i) => min (i.val+1) (P.spineLength-(i.val+1))
  | .inr (.inr (j,_)) => P.attach j

theorem height_spine (i : Fin (P.spineLength+1)) :
    P.height (P.spineAt i) = min i.val (P.spineLength-i.val) := by
  by_cases h0 : i.val=0
  · simp [spineAt, h0, height, start, rim]
  · by_cases hn : i.val=P.spineLength
    · have pos : P.spineLength ≠ 0 := fun hz => h0 (hn.trans hz)
      simp [spineAt, hn, pos, height, finish, rim]
    · have hi := i.isLt
      have same : i.val - 1 + 1 = i.val := by omega
      simp [spineAt, h0, hn, height, onSpine, same]

theorem height_attach (j : Fin P.faces) :
    P.height (P.attachVertex j) = P.attach j := by
  have bound := P.attach_bound j
  rw [attachVertex, P.height_spine, min_eq_left]
  change P.attach j ≤ 2 * P.span + 1 - P.attach j
  omega

theorem height_depart (j : Fin P.faces) :
    P.height (P.departVertex j) = P.attach j + 1 := by
  have bound := P.attach_bound j
  rw [departVertex, P.height_spine, min_eq_left]
  change P.attach j + 1 ≤ 2 * P.span + 1 - (P.attach j + 1)
  omega

theorem height_ear (j : Fin P.faces) (i : Fin (P.earLength+1)) :
    P.attach j ≤ P.height (P.earAt j i) ∧
      P.height (P.earAt j i) ≤ P.attach j + 1 := by
  unfold earAt
  split
  · rw [P.height_attach]
    omega
  · split
    · rw [P.height_depart]
      omega
    · change P.attach j ≤ P.attach j ∧ P.attach j ≤ P.attach j + 1
      omega

theorem height_adj {u v : P.Vertex} (h : P.graph.Adj u v) :
    P.height v ≤ P.height u + 1 := by
  rcases h with ⟨i,h | h⟩ | ⟨a,b,steps,rfl,rfl⟩ | ⟨j,a,b,steps,rfl,rfl⟩
  · rw [h.1,h.2]; simp [height, rim]
  · rw [h.2,h.1]; simp [height, rim]
  · rw [P.height_spine, P.height_spine]
    rcases steps with step | step <;> omega
  · have low := (P.height_ear j a).1
    have high := (P.height_ear j b).2
    omega

theorem height_walk {u v : P.Vertex} (w : P.graph.Walk u v) :
    P.height v ≤ P.height u + w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have e := P.height_adj a
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem ear_separation_ordered {j k : Fin P.faces} (order : j < k)
    (a b : Fin (P.earLength+1)) :
    (P.faces : ENat) ≤ P.graph.edist (P.earAt j a) (P.earAt k b) := by
  by_cases reach : P.graph.Reachable (P.earAt j a) (P.earAt k b)
  · obtain ⟨w, hw⟩ := reach.exists_walk_length_eq_edist
    rw [← hw]
    apply ENat.natCast_le_natCast.mpr
    have au := (P.height_ear j a).2
    have bv := (P.height_ear k b).1
    have delta := P.attach_spacing order
    have walk := P.height_walk w
    omega
  · rw [SimpleGraph.edist_eq_top_of_not_reachable reach]
    exact le_top

theorem ear_separation {j k : Fin P.faces} (distinct : j ≠ k)
    (a b : Fin (P.earLength+1)) :
    (P.faces : ENat) ≤ P.graph.edist (P.earAt j a) (P.earAt k b) := by
  rcases lt_or_gt_of_ne distinct with order | order
  · exact P.ear_separation_ordered order a b
  · rw [SimpleGraph.edist_comm]
    exact P.ear_separation_ordered order b a

theorem spine_step (i : Fin P.spineLength) :
    P.graph.Adj (P.spineAt ⟨i.val,by have := i.isLt; omega⟩)
      (P.spineAt ⟨i.val+1,by have := i.isLt; omega⟩) :=
  Or.inr (Or.inl ⟨_,_,Or.inl rfl,rfl,rfl⟩)

theorem ear_step (j : Fin P.faces) (i : Fin P.earLength) :
    P.graph.Adj (P.earAt j ⟨i.val,by have := i.isLt; omega⟩)
      (P.earAt j ⟨i.val+1,by have := i.isLt; omega⟩) :=
  Or.inr (Or.inr ⟨j,_,_,Or.inl rfl,rfl,rfl⟩)

theorem attach_step (j : Fin P.faces) :
    P.graph.Adj (P.attachVertex j) (P.departVertex j) := by
  have b := P.attach_bound j
  apply P.spine_step ⟨P.attach j, by change P.attach j < 2 * P.span + 1; omega⟩

def earBoundary (j : Fin P.faces) : Boundary P.graph (P.earLength+1) where
  label := ⟨P.earAt j,P.earAt_injective j⟩
  edge i := by
    have hi := i.isLt
    by_cases wrap : i.val = P.earLength
    · have he : i = ⟨P.earLength,by omega⟩ := Fin.ext wrap
      have hz : next i = ⟨0,by omega⟩ := by
        apply Fin.ext
        simp [next, wrap]
      change P.graph.Adj (P.earAt j i) (P.earAt j (next i))
      have first := (congrArg (P.earAt j) he).trans (P.ear_at_end j)
      have next' := (congrArg (P.earAt j) hz).trans (P.ear_at_zero j)
      rw [first,next']
      exact P.graph.adj_symm (P.attach_step j)
    · have hn : (next i).val = i.val+1 := Nat.mod_eq_of_lt (by omega)
      rw [show next i = ⟨i.val+1,by omega⟩ from Fin.ext hn]
      exact P.ear_step j ⟨i.val,by omega⟩

theorem earBoundary_large : 6 ≤ P.earLength+1 := by
  have := P.perimeter_large
  have := P.threshold_large
  unfold earLength
  omega

def parity : P.Vertex → Nat
  | .inl i => i.val % 2
  | .inr (.inl i) => (i.val+1) % 2
  | .inr (.inr (j,i)) => (P.attach j+i.val+1) % 2

theorem parity_lt (v : P.Vertex) : P.parity v < 2 := by
  rcases v with i | (i | ⟨j,i⟩) <;> exact Nat.mod_lt _ (by decide)

theorem parity_spine (i : Fin (P.spineLength+1)) : P.parity (P.spineAt i) = i.val % 2 := by
  have odd := P.spine_odd
  by_cases h0 : i.val=0
  · simp [spineAt, h0, parity, start, rim]
  · by_cases hn : i.val=P.spineLength
    · have pos : P.spineLength ≠ 0 := fun hz => h0 (hn.trans hz)
      simp [spineAt, hn, pos, parity, finish, rim, odd]
    · have same : i.val - 1 + 1 = i.val := by omega
      simp [spineAt, h0, hn, parity, onSpine, same]

theorem parity_ear (j : Fin P.faces) (i : Fin (P.earLength+1)) :
    P.parity (P.earAt j i) = (P.attach j + i.val) % 2 := by
  have odd := P.ear_odd
  by_cases h0 : i.val=0
  · simp [earAt, h0, attachVertex, P.parity_spine]
  · by_cases hn : i.val=P.earLength
    · have pos : P.earLength ≠ 0 := fun hz => h0 (hn.trans hz)
      simp [earAt, hn, pos, departVertex, P.parity_spine]
      omega
    · simp [earAt, h0, hn, parity, onEar]
      omega

theorem parity_adj {u v : P.Vertex} (h : P.graph.Adj u v) :
    P.parity u ≠ P.parity v := by
  have even := P.perimeter_even
  have large := P.perimeter_large
  have ring (i : Fin P.perimeter) : P.parity (P.rim i) ≠ P.parity (P.rim (next i)) := by
    have hi := i.isLt
    change i.val % 2 ≠ ((i.val+1)%P.perimeter) % 2
    by_cases wrap : i.val+1=P.perimeter
    · rw [wrap, Nat.mod_self]
      omega
    · have small : i.val+1<P.perimeter := by omega
      rw [Nat.mod_eq_of_lt small]
      omega
  rcases h with ⟨i,h | h⟩ | ⟨a,b,steps,rfl,rfl⟩ | ⟨j,a,b,steps,rfl,rfl⟩
  · rw [h.1,h.2]; exact ring i
  · rw [h.1,h.2]; exact (ring i).symm
  · rw [P.parity_spine,P.parity_spine]
    rcases steps with step | step <;> omega
  · rw [P.parity_ear,P.parity_ear]
    rcases steps with step | step <;> omega

theorem bipartite : P.graph.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨P.parity v, P.parity_lt v⟩) ?_⟩
  intro u v h eq
  exact P.parity_adj h (congrArg Fin.val eq)

end NearEuler.EarStrip.Parameters
