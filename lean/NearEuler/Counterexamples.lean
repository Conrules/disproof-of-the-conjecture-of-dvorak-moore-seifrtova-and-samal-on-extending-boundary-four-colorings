import NearEuler.Fan

namespace NearEuler

def Boundary.edgeVertices {V : Type} {G : SimpleGraph V} {n : Nat}
    (C : Boundary G n) (a b : V) : Prop :=
  ∃ i, (a = C.label i ∧ b = C.label (next i)) ∨
    (b = C.label i ∧ a = C.label (next i))

/-- The parameterized counterexample specified in Theorem 1.1.
The graph and its inherited plane disk are represented by a polygon map
and its bounded-face triangulation. -/
structure Counterexample (perimeter amount threshold : Nat) where
  V : Type
  W : Type
  E : Type
  F : Type
  K : Type
  [finiteV : Fintype V]
  [finiteW : Fintype W]
  [finiteE : Fintype E]
  [finiteF : Fintype F]
  H : SimpleGraph V
  G : SimpleGraph W
  boundary : Boundary G perimeter
  skeleton : SphericalPolygonMap H E F
  triangulation : PlaneFan (K := K) skeleton G boundary
  connected : G.Connected
  even_interior : ∀ v ∉ boundary.vertices, Even (Nat.card {w // G.Adj v w})
  removed : Set W
  removed_are_centers : ∀ v, v ∈ removed ↔ ∃ f : K, triangulation.labels (.inr f) = v
  interior_removed : Disjoint removed boundary.vertices
  independent_removed : G.IsIndepSet removed
  delete : H ≃g G.induce removedᶜ
  delete_is_old : ∀ v, ((delete v : {w // w ∈ removedᶜ}) : W) = triangulation.labels (.inl v)
  bipartite : H.IsBipartite
  selected : Fin amount ↪ K
  face_length : Fin amount → Nat
  face_boundary : ∀ j, Boundary H (face_length j)
  face_length_six : ∀ j, 6 ≤ face_length j
  face_boundary_vertices : ∀ j v,
    skeleton.onFace (triangulation.bounded (selected j)).1 v ↔ v ∈ (face_boundary j).vertices
  face_boundary_edges : ∀ j e,
    let f := (triangulation.bounded (selected j)).1
    (f = skeleton.firstFace e ∨ f = skeleton.secondFace e) ↔
      (face_boundary j).edgeVertices (skeleton.source e) (skeleton.target e)
  face_separation : ∀ i j, i ≠ j → ∀ u ∈ (face_boundary i).vertices, ∀ v ∈ (face_boundary j).vertices,
    (amount : ENat) ≤ H.edist u v
  short_cycles : ∀ {n : Nat} (C : Boundary H n), 3 ≤ n → n ≤ threshold →
    C.vertices = triangulation.boundary.vertices ∧ C.edgeVertices = triangulation.boundary.edgeVertices
  hue : G.Coloring Hue
  precoloring : Fin perimeter → Color
  viable : Viable boundary hue precoloring
  obstructed : ¬ Extends boundary precoloring

def Theorem1_1 : Prop :=
  ∀ perimeter amount threshold : Nat, 6 ≤ perimeter → perimeter % 2 = 0 →
    0 < amount → perimeter ≤ threshold → Nonempty (Counterexample perimeter amount threshold)

namespace EarStrip.Parameters

variable (P : Parameters)

def earCycleEdge (j : Fin P.faces) (i : Fin (P.earLength+1)) : P.Edge :=
  if h : i.val < P.earLength then P.earEdge j ⟨i.val,h⟩
  else P.spineEdge (P.markedIndex j)

theorem earCycleEdge_faces (j : Fin P.faces) (i : Fin (P.earLength+1)) :
    P.HasEdge (P.pocket j) (P.earCycleEdge j i) := by
  unfold earCycleEdge
  split
  · exact Or.inr rfl
  · exact (P.hasEdge_spine).mpr (Or.inr (Or.inr ⟨j,rfl,rfl⟩))

theorem earCycleEdge_vertices (j : Fin P.faces) (i : Fin (P.earLength+1)) :
    let a := (P.earBoundary j).label i
    let b := (P.earBoundary j).label (next i)
    (P.source (P.earCycleEdge j i) = a ∧ P.target (P.earCycleEdge j i) = b) ∨
      (P.target (P.earCycleEdge j i) = a ∧ P.source (P.earCycleEdge j i) = b) := by
  change (P.source (P.earCycleEdge j i) = P.earAt j i ∧
      P.target (P.earCycleEdge j i) = P.earAt j (next i)) ∨
    (P.target (P.earCycleEdge j i) = P.earAt j i ∧
      P.source (P.earCycleEdge j i) = P.earAt j (next i))
  have lt := i.isLt
  unfold earCycleEdge
  split
  · rename_i h
    left
    refine ⟨rfl,?_⟩
    have suc : (next i).val = i.val+1 := Nat.mod_eq_of_lt (by omega)
    exact congrArg (P.earAt j) (Fin.ext suc.symm)
  · rename_i h
    right
    have last : i.val = P.earLength := by omega
    have eq : i = ⟨P.earLength,by omega⟩ := Fin.ext last
    have first : next i = ⟨0,by omega⟩ := by apply Fin.ext; simp [next,last]
    have e := (congrArg (P.earAt j) eq).trans (P.ear_at_end j)
    have z := (congrArg (P.earAt j) first).trans (P.ear_at_zero j)
    exact ⟨e.symm,z.symm⟩

theorem earCycle_edges_exhaust (j : Fin P.faces) (e : P.Edge)
    (has : P.HasEdge (P.pocket j) e) :
    ∃ i, P.earCycleEdge j i = e := by
  rcases e with k | (k | ⟨t,k⟩)
  · change P.HasEdge (P.pocket j) (P.ringEdge k) at has
    rw [P.hasEdge_ring] at has
    simp [exterior,smallFace,wideFace,pocket,earFace,shortSide,longSide] at has
  · change P.HasEdge (P.pocket j) (P.spineEdge k) at has
    rw [P.hasEdge_spine] at has
    have eq : P.markedIndex j = k := by
      simpa [pocket,smallFace,wideFace,earFace,shortSide,longSide] using has
    refine ⟨⟨P.earLength,by omega⟩,?_⟩
    simp [earCycleEdge,eq,spineEdge]
  · change P.HasEdge (P.pocket j) (P.earEdge t k) at has
    rw [P.hasEdge_ear] at has
    have eq : j = t := by simpa [wideFace,pocket,longSide,earFace] using has
    subst t
    exact ⟨⟨k.val,by have := k.isLt; omega⟩,dif_pos k.isLt⟩

theorem earCycle_exact (j : Fin P.faces) (e : P.Edge) :
    P.HasEdge (P.pocket j) e ↔
      (P.earBoundary j).edgeVertices (P.source e) (P.target e) := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := P.earCycle_edges_exhaust j e h
    exact ⟨i,P.earCycleEdge_vertices j i⟩
  · rintro ⟨i,h⟩
    have same :
        ∀ x y, (P.source e = x ∧ P.target e = y) ∨ (P.target e = x ∧ P.source e = y) →
          (P.source (P.earCycleEdge j i) = x ∧ P.target (P.earCycleEdge j i) = y) ∨
            (P.target (P.earCycleEdge j i) = x ∧ P.source (P.earCycleEdge j i) = y) →
            P.SameEnds e (P.earCycleEdge j i) := by
      rintro x y (he|he) (hf|hf)
      · exact Or.inl ⟨he.1.trans hf.1.symm,he.2.trans hf.2.symm⟩
      · exact Or.inr ⟨he.1.trans hf.1.symm,he.2.trans hf.2.symm⟩
      · exact Or.inr ⟨he.2.trans hf.2.symm,he.1.trans hf.1.symm⟩
      · exact Or.inl ⟨he.2.trans hf.2.symm,he.1.trans hf.1.symm⟩
    have eq := P.simple_edge_labels (same _ _ h (P.earCycleEdge_vertices j i))
    exact eq ▸ P.earCycleEdge_faces j i

/-- Cycles supported on the rim use all of its edges. -/
theorem rim_edge_only {n : Nat} (C : Boundary P.graph n) (large : 3 ≤ n)
    (support : C.vertices = P.outer.vertices) :
    C.edgeVertices = P.outer.edgeVertices := by
  funext u v
  apply propext
  have rim_of {x : P.Vertex} (hx : x ∈ C.vertices) : ∃ i, x = P.rim i := by
    rw [support] at hx
    obtain ⟨i,same⟩ := hx
    exact ⟨i,same.symm⟩
  have onRim (i : Fin P.perimeter) : P.rim i ∈ C.vertices := by
    rw [support]
    exact ⟨i,rfl⟩
  have adjacent_rim {x y : P.Vertex} (a : x ∈ C.vertices) (b : y ∈ C.vertices)
      (adj : P.graph.Adj x y) : P.outer.edgeVertices x y := by
    obtain ⟨i,rfl⟩ := rim_of a
    rcases P.rim_neighbors_without_paths i adj (rim_of b) with l|r
    · exact ⟨previous i,Or.inr ⟨l,congrArg P.rim (next_previous i).symm⟩⟩
    · exact ⟨i,Or.inl ⟨rfl,r⟩⟩
  have forward (i : Fin P.perimeter) :
      C.edgeVertices (P.rim i) (P.rim (next i)) := by
    obtain ⟨j,hj⟩ := onRim i
    have forthcoming : P.graph.Adj (P.rim i) (C.label (next j)) :=
      hj ▸ C.edge j
    have prior := C.edge (previous j)
    rw [next_previous, hj] at prior
    have direction := P.rim_neighbors_without_paths i forthcoming (rim_of ⟨next j,rfl⟩)
    rcases direction with left|right
    · have previousDir := P.rim_neighbors_without_paths i (P.graph.adj_symm prior)
        (rim_of ⟨previous j,rfl⟩)
      rcases previousDir with other|other
      · exact (next_ne_previous large j (C.label.injective (left.trans other.symm))).elim
      · exact ⟨previous j,Or.inr ⟨other.symm,by simpa only [next_previous] using hj.symm⟩⟩
    · exact ⟨j,Or.inl ⟨hj.symm,right.symm⟩⟩
  constructor
  · rintro ⟨i,h|h⟩
    · rw [h.1,h.2]
      exact adjacent_rim ⟨i,rfl⟩ ⟨next i,rfl⟩ (C.edge i)
    · rw [h.1,h.2]
      exact adjacent_rim ⟨next i,rfl⟩ ⟨i,rfl⟩ (P.graph.adj_symm (C.edge i))
  · rintro ⟨i,h|h⟩
    · rw [h.1,h.2]
      exact forward i
    · rw [h.1,h.2]
      obtain ⟨j,a|a⟩ := forward i
      · exact ⟨j,Or.inr a⟩
      · exact ⟨j,Or.inl a⟩

noncomputable def counterexample : Counterexample P.perimeter P.faces P.threshold where
  V := P.Vertex
  W := P.ExpandedVertex
  E := P.Edge
  F := P.Face
  K := P.BoundedFace
  H := P.graph
  G := P.expanded
  boundary := P.rimExpanded
  skeleton := P.spherical
  triangulation := P.fan
  connected := P.fan.connected
  even_interior := P.even_interior
  removed := P.centers
  removed_are_centers := fun _ => Iff.rfl
  interior_removed := P.centers_interior
  independent_removed := P.centers_independent
  delete := P.deleteCenters
  delete_is_old := fun _ => rfl
  bipartite := P.bipartite
  selected := ⟨P.earFace,fun _ _ h => Sum.inr.inj h⟩
  face_length := fun _ => P.earLength+1
  face_boundary := P.earBoundary
  face_length_six := fun _ => P.earBoundary_large
  face_boundary_vertices := fun _ _ => Iff.rfl
  face_boundary_edges := P.earCycle_exact
  face_separation := by
    intro i j distinct u hu v hv
    obtain ⟨a,rfl⟩ := hu
    obtain ⟨b,rfl⟩ := hv
    exact P.ear_separation distinct a b
  short_cycles := fun C large short =>
    ⟨P.short_cycle C large short,P.rim_edge_only C large (P.short_cycle C large short)⟩
  hue := P.coloring
  precoloring := Grid.chosenColors P.perimeter
  viable := P.viable
  obstructed := P.no_extension

end EarStrip.Parameters

theorem theorem1_1 : Theorem1_1 := by
  intro perimeter amount threshold large even positive control
  let P : EarStrip.Parameters := ⟨perimeter,amount,threshold,large,even,positive,control⟩
  exact ⟨P.counterexample⟩

end NearEuler
