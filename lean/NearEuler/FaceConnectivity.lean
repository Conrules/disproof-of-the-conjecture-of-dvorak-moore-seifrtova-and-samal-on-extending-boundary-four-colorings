import NearEuler.SpineCorners

namespace NearEuler.EarStrip.Parameters

variable (P : Parameters)

def faceGraph (f : P.Face) : SimpleGraph P.Vertex where
  Adj u v := ∃ e, P.HasEdge f e ∧ P.Incident e u ∧ P.Incident e v ∧ u ≠ v
  symm := ⟨by rintro u v ⟨e,h,hu,hv,ne⟩; exact ⟨e,h,hv,hu,ne.symm⟩⟩
  loopless := ⟨by rintro u ⟨_,_,_,_,ne⟩; exact ne rfl⟩

theorem faceGraph_le (f : P.Face) : P.faceGraph f ≤ P.graph := by
  rintro u v ⟨e,_,hu,hv,ne⟩
  exact P.graph_edges.mpr ⟨e,hu,hv,ne⟩

theorem edge_in_face {f : P.Face} {e : P.Edge} (mem : P.HasEdge f e) :
    (P.faceGraph f).Adj (P.source e) (P.target e) :=
  ⟨e,mem,Or.inl rfl,Or.inr rfl,P.source_ne_target e⟩

theorem path_reachable {V : Type} {G : SimpleGraph V}
    {n : Nat} (a : Fin n → V) {i j : Fin n} (ord : i.val ≤ j.val)
    (step : ∀ k (_l : i.val ≤ k) (h : k < j.val),
      G.Reachable (a ⟨k,by have := j.isLt; omega⟩) (a ⟨k+1,by have := j.isLt; omega⟩)) :
    G.Reachable (a i) (a j) := by
  have hi := i.isLt
  have hj := j.isLt
  have all : ∀ k (hk : k ≤ j.val), i.val ≤ k → G.Reachable (a i) (a ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk min
      have eq : i = ⟨0,by omega⟩ := Fin.ext (by change i.val = 0; omega)
      rw [← eq]
    | succ k ih =>
      intro hk min
      by_cases e : i.val = k+1
      · have eq : i = ⟨k+1,by omega⟩ := Fin.ext e
        rw [← eq]
      · exact (ih (by omega) (by omega)).trans (step k (by omega) (by omega))
  exact all j.val (by omega) ord

theorem in_rim_arc {f : P.Face} (i j : Fin P.perimeter) (ord : i.val ≤ j.val)
    (contains : ∀ k : Fin P.perimeter, i.val ≤ k.val → k.val < j.val →
      P.HasEdge f (P.ringEdge k)) :
    (P.faceGraph f).Reachable (P.rim i) (P.rim j) := by
  apply path_reachable P.rim ord
  intro k hk h
  let a : Fin P.perimeter := ⟨k,by have := j.isLt; omega⟩
  have adj := P.edge_in_face (contains a hk h)
  have nth : next a = ⟨k+1,by have := j.isLt; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by have := j.isLt; change k+1<P.perimeter; omega))
  change (P.faceGraph f).Adj (P.rim a) (P.rim (next a)) at adj
  rw [nth] at adj
  exact adj.reachable

theorem in_ear {f : P.Face} (j : Fin P.faces) (i : Fin (P.earLength+1))
    (contains : ∀ k : Fin P.earLength, P.HasEdge f (P.earEdge j k)) :
    (P.faceGraph f).Reachable (P.attachVertex j) (P.earAt j i) := by
  rw [← P.ear_at_zero j]
  apply path_reachable (P.earAt j) (by exact Nat.zero_le i.val)
  intro k _ lt
  have h := i.isLt
  exact (P.edge_in_face (contains ⟨k,by omega⟩)).reachable

theorem in_small_spine (i : Fin (P.spineLength+1)) :
    (P.faceGraph P.smallFace).Reachable P.start (P.spineAt i) := by
  rw [← P.spine_at_zero]
  apply path_reachable P.spineAt (by exact Nat.zero_le i.val)
  intro k _ lt
  have h := i.isLt
  let a : Fin P.spineLength := ⟨k,by omega⟩
  exact (P.edge_in_face (e := P.spineEdge a) (Or.inl rfl)).reachable

theorem in_wide_spine (i : Fin (P.spineLength+1)) :
    (P.faceGraph P.wideFace).Reachable P.start (P.spineAt i) := by
  rw [← P.spine_at_zero]
  apply path_reachable P.spineAt (by exact Nat.zero_le i.val)
  intro k _ lt
  have h := i.isLt
  let a : Fin P.spineLength := ⟨k,by omega⟩
  cases he : P.marker a with
  | none =>
    apply SimpleGraph.Adj.reachable
    exact P.edge_in_face (e := P.spineEdge a) (P.hasEdge_spine.mpr (Or.inr (Or.inl ⟨he,rfl⟩)))
  | some j =>
    have marked := P.marker_eq_some.mp he
    have eq : P.attach j = k := congrArg Fin.val marked
    have route := P.in_ear j ⟨P.earLength,by omega⟩
      (f := P.wideFace) (fun _ => (P.hasEdge_ear).mpr (Or.inl rfl))
    rw [P.ear_at_end j] at route
    have atStart : P.attachVertex j = P.spineAt ⟨k,by omega⟩ :=
      congrArg P.spineAt (Fin.ext eq)
    have atEnd : P.departVertex j = P.spineAt ⟨k+1,by omega⟩ :=
      congrArg P.spineAt (Fin.ext (congrArg (·+1) eq))
    rwa [atStart,atEnd] at route

theorem reachable_in_face (f : P.Face) {u v : P.Vertex}
    (hu : P.OnFace f u) (hv : P.OnFace f v) :
    (P.faceGraph f).Reachable u v := by
  rcases f with _ | (b | j)
  · have reach {w : P.Vertex} (h : P.OnFace P.exterior w) :
        (P.faceGraph P.exterior).Reachable P.start w := by
      obtain ⟨i,rfl⟩ := h
      exact P.in_rim_arc ⟨0,by have := P.perimeter_large; omega⟩ i
        (Nat.zero_le i.val) (fun k _ _ => (P.hasEdge_ring).mpr (Or.inl rfl))
    exact (reach hu).symm.trans (reach hv)
  · cases b
    · have reach (w : P.Vertex) (mem : P.OnFace P.smallFace w) :
          (P.faceGraph P.smallFace).Reachable P.start w := by
        rcases w with i | (k | ⟨j,k⟩)
        · have hi : i.val ≤ 3 := mem
          exact P.in_rim_arc ⟨0,by have := P.perimeter_large; omega⟩ i
            (Nat.zero_le i.val) (fun k _ lt => (P.hasEdge_ring).mpr (Or.inr (Or.inl ⟨by omega,rfl⟩)))
        · have hk := k.isLt
          let i : Fin (P.spineLength+1) := ⟨k.val+1,by omega⟩
          have eq := (P.spine_at_eq_inner i k).mpr rfl
          change (P.faceGraph P.smallFace).Reachable P.start (P.onSpine k)
          exact eq ▸ P.in_small_spine i
        · exact False.elim mem
      exact (reach u hu).symm.trans (reach v hv)
    · have reach (w : P.Vertex) (mem : P.OnFace P.wideFace w) :
          (P.faceGraph P.wideFace).Reachable P.start w := by
        rcases w with i | (k | ⟨j,k⟩)
        · have hi : i.val=0 ∨ 3 ≤ i.val := mem
          rcases hi with eq | hi
          · have atStart : P.rim i = P.start := congrArg P.rim (Fin.ext eq)
            change (P.faceGraph P.wideFace).Reachable P.start (P.rim i)
            rw [atStart]
          · have init := P.in_wide_spine ⟨P.spineLength,by omega⟩
            rw [P.spine_at_end] at init
            exact init.trans (P.in_rim_arc ⟨3,by have := P.perimeter_large; omega⟩ i hi
              (fun k le _ => (P.hasEdge_ring).mpr (Or.inr (Or.inr ⟨le,rfl⟩))))
        · have hk := k.isLt
          let i : Fin (P.spineLength+1) := ⟨k.val+1,by omega⟩
          have eq := (P.spine_at_eq_inner i k).mpr rfl
          change (P.faceGraph P.wideFace).Reachable P.start (P.onSpine k)
          exact eq ▸ P.in_wide_spine i
        · have hk := k.isLt
          let i : Fin (P.earLength+1) := ⟨k.val+1,by omega⟩
          have eq := (P.ear_at_eq_inner j j i k).mpr ⟨rfl,rfl⟩
          have bound := P.attach_bound j
          have init : (P.faceGraph P.wideFace).Reachable P.start (P.attachVertex j) :=
            P.in_wide_spine ⟨P.attach j,by change P.attach j < 2 * P.span + 1 + 1; omega⟩
          change (P.faceGraph P.wideFace).Reachable P.start (P.onEar j k)
          exact eq ▸ init.trans (P.in_ear j i (fun _ => (P.hasEdge_ear).mpr (Or.inl rfl)))
      exact (reach u hu).symm.trans (reach v hv)
  · obtain ⟨i,rfl⟩ := hu
    obtain ⟨k,rfl⟩ := hv
    have a := P.in_ear j i (f := P.pocket j) (fun _ => (P.hasEdge_ear).mpr (Or.inr rfl))
    have b := P.in_ear j k (f := P.pocket j) (fun _ => (P.hasEdge_ear).mpr (Or.inr rfl))
    exact a.symm.trans b

end NearEuler.EarStrip.Parameters
