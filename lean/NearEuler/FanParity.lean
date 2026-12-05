import NearEuler.FaceParity
import NearEuler.DiskPotential
import NearEuler.FanBoundary

namespace NearEuler.SphericalPolygonMap

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
  {G : SimpleGraph V} (M : SphericalPolygonMap G E F)

def IncidentAt (v : V) := {e : E // v = M.source e ∨ v = M.target e}
def FacesAt (v : V) := {f : F // M.onFace f v}

theorem incident_count (v : V) : Nat.card (M.IncidentAt v) = Nat.card (G.neighborSet v) := by
  classical
  let code (e : M.IncidentAt v) : G.incidenceSet v :=
    ⟨M.edgeCode e.val,G.mk'_mem_incidenceSet_iff.mpr ⟨M.code_edge e.val,e.property⟩⟩
  have bij : Function.Bijective code := by
    constructor
    · intro a b eq
      exact Subtype.ext (M.edgeCode.injective (congrArg Subtype.val eq))
    · rintro ⟨⟨u,w⟩,edge⟩
      obtain ⟨adj,ends⟩ := G.mk'_mem_incidenceSet_iff.mp edge
      obtain ⟨e,ne,a,b⟩ := (M.graph_edges _ _).mp adj
      have atV : v = M.source e ∨ v = M.target e := ends.elim
        (fun eq => eq.symm ▸ a) (fun eq => eq.symm ▸ b)
      exact ⟨⟨e,atV⟩,Subtype.ext (M.code_of_ends ne a b)⟩
  exact Nat.card_congr ((Equiv.ofBijective code bij).trans (G.incidenceSetEquivNeighborSet v))

/-- The local link double count identifies the number of incident faces
with the number of incident edges. -/
theorem faces_count (v : V) : Nat.card (M.FacesAt v) = Nat.card (M.IncidentAt v) := by
  classical
  let I := M.IncidentAt v
  let J := M.FacesAt v
  let _ : Finite I := by
    change Finite {e : E // v = M.source e ∨ v = M.target e}
    infer_instance
  let _ : Finite J := by
    change Finite {f : F // M.onFace f v}
    infer_instance
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype J := Fintype.ofFinite J
  let touches (i : I) (f : J) := M.faceEdge f.val i.val
  let _ (i : I) : Fintype {f : J // touches i f} := Fintype.ofFinite _
  let _ (f : J) : Fintype {i : I // touches i f} := Fintype.ofFinite _
  have fromEdge (i : I) : Nat.card {f : J // touches i f} = 2 := by
    let a : J := ⟨M.firstFace i.val,M.edge_onFace _ _ _ i.property (Or.inl rfl)⟩
    let b : J := ⟨M.secondFace i.val,M.edge_onFace _ _ _ i.property (Or.inr rfl)⟩
    have diff : a ≠ b := fun same => M.faces_distinct i.val (congrArg Subtype.val same)
    apply card_pair (touches i) diff
    intro f
    constructor
    · rintro (h|h)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · rintro (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
  have fromFace (f : J) : Nat.card {i : I // touches i f} = 2 := by
    obtain ⟨a,b,diff,incident⟩ := (M.face_incidence _ _).mp f.property
    let i : I := ⟨a,((incident a).mpr (Or.inl rfl)).1⟩
    let j : I := ⟨b,((incident b).mpr (Or.inr rfl)).1⟩
    have diff' : i ≠ j := fun same => diff (congrArg Subtype.val same)
    apply card_pair (fun e : I => touches e f) diff'
    intro e
    constructor
    · intro h
      exact ((incident e.val).mp ⟨e.property,h⟩).imp Subtype.ext Subtype.ext
    · rintro (rfl|rfl)
      · exact ((incident a).mpr (Or.inl rfl)).2
      · exact ((incident b).mpr (Or.inr rfl)).2
  let swap : (Σ i : I, {f : J // touches i f}) ≃ (Σ f : J, {i : I // touches i f}) :=
    { toFun := fun ⟨i,⟨f,h⟩⟩ => ⟨f,⟨i,h⟩⟩
      invFun := fun ⟨f,⟨i,h⟩⟩ => ⟨i,⟨f,h⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have fromEdge' (i : I) : Fintype.card {f : J // touches i f} = 2 := by
    simpa only [Nat.card_eq_fintype_card] using fromEdge i
  have fromFace' (f : J) : Fintype.card {i : I // touches i f} = 2 := by
    simpa only [Nat.card_eq_fintype_card] using fromFace f
  have left : Fintype.card (Σ i : I, {f : J // touches i f}) = 2 * Fintype.card I := by
    rw [Fintype.card_sigma]
    calc
      _ = ∑ i : I, (2 : ℕ) := Finset.sum_congr rfl fun i _ => fromEdge' i
      _ = _ := by simp [Nat.mul_comm]
  have right : Fintype.card (Σ f : J, {i : I // touches i f}) = 2 * Fintype.card J := by
    rw [Fintype.card_sigma]
    calc
      _ = ∑ f : J, (2 : ℕ) := Finset.sum_congr rfl fun f _ => fromFace' f
      _ = _ := by simp [Nat.mul_comm]
  have count := Fintype.card_congr swap
  rw [left,right] at count
  change Nat.card J = Nat.card I
  simp only [Nat.card_eq_fintype_card]
  omega

end NearEuler.SphericalPolygonMap

namespace NearEuler.PlaneFan

variable {V W E F K : Type} [Fintype V] [Fintype E] [Fintype F]
  {H : SimpleGraph V} {S : SphericalPolygonMap H E F} {G : SimpleGraph W}
  {n : ℕ} {C : Boundary G n} (D : PlaneFan (K := K) S G C)

private theorem old_degree (v : V) :
    Nat.card {w // G.Adj (D.labels (.inl v)) w} =
    Nat.card (H.neighborSet v) + Nat.card {f : K // S.onFace (D.bounded f).1 v} := by
  let _ : Finite K := Finite.of_injective _ D.bounded.injective
  let go : (H.neighborSet v) ⊕ {f : K // S.onFace (D.bounded f).1 v} →
      {w // G.Adj (D.labels (.inl v)) w} :=
    fun x => match x with
    | .inl u => ⟨D.labels (.inl u.val),(D.adjacent_old v u.val).mpr u.property⟩
    | .inr f => ⟨D.labels (.inr f.val),((D.adjacent_center f.val v).mpr f.property).symm⟩
  have bij : Function.Bijective go := by
    constructor
    · rintro (u|f) (v|g) eq
      · exact congrArg Sum.inl (Subtype.ext
          (Sum.inl.inj (D.labels.injective (congrArg Subtype.val eq))))
      · exact (Sum.inl_ne_inr (D.labels.injective (congrArg Subtype.val eq))).elim
      · exact (Sum.inr_ne_inl (D.labels.injective (congrArg Subtype.val eq))).elim
      · exact congrArg Sum.inr (Subtype.ext
          (Sum.inr.inj (D.labels.injective (congrArg Subtype.val eq))))
    · rintro ⟨w,edge⟩
      obtain ⟨u,rfl⟩ := D.labels.surjective w
      rcases u with x|f
      · exact ⟨.inl ⟨x,(D.adjacent_old _ _).mp edge⟩,rfl⟩
      · exact ⟨.inr ⟨f,(D.adjacent_center _ _).mp edge.symm⟩,rfl⟩
  have eq := Nat.card_congr (Equiv.ofBijective go bij)
  rw [Nat.card_sum] at eq
  exact eq.symm

include D in
theorem even_interior_of_bipartite (bipartite : H.IsBipartite) :
    ∀ v ∉ C.vertices, Even (Nat.card {w // G.Adj v w}) := by
  intro v interior
  obtain ⟨a,rfl⟩ := D.labels.surjective v
  rcases a with x|f
  · have inside : ¬ S.onFace S.exterior x :=
      fun on => interior ((D.old_on_boundary x).mpr ((D.outer_vertices x).mp on))
    let faces : {f : K // S.onFace (D.bounded f).1 x} ≃ S.FacesAt x :=
      { toFun := fun f => ⟨(D.bounded f.val).val,f.property⟩
        invFun := fun f => ⟨D.bounded.symm ⟨f.val,fun h => inside (h ▸ f.property)⟩,by simp [f.property]⟩
        left_inv := by intro t; apply Subtype.ext; simp
        right_inv := by intro t; apply Subtype.ext; simp }
    rw [D.old_degree x,Nat.card_congr faces,S.faces_count x,S.incident_count x]
    exact ⟨_,rfl⟩
  · let go (w : {x // S.onFace (D.bounded f).1 x}) : {w // G.Adj (D.labels (.inr f)) w} :=
      ⟨D.labels (.inl w.val),(D.adjacent_center f w.val).mpr w.property⟩
    have bij : Function.Bijective go := by
      constructor
      · intro a b eq
        exact Subtype.ext (Sum.inl.inj (D.labels.injective (congrArg Subtype.val eq)))
      · rintro ⟨w,edge⟩
        obtain ⟨a,rfl⟩ := D.labels.surjective w
        rcases a with a|a
        · exact ⟨⟨a,(D.adjacent_center f a).mp edge⟩,rfl⟩
        · exact (D.adjacent_centers f a edge).elim
    rw [← Nat.card_congr (Equiv.ofBijective go bij)]
    exact S.even_face_size (D.bounded f).1 bipartite

end NearEuler.PlaneFan
