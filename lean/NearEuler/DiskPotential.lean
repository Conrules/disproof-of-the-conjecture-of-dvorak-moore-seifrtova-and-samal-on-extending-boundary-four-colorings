import NearEuler.PolygonBoundary
import NearEuler.TreePotential

namespace NearEuler.SphericalPolygonMap

open SimpleGraph

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable {G : SimpleGraph V} (M : SphericalPolygonMap G E F)

def dualLink (f g : F) : Prop := ∃ e : E, M.faceEdge f e ∧ M.faceEdge g e

theorem dual_reachable (f : F) : Relation.ReflTransGen M.dualLink M.exterior f := by
  classical
  by_cases outside : f = M.exterior
  · subst f
    exact Relation.ReflTransGen.refl
  obtain ⟨v,vOn⟩ := M.face_nonempty M.exterior
  obtain ⟨e,d,_,inc⟩ := (M.face_incidence _ _).mp vOn
  have face := ((inc e).mpr (Or.inl rfl)).2
  have enter (g : F) (boundary : M.faceEdge g e) (inside : g ≠ M.exterior) :
      Relation.ReflTransGen M.dualLink M.exterior f := by
    have chain := M.interior_faces_connected ⟨g,inside⟩ ⟨f,outside⟩
    have climb {a b : M.InteriorFace} (path : Relation.ReflTransGen M.shareMapEdge a b) :
        Relation.ReflTransGen M.dualLink a.val b.val := by
      induction path with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ h ih => exact ih.tail h
    exact (Relation.ReflTransGen.single ⟨e,face,boundary⟩).trans (climb chain)
  rcases face with h|h
  · exact enter (M.secondFace e) (Or.inr rfl) (h.symm ▸ (M.faces_distinct e).symm)
  · exact enter (M.firstFace e) (Or.inl rfl) (h.symm ▸ M.faces_distinct e)

private theorem crossing {seen : Finset F} (exterior : M.exterior ∈ seen) (incomplete : seen ≠ Finset.univ) :
    ∃ e : E, ∃ f ∉ seen, ∃ g ∈ seen,
      (M.firstFace e = f ∧ M.secondFace e = g) ∨ (M.secondFace e = f ∧ M.firstFace e = g) := by
  classical
  by_contra none
  have transfer {f g : F} (old : f ∈ seen) (step : M.dualLink f g) : g ∈ seen := by
    by_contra fresh
    rcases step with ⟨e,here,there⟩
    rcases here with a|a <;> rcases there with b|b
    · exact fresh (a.trans b.symm ▸ old)
    · exact none ⟨e,g,fresh,f,old,Or.inr ⟨b.symm,a.symm⟩⟩
    · exact none ⟨e,g,fresh,f,old,Or.inl ⟨b.symm,a.symm⟩⟩
    · exact fresh (a.trans b.symm ▸ old)
  apply incomplete
  ext f
  have all : f ∈ seen := by
    induction M.dual_reachable f with
    | refl => exact exterior
    | tail _ step ih => exact transfer ih step
  simp [all]

def edgeCode : E ↪ Sym2 V where
  toFun e := s(M.source e,M.target e)
  inj' := fun _ _ eq => M.edges_unique _ _ (Sym2.eq_iff.mp eq)

theorem code_edge (e : E) : G.Adj (M.source e) (M.target e) :=
  (M.graph_edges _ _).mpr ⟨e,M.ends_distinct e,Or.inl rfl,Or.inr rfl⟩

theorem code_of_ends {e : E} {u v : V} (distinct : u ≠ v)
    (hu : u = M.source e ∨ u = M.target e) (hv : v = M.source e ∨ v = M.target e) :
    M.edgeCode e = s(u,v) := by
  rcases hu with a|a <;> rcases hv with b|b
  · exact (distinct (a.trans b.symm)).elim
  · exact (Sym2.eq_iff.mpr (Or.inl ⟨a.symm,b.symm⟩))
  · exact (Sym2.eq_iff.mpr (Or.inr ⟨b.symm,a.symm⟩))
  · exact (distinct (a.trans b.symm)).elim

def remaining (erased : Finset E) : SimpleGraph V :=
  G.deleteEdges (M.edgeCode '' (erased : Set E))

theorem remaining_code (erased : Finset E) (e : E) :
    (M.remaining erased).Adj (M.source e) (M.target e) ↔ e ∉ erased := by
  rw [remaining,SimpleGraph.deleteEdges_adj]
  constructor
  · exact fun h => fun he => h.2 ⟨e,he,rfl⟩
  · refine fun h => ⟨M.code_edge e,?_⟩
    rintro ⟨d,hd,eq⟩
    exact h (M.edgeCode.injective eq ▸ hd)

theorem remaining_edge {erased : Finset E} {e : E} {u v : V}
    (retained : e ∉ erased) (distinct : u ≠ v)
    (hu : u = M.source e ∨ u = M.target e) (hv : v = M.source e ∨ v = M.target e) :
    (M.remaining erased).Adj u v := by
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨(M.graph_edges _ _).mpr ⟨e,distinct,hu,hv⟩,?_⟩
  rintro ⟨d,hd,eq⟩
  exact retained (M.edgeCode.injective (eq.trans (M.code_of_ends distinct hu hv).symm) ▸ hd)

private theorem remaining_count (erased : Finset E) :
    Nat.card (M.remaining erased).edgeSet = Fintype.card E - erased.card := by
  classical
  let a : (↑erasedᶜ : Type) → (M.remaining erased).edgeSet := fun e =>
    ⟨M.edgeCode e.val,(M.remaining_code _ _).mpr (Finset.mem_compl.mp e.property)⟩
  have injective : Function.Injective a :=
    fun _ _ same => Subtype.ext (M.edgeCode.injective (congrArg Subtype.val same))
  have surjective : Function.Surjective a := by
    rintro ⟨⟨u,v⟩,edge⟩
    have h : (M.remaining erased).Adj u v := edge
    obtain ⟨e,ne,hu,hv⟩ := (M.graph_edges _ _).mp (SimpleGraph.deleteEdges_adj.mp h).1
    have same := M.code_of_ends ne hu hv
    have keep : e ∉ erased := fun he => (SimpleGraph.deleteEdges_adj.mp h).2 ⟨e,he,same⟩
    exact ⟨⟨e,Finset.mem_compl.mpr keep⟩,Subtype.ext same⟩
  rw [← Nat.card_congr (Equiv.ofBijective a ⟨injective,surjective⟩)]
  simp [Nat.card_eq_fintype_card]

theorem remaining_insert [DecidableEq E] (erased : Finset E) (e : E) :
    M.remaining (insert e erased) = (M.remaining erased).deleteEdges {M.edgeCode e} := by
  ext u v
  simp [remaining,Set.mem_image,eq_comm]

variable {A : Type*} [AddCommGroup A]

/-- Face peeling removes one edge when a bounded polygon is reached
from the marked faces. The rest of its cycle is still present, so
connectivity is preserved. Euler's formula gives a tree at the end,
and each polygon's local potential identifies the deleted weight. -/
theorem disk_potential_of_local (weight : V → V → A)
    (skew : ∀ ⦃u v⦄, G.Adj u v → weight v u = -weight u v)
    (localPotentials : ∀ f ≠ M.exterior, ∃ z : V → A, Integrates (M.polygon f) weight z)
    (root : V) (initial : A) : ∃ f : V → A, f root = initial ∧ Integrates G weight f := by
  classical
  let Phase (n : ℕ) : Prop := ∀ (seen : Finset F) (erased : Finset E),
    Fintype.card F - seen.card = n → M.exterior ∈ seen → erased.card+1 = seen.card →
    (∀ e ∈ erased, M.firstFace e ∈ seen ∧ M.secondFace e ∈ seen) →
    (M.remaining erased).Connected →
    ∃ f : V → A, f root = initial ∧
      ∀ e ∉ erased, f (M.target e) = f (M.source e) + weight (M.source e) (M.target e)
  have phase (n : ℕ) : Phase n := by
    induction n using Nat.strong_induction_on with
    | h n inductionStep =>
      intro seen erased sized exterior card marks connected
      by_cases complete : seen = Finset.univ
      · have euler := M.euler
        rw [complete,Finset.card_univ] at card
        have feasible := Finset.card_le_univ erased
        have endTree : (M.remaining erased).IsTree := by
          refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨connected,?_⟩
          rw [M.remaining_count,Nat.card_eq_fintype_card]
          omega
        obtain ⟨f,atRoot,w⟩ := tree_potential endTree weight
          (fun {_ _} h => skew (SimpleGraph.deleteEdges_adj.mp h).1) root initial
        exact ⟨f,atRoot,fun e he => w ((M.remaining_code erased e).mpr he)⟩
      · obtain ⟨e,f,fresh,g,old,atEdge⟩ := M.crossing exterior complete
        have eOn : M.faceEdge f e := atEdge.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm)
        have kept {d : E} (on : M.faceEdge f d) : d ∉ erased := fun removed => by
          rcases on with h|h
          · exact fresh (h.symm ▸ (marks d removed).1)
          · exact fresh (h.symm ▸ (marks d removed).2)
        let nextSeen := insert f seen
        let nextErased := insert e erased
        let around := (M.polygon f).deleteEdges {M.edgeCode e}
        have uncut : around ≤ M.remaining nextErased := by
          intro u v adj
          obtain ⟨edge,avoids⟩ := SimpleGraph.deleteEdges_adj.mp adj
          obtain ⟨d,uv,p,q,on⟩ := edge
          have distinct : d ≠ e := by
            rintro rfl
            exact avoids (Set.mem_singleton_iff.mpr (M.code_of_ends uv p q).symm)
          have present : d ∉ nextErased :=
            fun h => (Finset.mem_insert.mp h).elim distinct (kept on)
          exact M.remaining_edge present uv p q
        have walkAround : around.Reachable (M.source e) (M.target e) := M.polygon_avoids_edge eOn
        have avoids : ((M.remaining erased).deleteEdges {s(M.source e,M.target e)}).Reachable
            (M.source e) (M.target e) := by
          change ((M.remaining erased).deleteEdges {M.edgeCode e}).Reachable _ _
          rw [← M.remaining_insert]
          exact walkAround.mono uncut
        have nextConn : (M.remaining nextErased).Connected := by
          rw [show nextErased = insert e erased by rfl,M.remaining_insert]
          exact connected.connected_delete_edge_of_not_isBridge (fun h => SimpleGraph.isBridge_iff.mp h avoids)
        have sCount : nextSeen.card = seen.card+1 := Finset.card_insert_of_notMem fresh
        have eCount : nextErased.card = erased.card+1 := Finset.card_insert_of_notMem (kept eOn)
        have bigger : seen.card < Fintype.card F :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,complete⟩)
        have nextSmall : Fintype.card F-nextSeen.card < n := by omega
        have nextMarks (d : E) (hd : d ∈ nextErased) : M.firstFace d ∈ nextSeen ∧ M.secondFace d ∈ nextSeen := by
          rcases Finset.mem_insert.mp hd with rfl|hd
          · rcases atEdge with h|h
            · exact ⟨Finset.mem_insert.mpr (Or.inl h.1),Finset.mem_insert.mpr (Or.inr (h.2.symm ▸ old))⟩
            · exact ⟨Finset.mem_insert.mpr (Or.inr (h.2.symm ▸ old)),Finset.mem_insert.mpr (Or.inl h.1)⟩
          · exact ⟨Finset.mem_insert_of_mem (marks d hd).1,Finset.mem_insert_of_mem (marks d hd).2⟩
        obtain ⟨h,atRoot,values⟩ := inductionStep _ nextSmall nextSeen nextErased rfl
          (Finset.mem_insert_of_mem exterior) (by omega) nextMarks nextConn
        have follows {u v : V} (adj : (M.remaining nextErased).Adj u v) : h v = h u + weight u v := by
          have original := (SimpleGraph.deleteEdges_adj.mp adj).1
          obtain ⟨d,ne,x,y⟩ := (M.graph_edges _ _).mp original
          have good : d ∉ nextErased := fun hd =>
            (SimpleGraph.deleteEdges_adj.mp adj).2 ⟨d,hd,M.code_of_ends ne x y⟩
          have val := values d good
          rcases x with x|x <;> rcases y with y|y
          · exact (ne (x.trans y.symm)).elim
          · simpa only [x,y] using val
          · rw [x,y] at original ⊢
            rw [val,skew original.symm]
            simp [add_assoc]
          · exact (ne (x.trans y.symm)).elim
        refine ⟨h,atRoot,?_⟩
        intro d hd
        by_cases same : d = e
        · subst d
          obtain ⟨q,qValid⟩ := localPotentials f (fun eq => fresh (eq.symm ▸ exterior))
          obtain ⟨walk⟩ := walkAround
          have qAround : Integrates around weight q :=
            fun {_ _} h => qValid (SimpleGraph.deleteEdges_adj.mp h).1
          have hAround : Integrates around weight h := fun {_ _} e => follows (uncut e)
          have closed := qAround.along_walk walk
          have direct := qValid (M.polygon_fromLabel eOn)
          have exactWeight := add_left_cancel (closed.symm.trans direct)
          rw [hAround.along_walk walk,exactWeight]
        · exact values d (fun x => (Finset.mem_insert.mp x).elim same hd)
  have noErase : (M.remaining (∅ : Finset E)).Connected := by
    simpa [remaining] using M.graph_connected
  obtain ⟨f,atRoot,label⟩ := phase _ {M.exterior} ∅ rfl (by simp) (by simp) (by simp) noErase
  refine ⟨f,atRoot,?_⟩
  intro u v adj
  obtain ⟨d,ne,hu,hv⟩ := (M.graph_edges _ _).mp adj
  have follows := label d (by simp)
  rcases hu with x|x <;> rcases hv with y|y
  · exact (ne (x.trans y.symm)).elim
  · simpa only [x,y] using follows
  · rw [x,y] at adj ⊢
    rw [follows,skew adj.symm]
    simp [add_assoc]
  · exact (ne (x.trans y.symm)).elim

/-- Zero sums on triangles give the local potentials needed by face peeling. -/
theorem disk_potential (triangle : ∀ f ≠ M.exterior, ({v | M.onFace f v} : Set V).ncard = 3)
    (weight : V → V → A)
    (skew : ∀ ⦃u v⦄, G.Adj u v → weight v u = -weight u v)
    (flat : ∀ ⦃u v w⦄, G.Adj u v → G.Adj v w → G.Adj w u →
      weight u v + weight v w + weight w u = 0)
    (root : V) (initial : A) : ∃ f : V → A, f root = initial ∧ Integrates G weight f := by
  classical
  apply M.disk_potential_of_local weight skew _ root initial
  intro f interior
  obtain ⟨a,ha⟩ := M.face_nonempty f
  let q (v : V) : A := if v = a then 0 else weight a v
  refine ⟨q,?_⟩
  rintro u v ⟨e,ne,atU,atV,on⟩
  have h : G.Adj u v := (M.graph_edges _ _).mpr ⟨e,ne,atU,atV⟩
  by_cases hu : u = a
  · subst u
    simp [q,ne.symm]
  by_cases hv : v = a
  · subst v
    simp [q,hu,skew h]
  have fu := M.edge_onFace f e u atU on
  have fv := M.edge_onFace f e v atV on
  have connects {v : V} (hv : M.onFace f v) (ne : a ≠ v) : G.Adj a v := by
    obtain ⟨e,_,p,q⟩ := M.face_edge_of_three (triangle f interior) ha hv ne
    exact (M.graph_edges _ _).mpr ⟨e,ne,p,q⟩
  have au := connects fu (Ne.symm hu)
  have av := connects fv (Ne.symm hv)
  have close := flat au h av.symm
  rw [skew av] at close
  have eq : weight a u + weight u v = weight a v :=
    sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using close)
  simp [q,hu,hv,eq]

end NearEuler.SphericalPolygonMap
