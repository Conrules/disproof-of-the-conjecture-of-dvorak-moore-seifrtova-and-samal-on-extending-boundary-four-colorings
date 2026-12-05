import NearEuler.Surface
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Sum

namespace NearEuler

theorem card_pair {A : Type} [Fintype A] (p : A → Prop) {a b : A} (ne : a ≠ b)
    (describe : ∀ x, p x ↔ x = a ∨ x = b) : Nat.card {x // p x} = 2 := by
  classical
  let _ : Fintype {x // p x} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have eq : Finset.univ.filter p = {a,b} := by
    ext x
    simp [describe]
  rw [eq]
  simp [ne]

theorem card_triple {A : Type} [Fintype A] (p : A → Prop) {a b c : A}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (describe : ∀ x, p x ↔ x = a ∨ x = b ∨ x = c) : Nat.card {x // p x} = 3 := by
  classical
  let _ : Fintype {x // p x} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have eq : Finset.univ.filter p = {a,b,c} := by
    ext x
    simp [describe]
  rw [eq]
  simp [ab,ac,bc]

namespace EarStrip.Parameters

variable (P : Parameters)

theorem count_incident_faces (v : P.Vertex) :
    Nat.card {f // P.OnFace f v} = Nat.card {e // P.Incident e v} := by
  let c := P.corner v
  cases h : c.extra with
  | none =>
    have same := c.two h
    have f := card_pair (fun f => P.OnFace f v) c.left_ne.symm (by
      intro f
      simp [c.onFace f, ← same])
    have e := card_pair (fun e => P.Incident e v) c.different (by
      intro e
      simp [c.incident e,h])
    rw [f,e]
  | some x =>
    obtain ⟨xa,xb,lr,hx⟩ := c.three h
    have f := card_triple (fun f => P.OnFace f v) c.left_ne.symm c.right_ne.symm lr c.onFace
    have e := card_triple (fun e => P.Incident e v) c.different xa.symm xb.symm (by
      intro e
      simpa [h,eq_comm (a:=x)] using c.incident e)
    rw [f,e]

def otherEnd (v : P.Vertex) (e : P.Edge) : P.Vertex :=
  if v = P.source e then P.target e else P.source e

theorem otherEnd_adj {v : P.Vertex} {e : P.Edge} (inc : P.Incident e v) :
    P.graph.Adj v (P.otherEnd v e) := by
  unfold otherEnd
  split
  · rename_i eq
    rw [eq]
    exact P.source_target_adj e
  · rename_i ne
    have eq := inc.resolve_left ne
    rw [eq]
    exact P.graph.adj_symm (P.source_target_adj e)

theorem otherEnd_unique {v : P.Vertex} {e : P.Edge} {w : P.Vertex}
    (inc : P.Incident e v) (inc' : P.Incident e w) (ne : v ≠ w) :
    P.otherEnd v e = w := by
  unfold otherEnd
  split
  · rename_i eq
    exact (inc'.resolve_left (fun h => ne (eq.trans h.symm))).symm
  · rename_i hn
    have eq := inc.resolve_left hn
    exact (inc'.resolve_right (fun h => ne (eq.trans h.symm))).symm

noncomputable def edgesToNeighbors (v : P.Vertex) :
    {e // P.Incident e v} ≃ {w // P.graph.Adj v w} :=
  Equiv.ofBijective (fun e => ⟨P.otherEnd v e.1,P.otherEnd_adj e.2⟩) (by
    constructor
    · rintro ⟨e,he⟩ ⟨f,hf⟩ equal
      have same := congrArg Subtype.val equal
      change P.otherEnd v e = P.otherEnd v f at same
      have eve (g : P.Edge) (hg : P.Incident g v) :
          (v = P.source g ∧ P.otherEnd v g = P.target g) ∨
            (v = P.target g ∧ P.otherEnd v g = P.source g) := by
        unfold otherEnd
        split
        · exact Or.inl ⟨‹_›,rfl⟩
        · exact Or.inr ⟨hg.resolve_left ‹_›,rfl⟩
      apply Subtype.ext
      apply P.simple_edge_labels
      rcases eve e he with ⟨es,et⟩|⟨et,es⟩ <;>
        rcases eve f hf with ⟨fs,ft⟩|⟨ft,fs⟩
      · exact Or.inl ⟨es.symm.trans fs, et.symm.trans (same.trans ft)⟩
      · exact Or.inr ⟨es.symm.trans ft, et.symm.trans (same.trans fs)⟩
      · exact Or.inr ⟨es.symm.trans (same.trans ft), et.symm.trans fs⟩
      · exact Or.inl ⟨es.symm.trans (same.trans fs), et.symm.trans ft⟩
    · rintro ⟨w,hw⟩
      obtain ⟨e,ev,ew,ne⟩ := P.graph_edges.mp hw
      exact ⟨⟨e,ev⟩,Subtype.ext (P.otherEnd_unique ev ew ne)⟩)

def facesToBounded (v : P.Vertex) (interior : v ∉ P.outer.vertices) :
    {f // P.OnFace f v} ≃ {f // P.onFace f v} where
  toFun := fun ⟨f,h⟩ => match f with
    | none => (interior h).elim
    | some f => ⟨f,h⟩
  invFun := fun ⟨f,h⟩ => ⟨some f,h⟩
  left_inv := by
    rintro ⟨_|f,h⟩
    · exact (interior h).elim
    · rfl
  right_inv _ := rfl

theorem expanded_old_degree (v : P.Vertex) (interior : v ∉ P.outer.vertices) :
    Nat.card {w // P.expanded.Adj (P.old v) w} =
      2 * Nat.card {w // P.graph.Adj v w} := by
  have parts : {w // P.expanded.Adj (P.old v) w} ≃
      ({w // P.graph.Adj v w} ⊕ {f // P.onFace f v}) := Equiv.subtypeSum
  have faces := (Nat.card_congr (P.facesToBounded v interior)).symm
  have edges := Nat.card_congr (P.edgesToNeighbors v)
  rw [Nat.card_congr parts,Nat.card_sum,faces,P.count_incident_faces,edges]
  omega

theorem expanded_center_degree (f : P.BoundedFace) :
    Nat.card {v // P.expanded.Adj (P.center f) v} = Nat.card {v // P.onFace f v} := by
  let equiv : {v // P.expanded.Adj (P.center f) v} ≃ {v // P.onFace f v} :=
    { toFun := fun ⟨x,h⟩ => match x with
        | .inl v => ⟨v,h⟩
        | .inr _ => False.elim h
      invFun := fun ⟨v,h⟩ => ⟨P.old v,h⟩
      left_inv := by
        rintro ⟨v|g,h⟩
        · rfl
        · exact False.elim h
      right_inv := fun _ => rfl }
  exact Nat.card_congr equiv

theorem ear_degree_even (j : Fin P.faces) : Even (Nat.card {v // P.onFace (P.earFace j) v}) := by
  let e : Fin (P.earLength+1) ≃ {v // P.onFace (P.earFace j) v} :=
    Equiv.ofBijective (fun i => ⟨P.earAt j i,⟨i,rfl⟩⟩)
      ⟨fun _ _ same => P.earAt_injective j (congrArg Subtype.val same),
        fun ⟨_,i,h⟩ => ⟨i,Subtype.ext h⟩⟩
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fin]
  have odd := P.ear_odd
  exact ⟨(P.earLength+1)/2,by omega⟩

theorem small_degree_even : Even (Nat.card {v // P.onFace P.shortSide v}) := by
  let rimMap : Fin 4 ≃ {i : Fin P.perimeter // i.val ≤ 3} :=
    { toFun := fun i => ⟨⟨i.val,by have := P.perimeter_large; have := i.isLt; omega⟩,
            by have := i.isLt; change i.val≤3; omega⟩
      invFun := fun i => ⟨i.1.val,by have := i.2; omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let parts : {v // P.onFace P.shortSide v} ≃
      ({i : Fin P.perimeter // i.val ≤ 3} ⊕
        ({k : Fin (P.spineLength-1) // True} ⊕
          {k : Fin P.faces × Fin (P.earLength-1) // False})) :=
    Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _) Equiv.subtypeSum)
  rw [Nat.card_congr parts,Nat.card_sum,Nat.card_sum,← Nat.card_congr rimMap,Nat.card_subtype_true]
  let _ : IsEmpty {k : Fin P.faces × Fin (P.earLength-1) // False} := ⟨fun k => k.2⟩
  simp only [Nat.card_of_isEmpty,Nat.add_zero,Nat.card_eq_fintype_card,Fintype.card_fin]
  have odd := P.spine_odd
  exact ⟨(P.spineLength+3)/2,by omega⟩

private def rimWideVal (i : Nat) : Nat := if i=0 then 0 else i+2

theorem wide_degree_even : Even (Nat.card {v // P.onFace P.longSide v}) := by
  have large := P.perimeter_large
  have kl (i : Fin (P.perimeter-2)) : rimWideVal i.val < P.perimeter := by
    unfold rimWideVal
    have := i.isLt
    split <;> omega
  have chosen (i : Fin (P.perimeter-2)) : rimWideVal i.val=0 ∨ 3≤rimWideVal i.val := by
    unfold rimWideVal
    split <;> omega
  let rimMap : Fin (P.perimeter-2) ≃ {i : Fin P.perimeter // i.val = 0 ∨ 3 ≤ i.val} :=
    Equiv.ofBijective (fun i => ⟨⟨rimWideVal i.val,kl i⟩,chosen i⟩) (by
      constructor
      · intro i j e
        have same : rimWideVal i.val = rimWideVal j.val :=
          congrArg (fun x : {k : Fin P.perimeter // k.val = 0 ∨ 3 ≤ k.val} => x.1.val) e
        apply Fin.ext
        unfold rimWideVal at same
        split at same <;> split at same <;> omega
      · rintro ⟨i,zero|hi⟩
        · refine ⟨⟨0,by omega⟩,Subtype.ext (Fin.ext ?_)⟩
          exact zero.symm
        · have il := i.isLt
          refine ⟨⟨i.val-2,by omega⟩,Subtype.ext (Fin.ext ?_)⟩
          change rimWideVal (i.val-2) = i.val
          simp [rimWideVal,show i.val-2≠0 by omega]
          omega)
  let parts : {v // P.onFace P.longSide v} ≃
      ({i : Fin P.perimeter // i.val = 0 ∨ 3 ≤ i.val} ⊕
        ({k : Fin (P.spineLength-1) // True} ⊕
          {k : Fin P.faces × Fin (P.earLength-1) // True})) :=
    Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _) Equiv.subtypeSum)
  rw [Nat.card_congr parts,Nat.card_sum,Nat.card_sum,← Nat.card_congr rimMap]
  rw [Nat.card_subtype_true,Nat.card_subtype_true]
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin,Fintype.card_prod]
  have le : 2 ≤ P.perimeter := by omega
  have spine := P.spine_odd
  have rim := P.perimeter_even
  have ear := P.ear_odd
  have mul := Nat.mul_add P.faces ((P.earLength-1)/2) ((P.earLength-1)/2)
  have halve : (P.earLength-1)/2 + (P.earLength-1)/2 = P.earLength-1 := by omega
  rw [halve] at mul
  exact ⟨(P.perimeter-2)/2 + (P.spineLength-1)/2 + P.faces*((P.earLength-1)/2),by omega⟩

theorem even_interior (v : P.ExpandedVertex) (interior : v ∉ P.rimExpanded.vertices) :
    Even (Nat.card {w // P.expanded.Adj v w}) := by
  rcases v with x | (b | j)
  · have oldInterior : x ∉ P.outer.vertices := by
      rintro ⟨i,rfl⟩
      exact interior ⟨i,rfl⟩
    change Even (Nat.card {w // P.expanded.Adj (P.old x) w})
    rw [P.expanded_old_degree x oldInterior]
    exact ⟨Nat.card {w // P.graph.Adj x w},by omega⟩
  · cases b
    · change Even (Nat.card {w // P.expanded.Adj (P.center P.shortSide) w})
      rw [P.expanded_center_degree]
      exact P.small_degree_even
    · change Even (Nat.card {w // P.expanded.Adj (P.center P.longSide) w})
      rw [P.expanded_center_degree]
      exact P.wide_degree_even
  · change Even (Nat.card {w // P.expanded.Adj (P.center (P.earFace j)) w})
    rw [P.expanded_center_degree]
    exact P.ear_degree_even j

end EarStrip.Parameters
end NearEuler
