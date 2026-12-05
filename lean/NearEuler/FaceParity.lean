import NearEuler.FanHue
import NearEuler.PolygonBoundary

namespace NearEuler.SphericalPolygonMap

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
  {G : SimpleGraph V} (M : SphericalPolygonMap G E F)

theorem polygon_support_iff (f : F) (v : V) :
    v ∈ (M.polygon f).support ↔ M.onFace f v := by
  constructor
  · rintro ⟨w,e,_,u,_,lab⟩
    exact M.edge_onFace f e v u lab
  · intro on
    obtain ⟨e,_,_,find⟩ := (M.face_incidence f v).mp on
    have belongs := (find e).mpr (Or.inl rfl)
    rcases belongs.1 with eq|eq
    · exact ⟨M.target e,eq.symm ▸ M.polygon_fromLabel belongs.2⟩
    · exact ⟨M.source e,eq.symm ▸ (M.polygon_fromLabel belongs.2).symm⟩

private theorem two_distinct : ∀ a b : Fin 2,
    a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide +kernel

private theorem two_cases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide +kernel

theorem even_face_size (f : F) (bipartite : G.IsBipartite) :
    Even ({v | M.onFace f v} : Set V).ncard := by
  classical
  obtain ⟨b⟩ := bipartite
  let A := (Finset.univ : Finset V).filter (fun v => M.onFace f v ∧ b v = 0)
  let B := (Finset.univ : Finset V).filter (fun v => M.onFace f v ∧ b v = 1)
  let P := M.polygon f
  have inA {v : V} : v ∈ A ↔ M.onFace f v ∧ b v = 0 := by simp [A]
  have inB {v : V} : v ∈ B ↔ M.onFace f v ∧ b v = 1 := by simp [B]
  have disj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v ha hb
    exact (by decide : (0 : Fin 2) ≠ 1) ((inA.mp ha).2.symm.trans (inB.mp hb).2)
  have bip : P.IsBipartiteWith (A : Set V) (B : Set V) := by
    refine ⟨by simpa using disj,?_⟩
    intro u v edge
    have hu := (M.polygon_support_iff f u).mp ⟨v,edge⟩
    have hv := (M.polygon_support_iff f v).mp ⟨u,edge.symm⟩
    rcases two_distinct (b u) (b v) (b.valid (M.polygon_le f edge)) with h|h
    · exact Or.inl ⟨inA.mpr ⟨hu,h.1⟩,inB.mpr ⟨hv,h.2⟩⟩
    · exact Or.inr ⟨inB.mpr ⟨hu,h.1⟩,inA.mpr ⟨hv,h.2⟩⟩
  have degree (v : V) (on : M.onFace f v) : P.degree v = 2 := by
    rw [← P.card_neighborSet_eq_degree]
    have h := M.polygon_cycles f ((M.polygon_support_iff f v).mpr on)
    simpa only [P,Set.ncard_eq_toFinset_card',Set.toFinset_card] using h
  have sumA : (∑ v ∈ A, P.degree v) = 2 * A.card := by
    calc
      _ = ∑ v ∈ A, (2 : ℕ) := Finset.sum_congr rfl fun v hv => degree v (inA.mp hv).1
      _ = _ := by simp [Nat.mul_comm]
  have sumB : (∑ v ∈ B, P.degree v) = 2 * B.card := by
    calc
      _ = ∑ v ∈ B, (2 : ℕ) := Finset.sum_congr rfl fun v hv => degree v (inB.mp hv).1
      _ = _ := by simp [Nat.mul_comm]
  have count := SimpleGraph.isBipartiteWith_sum_degrees_eq (s := A) (t := B) bip
  rw [sumA,sumB] at count
  have all : ({v | M.onFace f v} : Set V) = (↑(A ∪ B) : Set V) := by
    ext v
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_union,inA,inB]
    have both := two_cases (b v)
    tauto
  rw [all,Set.ncard_coe_finset,Finset.card_union_of_disjoint disj]
  exact ⟨A.card,by omega⟩

end NearEuler.SphericalPolygonMap
