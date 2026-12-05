import NearEuler.EarStrip
import NearEuler.CycleFacts

namespace NearEuler.EarStrip.Parameters

variable (P : Parameters)

theorem spine_at_eq_inner (i : Fin (P.spineLength+1)) (k : Fin (P.spineLength-1)) :
    P.spineAt i = P.onSpine k ↔ i.val = k.val+1 := by
  have kt := k.isLt
  have inner : P.spineAt ⟨k.val+1, by omega⟩ = P.onSpine k := by
    rw [P.spine_at_inner _ (by change 0 < k.val+1; omega)
      (by change k.val+1<P.spineLength; omega)]
    rfl
  constructor
  · intro e
    exact congrArg Fin.val (P.spineAt_injective (e.trans inner.symm))
  · intro e
    exact (congrArg P.spineAt (Fin.ext e)).trans inner

theorem ear_at_eq_inner (j k : Fin P.faces) (i : Fin (P.earLength+1))
    (q : Fin (P.earLength-1)) :
    P.earAt j i = P.onEar k q ↔ j = k ∧ i.val = q.val+1 := by
  have qt := q.isLt
  by_cases h0 : i.val = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
    obtain ⟨s, hs⟩ := P.attach_on_spine j
    rw [hi, P.ear_at_zero, hs]
    simp [onSpine, onEar]
  · by_cases hN : i.val = P.earLength
    · have hi : i = ⟨P.earLength, by omega⟩ := Fin.ext hN
      obtain ⟨s, hs⟩ := P.depart_on_spine j
      rw [hi, P.ear_at_end, hs]
      simp only [onSpine, onEar, Sum.inr.injEq, reduceCtorEq, false_iff]
      omega
    · have hi := i.isLt
      rw [P.ear_at_inner _ _ (by omega) (by omega)]
      simp only [onEar, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
      omega

theorem spine_at_ne_ear (i : Fin (P.spineLength+1)) (j : Fin P.faces)
    (k : Fin (P.earLength-1)) : P.spineAt i ≠ P.onEar j k := by
  unfold spineAt
  split
  · simp [start, rim, onEar]
  · split
    · simp [finish, rim, onEar]
    · simp [onSpine, onEar]

theorem ear_at_ne_rim (j : Fin P.faces) (i : Fin (P.earLength+1))
    (k : Fin P.perimeter) : P.earAt j i ≠ P.rim k := by
  unfold earAt
  split
  · obtain ⟨s, hs⟩ := P.attach_on_spine j
    rw [hs]
    simp [onSpine, rim]
  · split
    · obtain ⟨s, hs⟩ := P.depart_on_spine j
      rw [hs]
      simp [onSpine, rim]
    · simp [onEar, rim]

theorem spine_at_rim_index (i : Fin (P.spineLength+1)) (k : Fin P.perimeter)
    (eq : P.spineAt i = P.rim k) : i.val = 0 ∨ i.val = P.spineLength := by
  by_contra! h
  have hi := i.isLt
  rw [P.spine_at_inner _ (by omega) (by omega)] at eq
  simp [onSpine, rim] at eq

theorem ear_neighbors (j : Fin P.faces) (i : Fin (P.earLength+1))
    (pos : 0 < i.val) (lt : i.val < P.earLength) {v : P.Vertex}
    (adj : P.graph.Adj (P.earAt j i) v) :
    v = P.earAt j ⟨i.val-1, by omega⟩ ∨
    v = P.earAt j ⟨i.val+1, by omega⟩ := by
  rcases adj with ⟨q, h | h⟩ | ⟨a,b,step,ha,hb⟩ | ⟨k,a,b,step,ha,hb⟩
  · exact (P.ear_at_ne_rim j i q h.1).elim
  · exact (P.ear_at_ne_rim j i (next q) h.2).elim
  · rw [P.ear_at_inner j i pos lt] at ha
    exact (P.spine_at_ne_ear a j _ ha.symm).elim
  · have same : k = j ∧ a.val = i.val := by
      rw [P.ear_at_inner j i pos lt] at ha
      have data := (P.ear_at_eq_inner k j a _).mp ha.symm
      exact ⟨data.1, by have := data.2; change a.val = (i.val - 1) + 1 at this; omega⟩
    obtain ⟨hkj,sa⟩ := same
    subst k
    rcases step with s | s
    · right
      exact hb.trans (congrArg (P.earAt j) (Fin.ext (by change b.val = i.val + 1; omega)))
    · left
      exact hb.trans (congrArg (P.earAt j) (Fin.ext (by change b.val = i.val - 1; omega)))

theorem spine_neighbors_without_ears (i : Fin (P.spineLength+1))
    (pos : 0 < i.val) (lt : i.val < P.spineLength) {v : P.Vertex}
    (adj : P.graph.Adj (P.spineAt i) v)
    (without : ∀ j k, v ≠ P.onEar j k) :
    v = P.spineAt ⟨i.val-1, by omega⟩ ∨
    v = P.spineAt ⟨i.val+1, by omega⟩ := by
  rcases adj with ⟨q, h | h⟩ | ⟨a,b,step,ha,hb⟩ | ⟨j,a,b,step,ha,hb⟩
  · rcases P.spine_at_rim_index i q h.1 with hi | hi <;> omega
  · rcases P.spine_at_rim_index i (next q) h.2 with hi | hi <;> omega
  · have eq : a = i := P.spineAt_injective ha.symm
    subst a
    rcases step with s | s
    · right
      exact hb.trans (congrArg P.spineAt (Fin.ext (by change b.val = i.val + 1; omega)))
    · left
      exact hb.trans (congrArg P.spineAt (Fin.ext (by change b.val = i.val - 1; omega)))
  · have al : a.val = 0 ∨ a.val = P.earLength := by
      by_contra! h
      have hi := a.isLt
      rw [P.ear_at_inner j a (by omega) (by omega)] at ha
      exact P.spine_at_ne_ear i j _ ha
    have bl : b.val = 0 ∨ b.val = P.earLength := by
      by_contra! h
      have hi := b.isLt
      rw [P.ear_at_inner j b (by omega) (by omega)] at hb
      exact without j _ hb
    have large : 1 < P.earLength := by unfold earLength; omega
    rcases al with al | al <;> rcases bl with bl | bl <;>
      rcases step with s | s <;> omega

theorem rim_neighbors_without_paths (i : Fin P.perimeter) {v : P.Vertex}
    (adj : P.graph.Adj (P.rim i) v) (vRim : ∃ k, v = P.rim k) :
    v = P.rim (previous i) ∨ v = P.rim (next i) := by
  rcases adj with ⟨q, h | h⟩ | ⟨a,b,step,ha,hb⟩ | ⟨j,a,b,step,ha,hb⟩
  · right
    have eq : i = q := Sum.inl.inj h.1
    simpa [eq] using h.2
  · left
    have eq : i = next q := Sum.inl.inj h.2
    simpa [eq, previous_next] using h.1
  · obtain ⟨k, hk⟩ := vRim
    have al := P.spine_at_rim_index a i ha.symm
    have bl := P.spine_at_rim_index b k (hb.symm.trans hk)
    have large : 1 < P.spineLength := by unfold spineLength span; omega
    rcases al with al | al <;> rcases bl with bl | bl <;>
      rcases step with s | s <;> omega
  · exact (P.ear_at_ne_rim j a i ha.symm).elim

/-- A short simple cycle of the skeleton encloses the same cyclic vertex set
as the prescribed outer boundary. -/
theorem short_cycle {n : Nat} (C : Boundary P.graph n) (large : 3 ≤ n)
    (short : n ≤ P.threshold) : C.vertices = P.outer.vertices := by
  classical
  have noEar (j : Fin P.faces) (q : Fin (P.earLength-1)) :
      P.onEar j q ∉ C.vertices := by
    intro present
    let Has (k : Nat) : Prop :=
      ∃ hk : k ≤ P.earLength, P.earAt j ⟨k, by omega⟩ ∈ C.vertices
    have restore (k : Nat) (hk : k ≤ P.earLength) :
        Has k ↔ P.earAt j ⟨k, by omega⟩ ∈ C.vertices := by
      exact ⟨fun h => h.2, fun h => ⟨hk,h⟩⟩
    have step (k : Nat) (pos : 0 < k) (lt : k < P.earLength) (h : Has k) :
        Has (k-1) ∧ Has (k+1) := by
      have mem := (restore k (by omega)).mp h
      have all := C.forces_two_neighbors large mem
        (fun v _ adj => P.ear_neighbors j ⟨k, by omega⟩ pos lt adj)
      exact ⟨(restore _ (by omega)).mpr all.1, (restore _ (by omega)).mpr all.2⟩
    have qt := q.isLt
    have sample : ∃ k, 0 < k ∧ k < P.earLength ∧ Has k := by
      refine ⟨q.val+1, by omega, by omega, (restore _ (by omega)).mpr ?_⟩
      exact (P.ear_at_eq_inner j j ⟨q.val+1, by omega⟩ q).mpr ⟨rfl,rfl⟩ ▸ present
    have all := interval_covered Has step sample
    have injective : Function.Injective (P.onEar j) := by
      intro a b e
      exact (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))).2
    have enough := C.card_le_if_embeds_into_cycle (P.onEar j) injective (fun k => by
      have kt := k.isLt
      have mem := (restore (k.val+1) (by omega)).mp (all _ (by omega))
      exact (P.ear_at_eq_inner j j ⟨k.val+1, by omega⟩ k).mpr ⟨rfl,rfl⟩ ▸ mem)
    have long := P.ear_long
    simp only [Fintype.card_fin] at enough
    omega
  have noSpine (q : Fin (P.spineLength-1)) : P.onSpine q ∉ C.vertices := by
    intro present
    let Has (k : Nat) : Prop :=
      ∃ hk : k ≤ P.spineLength, P.spineAt ⟨k, by omega⟩ ∈ C.vertices
    have restore (k : Nat) (hk : k ≤ P.spineLength) :
        Has k ↔ P.spineAt ⟨k, by omega⟩ ∈ C.vertices := by
      exact ⟨fun h => h.2, fun h => ⟨hk,h⟩⟩
    have step (k : Nat) (pos : 0 < k) (lt : k < P.spineLength) (h : Has k) :
        Has (k-1) ∧ Has (k+1) := by
      have mem := (restore k (by omega)).mp h
      have all := C.forces_two_neighbors large mem
        (fun v hv adj => P.spine_neighbors_without_ears ⟨k, by omega⟩ pos lt adj
          (fun j i e => noEar j i (e ▸ hv)))
      exact ⟨(restore _ (by omega)).mpr all.1, (restore _ (by omega)).mpr all.2⟩
    have qt := q.isLt
    have sample : ∃ k, 0 < k ∧ k < P.spineLength ∧ Has k := by
      refine ⟨q.val+1, by omega, by omega, (restore _ (by omega)).mpr ?_⟩
      exact (P.spine_at_eq_inner ⟨q.val+1, by omega⟩ q).mpr rfl ▸ present
    have all := interval_covered Has step sample
    have injective : Function.Injective P.onSpine := fun _ _ e =>
      Sum.inl.inj (Sum.inr.inj e)
    have enough := C.card_le_if_embeds_into_cycle P.onSpine injective (fun k => by
      have kt := k.isLt
      have mem := (restore (k.val+1) (by omega)).mp (all _ (by omega))
      exact (P.spine_at_eq_inner ⟨k.val+1, by omega⟩ k).mpr rfl ▸ mem)
    have long := P.spine_long
    simp only [Fintype.card_fin] at enough
    omega
  have onlyRim : ∀ v ∈ C.vertices, ∃ i, v = P.rim i := by
    intro v mem
    rcases v with i | (q | ⟨j,q⟩)
    · exact ⟨i,rfl⟩
    · exact (noSpine q mem).elim
    · exact (noEar j q mem).elim
  have closure (i : Fin P.perimeter) (mem : P.rim i ∈ C.vertices) :
      P.rim (previous i) ∈ C.vertices ∧ P.rim (next i) ∈ C.vertices :=
    C.forces_two_neighbors large mem
      (fun v hv adj => P.rim_neighbors_without_paths i adj (onlyRim v hv))
  have sample : ∃ k : Nat, ∃ hk : k < P.perimeter, P.rim ⟨k,hk⟩ ∈ C.vertices := by
    let i : Fin n := ⟨0,by omega⟩
    obtain ⟨j,eq⟩ := onlyRim (C.label i) ⟨i,rfl⟩
    exact ⟨j.val,j.isLt,i,eq⟩
  let least := Nat.find sample
  obtain ⟨hk,hMem⟩ := Nat.find_spec sample
  have h0 : least = 0 := by
    by_contra hn
    have prev := (closure ⟨least,hk⟩ hMem).1
    have bound : least-1 < P.perimeter := by omega
    have mem : P.rim ⟨least-1,bound⟩ ∈ C.vertices := by
      simpa [previous, hn] using prev
    have minimal : least ≤ least-1 := Nat.find_min' sample ⟨bound,mem⟩
    omega
  have all : ∀ k (bound : k < P.perimeter), P.rim ⟨k,bound⟩ ∈ C.vertices := by
    intro k
    induction k with
    | zero =>
      intro bound
      exact (show (⟨least,hk⟩ : Fin P.perimeter) = ⟨0,bound⟩ from Fin.ext h0) ▸ hMem
    | succ k ih =>
      intro bound
      have successor := (closure ⟨k,by omega⟩ (ih (by omega))).2
      simpa [next, Nat.mod_eq_of_lt bound] using successor
  ext v
  constructor
  · intro mem
    obtain ⟨i,e⟩ := onlyRim v mem
    exact ⟨i,e.symm⟩
  · rintro ⟨i,rfl⟩
    exact all i.val i.isLt

end NearEuler.EarStrip.Parameters
