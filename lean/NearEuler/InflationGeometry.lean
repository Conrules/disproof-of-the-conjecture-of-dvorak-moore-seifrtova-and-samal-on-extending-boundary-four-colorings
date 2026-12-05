import NearEuler.EdgeInflation
import NearEuler.Separation

namespace NearEuler.EdgeInflation

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F] {H : SimpleGraph V}
variable (M : SphericalPolygonMap H E F) (extra : E → ℕ)

theorem adj_old {u v : V} :
    (graph M extra).Adj (.inl u) (.inl v) ↔ ∃ e, extra e = 0 ∧
      ((u = M.source e ∧ v = M.target e) ∨ (u = M.target e ∧ v = M.source e)) := by
  constructor
  · rintro ⟨ne,a,(a₁|a₁),(a₂|a₂)⟩
    · exact (ne (a₁.trans a₂.symm)).elim
    · have h₁ := (old_source_edge M extra a u).mp a₁.symm
      have h₂ := (old_target_edge M extra a v).mp a₂.symm
      exact ⟨a.1,h₂.1.symm.trans h₁.1,Or.inl ⟨h₁.2.symm,h₂.2.symm⟩⟩
    · have h₁ := (old_target_edge M extra a u).mp a₁.symm
      have h₂ := (old_source_edge M extra a v).mp a₂.symm
      exact ⟨a.1,h₁.1.symm.trans h₂.1,Or.inr ⟨h₁.2.symm,h₂.2.symm⟩⟩
    · exact (ne (a₁.trans a₂.symm)).elim
  · rintro ⟨e,none,ends|ends⟩
    · obtain ⟨rfl,rfl⟩ := ends
      have q := edge_adj M extra (initial extra e)
      have last : target M extra (initial extra e) = .inl (M.target e) :=
        (old_target_edge M extra _ _).mpr ⟨none.symm,rfl⟩
      exact last ▸ q
    · obtain ⟨rfl,rfl⟩ := ends
      have q := edge_adj M extra (initial extra e)
      have last : target M extra (initial extra e) = .inl (M.target e) :=
        (old_target_edge M extra _ _).mpr ⟨none.symm,rfl⟩
      exact last ▸ q.symm

theorem internal_neighbors (e : E) (i : Fin (extra e)) {v : Vertex (V := V) extra}
    (adj : (graph M extra).Adj (.inr ⟨e,i⟩) v) :
    v = pathAt M extra e i.castSucc.castSucc ∨ v = pathAt M extra e i.succ.succ := by
  obtain ⟨ne,a,hit,other⟩ := adj
  rcases (incident_internal M extra a e i).mp hit with eq|eq
  · subst a
    rcases other with same|same
    · exact Or.inl same
    · have eq : target M extra (before extra e i) = .inr ⟨e,i⟩ :=
        (pathAt_eq_internal M extra e e _ i).mpr ⟨rfl,rfl⟩
      exact (ne (same.trans eq).symm).elim
  · subst a
    rcases other with same|same
    · have eq : source M extra (after extra e i) = .inr ⟨e,i⟩ :=
        (pathAt_eq_internal M extra e e _ i).mpr ⟨rfl,rfl⟩
      exact (ne (same.trans eq).symm).elim
    · exact Or.inr same

theorem whole_cycle_path {n : ℕ} (C : Boundary (graph M extra) n) (large : 3 ≤ n)
    (e : E) (i : Fin (extra e)) (hit : Sum.inr ⟨e,i⟩ ∈ C.vertices) :
    ∀ k : Fin (extra e+2), pathAt M extra e k ∈ C.vertices := by
  let inhabits (k : ℕ) := ∃ j : Fin (extra e + 2), j.val = k ∧ pathAt M extra e j ∈ C.vertices
  have step (k : ℕ) (pos : 0 < k) (lt : k < extra e + 1) (known : inhabits k) :
      inhabits (k-1) ∧ inhabits (k+1) := by
    obtain ⟨j,hj,mem⟩ := known
    let interior : Fin (extra e) := ⟨k-1,by omega⟩
    have name : pathAt M extra e j = .inr ⟨e,interior⟩ :=
      (pathAt_eq_internal M extra e e j interior).mpr ⟨rfl,by change j.val = (k-1)+1; omega⟩
    have pair := C.forces_two_neighbors large (name ▸ mem) (fun _ _ adj =>
      internal_neighbors M extra e interior adj)
    exact ⟨⟨interior.castSucc.castSucc,rfl,pair.1⟩,
      ⟨interior.succ.succ,by change (k-1)+1+1 = k+1; omega,pair.2⟩⟩
  have seed : inhabits (i.val+1) := by
    refine ⟨i.succ.castSucc,rfl,?_⟩
    rw [(pathAt_eq_internal M extra e e _ i).mpr ⟨rfl,rfl⟩]
    exact hit
  intro k
  obtain ⟨j,eq,h⟩ := interval_covered inhabits step
    ⟨i.val+1,by omega,by have := i.isLt; omega,seed⟩ k.val
    (by have := k.isLt; omega)
  exact (Fin.ext eq : j = k) ▸ h

theorem inflated_order_le_cycle {n : ℕ} (C : Boundary (graph M extra) n) (large : 3 ≤ n)
    (e : E) (i : Fin (extra e)) (hit : Sum.inr ⟨e,i⟩ ∈ C.vertices) :
    extra e + 2 ≤ n := by
  simpa using C.card_le_if_embeds_into_cycle (pathAt M extra e) (pathAt_injective M extra e)
    (whole_cycle_path M extra C large e i hit)

private def par (c : V → ℕ) : Vertex (V := V) extra → ℕ
  | .inl v => c v % 2
  | .inr ⟨e,i⟩ => (c (M.source e) + i.val + 1) % 2

private theorem par_path (c : V → ℕ)
    (endParity : ∀ e, c (M.target e) % 2 = (c (M.source e) + extra e + 1) % 2)
    (e : E) (i : Fin (extra e+2)) :
    par M extra c (pathAt M extra e i) = (c (M.source e) + i.val) % 2 := by
  have bound := i.isLt
  by_cases h : i.val = 0
  · simp [pathAt,h,par]
  · by_cases inside : i.val ≤ extra e
    · rw [pathAt_internal M extra e i (by omega) inside]
      simp only [par]
      congr 1
      omega
    · have eq : i = Fin.last (extra e+1) := Fin.ext (by simp; omega)
      subst i
      simpa [par,pathAt_last,Nat.add_assoc] using endParity e

theorem bipartite_of_parity (c : V → ℕ)
    (endParity : ∀ e, c (M.target e) % 2 = (c (M.source e) + extra e + 1) % 2) :
    (graph M extra).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨par M extra c v,?_⟩) ?_⟩
  · rcases v with v|⟨e,i⟩ <;> exact Nat.mod_lt _ (by decide)
  · intro u v adj
    obtain ⟨ne,⟨e,i⟩,a,b⟩ := adj
    rcases a with rfl|rfl <;> rcases b with rfl|rfl
    · exact (ne rfl).elim
    · intro eq
      have h := congrArg Fin.val eq
      change par M extra c (pathAt M extra e i.castSucc) =
        par M extra c (pathAt M extra e i.succ) at h
      rw [par_path M extra c endParity,par_path M extra c endParity] at h
      change (c (M.source e) + i.val) % 2 = (c (M.source e) + (i.val+1)) % 2 at h
      omega
    · intro eq
      have h := congrArg Fin.val eq
      change par M extra c (pathAt M extra e i.succ) =
        par M extra c (pathAt M extra e i.castSucc) at h
      rw [par_path M extra c endParity,par_path M extra c endParity] at h
      change (c (M.source e) + (i.val+1)) % 2 = (c (M.source e) + i.val) % 2 at h
      omega
    · exact (ne rfl).elim

def interpolate (s t i : ℕ) : ℕ := if s ≤ t then min (s+i) t else max (s-i) t

def profile (h : V → ℕ) : Vertex (V := V) extra → ℕ
  | .inl v => h v
  | .inr ⟨e,i⟩ => interpolate (h (M.source e)) (h (M.target e)) (i.val+1)

private theorem profile_path (h : V → ℕ)
    (length : ∀ e, h (M.source e) ≤ h (M.target e) + extra e + 1 ∧
      h (M.target e) ≤ h (M.source e) + extra e + 1) (e : E) (i : Fin (extra e+2)) :
    profile M extra h (pathAt M extra e i) = interpolate (h (M.source e)) (h (M.target e)) i.val := by
  have bound := i.isLt
  by_cases zero : i.val = 0
  · simp only [pathAt,zero,dif_pos,profile,interpolate,Nat.add_zero,Nat.sub_zero]
    split <;> omega
  · by_cases inside : i.val ≤ extra e
    · rw [pathAt_internal M extra e i (by omega) inside]
      simp only [profile]
      congr 1
      omega
    · have eq : i = Fin.last (extra e+1) := Fin.ext (by simp; omega)
      subst i
      rw [pathAt_last]
      simp only [profile,interpolate,Fin.val_last]
      obtain ⟨a,b⟩ := length e
      split <;> omega

private theorem interpolation_step (s t i : ℕ) :
    interpolate s t i ≤ interpolate s t (i+1) + 1 ∧
      interpolate s t (i+1) ≤ interpolate s t i + 1 := by
  unfold interpolate
  split <;> omega

theorem profile_adj (h : V → ℕ)
    (length : ∀ e, h (M.source e) ≤ h (M.target e) + extra e + 1 ∧
      h (M.target e) ≤ h (M.source e) + extra e + 1)
    {u v : Vertex (V := V) extra} (adj : (graph M extra).Adj u v) :
    profile M extra h v ≤ profile M extra h u + 1 := by
  obtain ⟨ne,⟨e,i⟩,a,b⟩ := adj
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · exact (ne rfl).elim
  · change profile M extra h (pathAt M extra e i.succ) ≤ profile M extra h (pathAt M extra e i.castSucc) + 1
    rw [profile_path M extra h length,profile_path M extra h length]
    exact (interpolation_step _ _ i.val).2
  · change profile M extra h (pathAt M extra e i.castSucc) ≤ profile M extra h (pathAt M extra e i.succ) + 1
    rw [profile_path M extra h length,profile_path M extra h length]
    exact (interpolation_step _ _ i.val).1
  · exact (ne rfl).elim

theorem profile_walk (h : V → ℕ)
    (length : ∀ e, h (M.source e) ≤ h (M.target e) + extra e + 1 ∧
      h (M.target e) ≤ h (M.source e) + extra e + 1)
    {u v : Vertex (V := V) extra} (w : (graph M extra).Walk u v) :
    profile M extra h v ≤ profile M extra h u + w.length := by
  induction w with
  | nil => simp
  | cons edge tail ih =>
    have hAdj := profile_adj M extra h length edge
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem across_long (blocked : List (Sym2 (Vertex (V := V) extra))) (e : E)
    (length : blocked.length < extra e+1) :
    ((map M extra).dualAway blocked).Reachable (M.firstFace e) (M.secondFace e) := by
  obtain ⟨i,openEdge⟩ := omitted_edge (map M extra).edgeLabel (map M extra).edgeLabel_inj
    (fun i => ⟨e,i⟩) (fun _ _ eq => (Sigma.mk.inj_iff.mp eq).2 |> eq_of_heq)
    blocked length
  exact (map M extra).across_edge openEdge

end NearEuler.EdgeInflation

#print axioms NearEuler.EdgeInflation.whole_cycle_path
#print axioms NearEuler.EdgeInflation.bipartite_of_parity
#print axioms NearEuler.EdgeInflation.profile_walk
#print axioms NearEuler.EdgeInflation.across_long
