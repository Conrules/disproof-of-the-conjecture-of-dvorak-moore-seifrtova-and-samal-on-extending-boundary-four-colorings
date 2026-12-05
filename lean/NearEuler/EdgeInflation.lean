import NearEuler.PolygonBoundary
import Mathlib.Data.Fintype.Sigma

namespace NearEuler

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F] {H : SimpleGraph V}

/-! Subdivide edge `e` by inserting `extra e` vertices, keeping the faces. -/
namespace EdgeInflation

variable (M : SphericalPolygonMap H E F) (extra : E → ℕ)

abbrev Vertex := V ⊕ (Σ e : E, Fin (extra e))
abbrev Edge := Σ e : E, Fin (extra e + 1)

def pathAt (e : E) (i : Fin (extra e + 2)) : Vertex (V := V) extra :=
  if _zero : i.val = 0 then .inl (M.source e) else
  if h : i.val ≤ extra e then .inr ⟨e, ⟨i.val - 1, by omega⟩⟩ else .inl (M.target e)

theorem pathAt_zero (e : E) : pathAt M extra e 0 = .inl (M.source e) := by
  simp [pathAt]

theorem pathAt_last (e : E) : pathAt M extra e (Fin.last (extra e + 1)) = .inl (M.target e) := by
  have h : ¬ extra e + 1 ≤ extra e := by omega
  simp [pathAt, h]

theorem pathAt_internal (e : E) (i : Fin (extra e + 2)) (h₀ : 0 < i.val) (h₁ : i.val ≤ extra e) :
    pathAt M extra e i = .inr ⟨e, ⟨i.val - 1, by omega⟩⟩ := by
  simp [pathAt, h₀.ne', h₁]

theorem pathAt_eq_old (e : E) (i : Fin (extra e + 2)) (v : V) :
    pathAt M extra e i = .inl v ↔
      (i.val = 0 ∧ M.source e = v) ∨ (i.val = extra e + 1 ∧ M.target e = v) := by
  have bound := i.isLt
  by_cases zero : i.val = 0
  · simp [pathAt, zero]
  · by_cases small : i.val ≤ extra e
    · simp [pathAt, zero, small, show i.val ≠ extra e + 1 by omega]
    · simp [pathAt, show i.val = extra e + 1 by omega]

theorem pathAt_injective (e : E) : Function.Injective (pathAt M extra e) := by
  intro i j same
  by_cases iInside : 0 < i.val ∧ i.val ≤ extra e
  · rw [pathAt_internal M extra e i iInside.1 iInside.2] at same
    by_cases jInside : 0 < j.val ∧ j.val ≤ extra e
    · rw [pathAt_internal M extra e j jInside.1 jInside.2] at same
      have eq := congrArg (fun a : Σ e, Fin (extra e) => a.2.val) (Sum.inr.inj same)
      change i.val - 1 = j.val - 1 at eq
      exact Fin.ext (by omega)
    · have atEnd : j = 0 ∨ j = Fin.last (extra e + 1) := by
        have bound := j.isLt
        by_cases jZero : j.val = 0
        · exact Or.inl (Fin.ext jZero)
        · exact Or.inr (Fin.ext (by simp; omega))
      rcases atEnd with rfl | rfl
      · rw [pathAt_zero] at same
        cases same
      · rw [pathAt_last] at same
        cases same
  · have atEnd : i = 0 ∨ i = Fin.last (extra e + 1) := by
      have bound := i.isLt
      by_cases iZero : i.val = 0
      · exact Or.inl (Fin.ext iZero)
      · exact Or.inr (Fin.ext (by simp; omega))
    rcases atEnd with rfl | rfl
    · rw [pathAt_zero] at same
      rcases (pathAt_eq_old M extra e j _).mp same.symm with h | h
      · exact (Fin.ext h.1).symm
      · exact False.elim (M.ends_distinct e h.2.symm)
    · rw [pathAt_last] at same
      rcases (pathAt_eq_old M extra e j _).mp same.symm with h | h
      · exact False.elim (M.ends_distinct e h.2)
      · exact (Fin.ext h.1).symm

def source (a : Edge extra) : Vertex (V := V) extra := pathAt M extra a.1 a.2.castSucc
def target (a : Edge extra) : Vertex (V := V) extra := pathAt M extra a.1 a.2.succ

theorem ends_distinct (a : Edge extra) : source M extra a ≠ target M extra a := by
  intro same
  have eq := congrArg Fin.val ((pathAt_injective M extra a.1) same)
  change a.2.val = a.2.val + 1 at eq
  omega

def Incident (a : Edge extra) (v : Vertex (V := V) extra) : Prop :=
  v = source M extra a ∨ v = target M extra a

def graph : SimpleGraph (Vertex (V := V) extra) where
  Adj u v := u ≠ v ∧ ∃ a, Incident M extra a u ∧ Incident M extra a v
  symm := ⟨fun _ _ ⟨ne, a, incidentU, incidentV⟩ => ⟨ne.symm, a, incidentV, incidentU⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem edge_adj (a : Edge extra) : (graph M extra).Adj (source M extra a) (target M extra a) :=
  ⟨ends_distinct M extra a, ⟨a, Or.inl rfl, Or.inr rfl⟩⟩

def before (e : E) (i : Fin (extra e)) : Edge extra := ⟨e, i.castSucc⟩
def after (e : E) (i : Fin (extra e)) : Edge extra := ⟨e, i.succ⟩

omit [Fintype E] in
theorem before_ne_after (e : E) (i : Fin (extra e)) : before extra e i ≠ after extra e i := by
  intro same
  have eq := congrArg (fun a : Edge extra => a.2.val) same
  change i.val = i.val + 1 at eq
  omega

theorem pathAt_eq_internal (e f : E) (i : Fin (extra e + 2)) (j : Fin (extra f)) :
    pathAt M extra e i = .inr ⟨f,j⟩ ↔ e = f ∧ i.val = j.val + 1 := by
  by_cases zero : i.val = 0
  · have eq : i = 0 := Fin.ext zero
    subst i
    simp [pathAt_zero]
  · by_cases small : i.val ≤ extra e
    · rw [pathAt_internal M extra e i (by omega) small]
      constructor
      · intro eq
        have es := Sum.inr.inj eq
        refine ⟨congrArg Sigma.fst es, ?_⟩
        have eqVal := congrArg (fun p : Σ q, Fin (extra q) => p.2.val) es
        simp only at eqVal
        omega
      · rintro ⟨rfl, val⟩
        simp [show i.val - 1 = j.val by omega]
    · have eq : i = Fin.last (extra e + 1) := Fin.ext (by have := i.isLt; simp; omega)
      subst i
      rw [pathAt_last]
      constructor
      · intro no
        cases no
      · rintro ⟨rfl, val⟩
        have := j.isLt
        simp at val
        omega

theorem incident_internal (a : Edge extra) (e : E) (i : Fin (extra e)) :
    Incident M extra a (.inr ⟨e,i⟩) ↔ a = before extra e i ∨ a = after extra e i := by
  rcases a with ⟨f,j⟩
  unfold Incident source target before after
  rw [eq_comm (a := (Sum.inr ⟨e,i⟩ : Vertex (V := V) extra)),
    eq_comm (a := (Sum.inr ⟨e,i⟩ : Vertex (V := V) extra)), pathAt_eq_internal, pathAt_eq_internal]
  constructor
  · rintro (⟨rfl, eq⟩ | ⟨rfl, eq⟩)
    · right
      congr
      exact Fin.ext eq
    · left
      congr
      apply Fin.ext
      change j.val + 1 = i.val + 1 at eq
      change j.val = i.val
      omega
  · rintro (eq | eq)
    · cases eq
      exact Or.inr ⟨rfl,rfl⟩
    · cases eq
      exact Or.inl ⟨rfl,rfl⟩

theorem old_source_edge (a : Edge extra) (v : V) :
    source M extra a = .inl v ↔ a.2.val = 0 ∧ M.source a.1 = v := by
  unfold source
  rw [pathAt_eq_old]
  have bound := a.2.isLt
  simp [show a.2.val ≠ extra a.1 + 1 by omega]

theorem old_target_edge (a : Edge extra) (v : V) :
    target M extra a = .inl v ↔ a.2.val = extra a.1 ∧ M.target a.1 = v := by
  unfold target
  rw [pathAt_eq_old]
  simp

theorem edges_unique (a b : Edge extra) (same :
    (source M extra a = source M extra b ∧ target M extra a = target M extra b) ∨
    (source M extra a = target M extra b ∧ target M extra a = source M extra b)) : a = b := by
  have carrier : a.1 = b.1 := by
    by_contra diff
    have bothOld {v : Vertex (V := V) extra} (ha : Incident M extra a v) (hb : Incident M extra b v) :
        ∃ w, v = .inl w := by
      rcases v with w | ⟨e,i⟩
      · exact ⟨w,rfl⟩
      · have aEq : a.1 = e := by
          rcases (incident_internal M extra a e i).mp ha with eq | eq <;>
            exact congrArg Sigma.fst eq
        have bEq : b.1 = e := by
          rcases (incident_internal M extra b e i).mp hb with eq | eq <;>
            exact congrArg Sigma.fst eq
        exact (diff (aEq.trans bEq.symm)).elim
    rcases same with ⟨first, second⟩ | ⟨first, second⟩
    · obtain ⟨u, hu⟩ := bothOld (Or.inl rfl) (Or.inl first)
      obtain ⟨v, hv⟩ := bothOld (Or.inr rfl) (Or.inr second)
      exact diff (M.edges_unique _ _ (Or.inl ⟨
        ((old_source_edge M extra a u).mp hu).2.trans
          ((old_source_edge M extra b u).mp (first.symm.trans hu)).2.symm,
        ((old_target_edge M extra a v).mp hv).2.trans
          ((old_target_edge M extra b v).mp (second.symm.trans hv)).2.symm⟩))
    · obtain ⟨u, hu⟩ := bothOld (Or.inl rfl) (Or.inr first)
      obtain ⟨v, hv⟩ := bothOld (Or.inr rfl) (Or.inl second)
      exact diff (M.edges_unique _ _ (Or.inr ⟨
        ((old_source_edge M extra a u).mp hu).2.trans
          ((old_target_edge M extra b u).mp (first.symm.trans hu)).2.symm,
        ((old_target_edge M extra a v).mp hv).2.trans
          ((old_source_edge M extra b v).mp (second.symm.trans hv)).2.symm⟩))
  rcases a with ⟨e,i⟩
  rcases b with ⟨f,j⟩
  change e = f at carrier
  subst f
  rcases same with ⟨first,_⟩ | ⟨first,second⟩
  · have eq := pathAt_injective M extra e first
    have value := congrArg Fin.val eq
    exact congrArg (Sigma.mk e) (Fin.ext value)
  · have one := congrArg Fin.val (pathAt_injective M extra e first)
    have two := congrArg Fin.val (pathAt_injective M extra e second)
    change i.val = j.val + 1 at one
    change i.val + 1 = j.val at two
    omega

def initial (e : E) : Edge extra := ⟨e, 0⟩
def terminal (e : E) : Edge extra := ⟨e, Fin.last (extra e)⟩

noncomputable def liftAt (v : V) (e : E) : Edge extra := by
  classical
  exact if v = M.source e then initial extra e else terminal extra e

@[simp] theorem liftAt_carrier (v : V) (e : E) : (liftAt M extra v e).1 = e := by
  classical
  simp only [liftAt]
  split <;> rfl

theorem liftAt_injective (v : V) : Function.Injective (liftAt M extra v) := by
  intro e f same
  simpa using congrArg Sigma.fst same

theorem incident_old (a : Edge extra) (v : V) :
    Incident M extra a (.inl v) ↔
      (v = M.source a.1 ∨ v = M.target a.1) ∧ a = liftAt M extra v a.1 := by
  classical
  rcases a with ⟨e,i⟩
  unfold Incident
  rw [eq_comm, old_source_edge, eq_comm (a := Sum.inl v), old_target_edge]
  simp only [liftAt]
  by_cases first : v = M.source e
  · rw [if_pos first]
    simp only [first, (M.ends_distinct e).symm, and_false, or_false, true_or, and_true, true_and, initial,
      Sigma.mk.inj_iff, heq_eq_eq, Fin.ext_iff, Fin.val_zero]
  · have notFirst : M.source e ≠ v := Ne.symm first
    rw [if_neg first]
    simp only [first, notFirst, and_false, false_or, terminal, Sigma.mk.inj_iff, heq_eq_eq,
      Fin.ext_iff, Fin.val_last, true_and]
    tauto

theorem incident_liftAt (v : V) (e : E) (old : v = M.source e ∨ v = M.target e) :
    Incident M extra (liftAt M extra v e) (.inl v) := by
  apply (incident_old M extra _ _).mpr
  simpa using old

def onFace (f : F) : Vertex (V := V) extra → Prop
  | .inl v => M.onFace f v
  | .inr ⟨e,_⟩ => M.faceEdge f e

theorem edge_onFace (f : F) (a : Edge extra) (v : Vertex (V := V) extra)
    (inc : Incident M extra a v) (side : M.faceEdge f a.1) : onFace M extra f v := by
  rcases v with v | ⟨e,i⟩
  · exact M.edge_onFace f a.1 v ((incident_old M extra a v).mp inc).1 side
  · rcases (incident_internal M extra a e i).mp inc with rfl | rfl <;> exact side

theorem face_incidence (f : F) (v : Vertex (V := V) extra) :
    onFace M extra f v ↔ ∃ a b : Edge extra, a ≠ b ∧ ∀ q,
      (Incident M extra q v ∧ M.faceEdge f q.1) ↔ q = a ∨ q = b := by
  refine ⟨fun on => ?_, ?_⟩
  · rcases v with v | ⟨e,i⟩
    · obtain ⟨a,b,ne,hits⟩ := (M.face_incidence f v).mp on
      have aOn := (hits a).mpr (Or.inl rfl)
      have bOn := (hits b).mpr (Or.inr rfl)
      refine ⟨liftAt M extra v a, liftAt M extra v b, fun eq => ne (liftAt_injective M extra v eq), fun q => ?_⟩
      constructor
      · rintro ⟨inc,side⟩
        obtain ⟨old,eq⟩ := (incident_old M extra q v).mp inc
        rcases (hits q.1).mp ⟨old,side⟩ with same | same
        · exact Or.inl (eq.trans (congrArg (liftAt M extra v) same))
        · exact Or.inr (eq.trans (congrArg (liftAt M extra v) same))
      · rintro (rfl | rfl)
        · exact ⟨incident_liftAt M extra v a aOn.1, by simpa using (show M.faceEdge f a from aOn.2)⟩
        · exact ⟨incident_liftAt M extra v b bOn.1, by simpa using (show M.faceEdge f b from bOn.2)⟩
    · refine ⟨before extra e i, after extra e i, before_ne_after extra e i, fun q => ?_⟩
      rw [incident_internal]
      constructor
      · exact And.left
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl,on⟩
        · exact ⟨Or.inr rfl,on⟩
  · rintro ⟨a,_,_,same⟩
    exact edge_onFace M extra f a v ((same a).mpr (Or.inl rfl)).1 ((same a).mpr (Or.inl rfl)).2

def faceAdj (f : F) (u v : Vertex (V := V) extra) : Prop :=
  ∃ a : Edge extra, u ≠ v ∧ Incident M extra a u ∧ Incident M extra a v ∧ M.faceEdge f a.1

theorem along_path {R : Vertex (V := V) extra → Vertex (V := V) extra → Prop} (e : E)
    (step : ∀ i : Fin (extra e + 1), R (source M extra ⟨e,i⟩) (target M extra ⟨e,i⟩))
    (i : Fin (extra e + 2)) : Relation.ReflTransGen R (.inl (M.source e)) (pathAt M extra e i) := by
  induction i using Fin.induction with
  | zero => rw [pathAt_zero]
  | succ i ih => exact ih.tail (step i)

theorem whole_path {R : Vertex (V := V) extra → Vertex (V := V) extra → Prop} (e : E)
    (step : ∀ i : Fin (extra e + 1), R (source M extra ⟨e,i⟩) (target M extra ⟨e,i⟩)) :
    Relation.ReflTransGen R (.inl (M.source e)) (.inl (M.target e)) := by
  simpa only [pathAt_last] using along_path M extra e step (Fin.last (extra e + 1))

theorem face_connected (f : F) {u v : Vertex (V := V) extra}
    (hu : onFace M extra f u) (hv : onFace M extra f v) :
    Relation.ReflTransGen (faceAdj M extra f) u v := by
  have reverse {u v} (p : Relation.ReflTransGen (faceAdj M extra f) u v) :
      Relation.ReflTransGen (faceAdj M extra f) v u := by
    induction p with
    | refl => exact .refl
    | tail _ edge ih =>
      obtain ⟨a,ne,h₁,h₂,side⟩ := edge
      exact ih.head ⟨a, ne.symm, h₂, h₁, side⟩
  have steps (e : E) (side : M.faceEdge f e) (i : Fin (extra e + 1)) :
      faceAdj M extra f (source M extra ⟨e,i⟩) (target M extra ⟨e,i⟩) :=
    ⟨_, ends_distinct M extra ⟨e,i⟩, Or.inl rfl, Or.inr rfl, side⟩
  have toOld (w : Vertex (V := V) extra) (on : onFace M extra f w) :
      ∃ x : V, M.onFace f x ∧ Relation.ReflTransGen (faceAdj M extra f) (.inl x) w := by
    rcases w with x | ⟨e,i⟩
    · exact ⟨x,on,.refl⟩
    · have path := along_path M extra e (steps e on) i.castSucc.succ
      rw [(pathAt_eq_internal M extra e e i.castSucc.succ i).mpr ⟨rfl,rfl⟩] at path
      exact ⟨M.source e,M.edge_onFace f e _ (Or.inl rfl) on,path⟩
  obtain ⟨x,xOn,xToU⟩ := toOld u hu
  obtain ⟨y,yOn,yToV⟩ := toOld v hv
  have between : Relation.ReflTransGen (faceAdj M extra f) (.inl x) (.inl y) := by
    have p := M.face_connected f xOn yOn
    clear xOn yOn xToU yToV
    induction p with
    | refl => exact .refl
    | tail _ edge ih =>
      obtain ⟨e,ne,h₁,h₂,side⟩ := edge
      have path := whole_path M extra e (steps e side)
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · exact (ne rfl).elim
      · exact ih.trans path
      · exact ih.trans (reverse path)
      · exact (ne rfl).elim
  exact (reverse xToU).trans (between.trans yToV)

def link (v : Vertex (V := V) extra) : SimpleGraph (Edge extra ⊕ F) :=
  linkGraph (fun a f => Incident M extra a v ∧ M.faceEdge f a.1)

theorem link_connected (v : Vertex (V := V) extra) {a b : Edge extra ⊕ F}
    (ha : a ∈ (link M extra v).support) (hb : b ∈ (link M extra v).support) :
    (link M extra v).Reachable a b := by
  rcases v with v | ⟨e,i⟩
  · let oldLink := linkGraph (fun e f =>
      (v = M.source e ∨ v = M.target e) ∧ M.faceEdge f e)
    let go : oldLink →g link M extra (.inl v) := {
      toFun := Sum.map (liftAt M extra v) id
      map_rel' := by
        rintro (e|f) (e'|f') h
        · exact h.elim
        · exact ⟨incident_liftAt M extra v e h.1, by simpa using h.2⟩
        · exact ⟨incident_liftAt M extra v e' h.1, by simpa using h.2⟩
        · exact h.elim }
    have liftBack (q : Edge extra ⊕ F) (hq : q ∈ (link M extra (.inl v)).support) :
        ∃ p : E ⊕ F, p ∈ oldLink.support ∧ go p = q := by
      obtain ⟨r, edge⟩ := hq
      rcases q with k | f <;> rcases r with l | g
      · exact edge.elim
      · obtain ⟨inc, side⟩ := edge
        obtain ⟨on, eq⟩ := (incident_old M extra k v).mp inc
        exact ⟨.inl k.1, ⟨.inr g,on,side⟩, congrArg Sum.inl eq.symm⟩
      · obtain ⟨inc, side⟩ := edge
        exact ⟨.inr f, ⟨.inl l.1,((incident_old M extra l v).mp inc).1,side⟩, rfl⟩
      · exact edge.elim
    obtain ⟨p,hp,rfl⟩ := liftBack a ha
    obtain ⟨q,hq,rfl⟩ := liftBack b hb
    exact (M.link_connected v p q hp hq).map go
  · let hub : Edge extra ⊕ F := .inr (M.firstFace e)
    have reach (q : Edge extra ⊕ F) (hq : q ∈ (link M extra (.inr ⟨e,i⟩)).support) :
        (link M extra (.inr ⟨e,i⟩)).Reachable hub q := by
      obtain ⟨r,edge⟩ := hq
      rcases q with k | f <;> rcases r with l | g
      · exact edge.elim
      · obtain ⟨inc,_⟩ := edge
        have face : M.faceEdge (M.firstFace e) k.1 := by
          rcases (incident_internal M extra k e i).mp inc with rfl | rfl <;> exact Or.inl rfl
        exact SimpleGraph.Adj.reachable ⟨inc,face⟩
      · obtain ⟨inc,side⟩ := edge
        have face : M.faceEdge (M.firstFace e) l.1 := by
          rcases (incident_internal M extra l e i).mp inc with rfl | rfl <;> exact Or.inl rfl
        exact (SimpleGraph.Adj.reachable (show (link M extra (.inr ⟨e,i⟩)).Adj hub (.inl l) from
          ⟨inc,face⟩)).trans (SimpleGraph.Adj.reachable ⟨inc,side⟩)
      · exact edge.elim
    exact (reach a ha).symm.trans (reach b hb)

theorem connected : (graph M extra).Connected := by
  let R := (graph M extra).Adj
  have steps (e : E) (i : Fin (extra e + 1)) :
      R (source M extra ⟨e,i⟩) (target M extra ⟨e,i⟩) := edge_adj M extra _
  obtain ⟨root, reaches⟩ := (SimpleGraph.connected_iff_exists_forall_reachable H).mp M.graph_connected
  apply (SimpleGraph.connected_iff_exists_forall_reachable (graph M extra)).mpr
  refine ⟨.inl root, fun v => ?_⟩
  have oldReach (x : V) : (graph M extra).Reachable (.inl root) (.inl x) := by
    obtain ⟨p⟩ := reaches x
    clear reaches
    induction p with
    | nil => exact .rfl
    | cons edge tail ih =>
      obtain ⟨e,ne,h₁,h₂⟩ := (M.graph_edges _ _).mp edge
      have path := (SimpleGraph.reachable_iff_reflTransGen ..).mpr (whole_path M extra e (steps e))
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · exact (ne rfl).elim
      · exact path.trans ih
      · exact path.symm.trans ih
      · exact (ne rfl).elim
  rcases v with v | ⟨e,i⟩
  · exact oldReach v
  · have path := along_path M extra e (steps e) i.castSucc.succ
    rw [(pathAt_eq_internal M extra e e i.castSucc.succ i).mpr ⟨rfl,rfl⟩] at path
    exact (oldReach _).trans ((SimpleGraph.reachable_iff_reflTransGen ..).mpr path)

/-- Keeping all faces while subdividing edges preserves the spherical polygon model. -/
noncomputable def map : SphericalPolygonMap (graph M extra) (Edge extra) F where
  exterior := M.exterior
  source := source M extra
  target := target M extra
  firstFace a := M.firstFace a.1
  secondFace a := M.secondFace a.1
  onFace := onFace M extra
  ends_distinct := ends_distinct M extra
  edges_unique := edges_unique M extra
  graph_edges u v := by
    constructor
    · rintro ⟨ne,a,hu,hv⟩
      exact ⟨a,ne,hu,hv⟩
    · rintro ⟨a,ne,hu,hv⟩
      exact ⟨ne,a,hu,hv⟩
  faces_distinct a := M.faces_distinct a.1
  face_nonempty f := let ⟨v,h⟩ := M.face_nonempty f; ⟨.inl v,h⟩
  edge_onFace := edge_onFace M extra
  face_incidence := face_incidence M extra
  face_connected := face_connected M extra
  link_connected v _ _ := link_connected M extra v
  graph_connected := connected M extra
  euler := by
    simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
    have h := M.euler
    omega

end EdgeInflation

end NearEuler

#print axioms NearEuler.EdgeInflation.map
