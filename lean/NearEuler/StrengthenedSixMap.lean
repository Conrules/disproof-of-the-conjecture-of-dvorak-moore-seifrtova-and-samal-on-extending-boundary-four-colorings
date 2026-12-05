import NearEuler.Strengthened
import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Sum

namespace NearEuler.StrengthenedSix

abbrev V := Fin 30
abbrev E := Fin 36
abbrev F := Fin 8
abbrev K := Fin 7
abbrev W := V ⊕ K

def edges : List (V × V) := [(0, 1), (1, 2), (2, 3), (0, 6), (6, 7), (7, 3), (0, 8), (8, 9), (9, 3), (0, 5), (5, 4), (4, 3), (1, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 6), (2, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 7), (8, 20), (20, 21), (21, 22), (22, 23), (23, 24), (24, 5), (9, 25), (25, 26), (26, 27), (27, 28), (28, 29), (29, 4)]
def sides : List (F × F) := [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (3, 4), (4, 5), (4, 6), (4, 7), (0, 5), (0, 6), (0, 7), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (5, 6), (5, 6), (5, 6), (5, 6), (5, 6), (5, 6), (6, 7), (6, 7), (6, 7), (6, 7), (6, 7), (6, 7)]
def polygons : List (List V) := [
  [0, 1, 2, 3, 4, 5],
  [0, 1, 10, 11, 12, 13, 14, 6],
  [1, 2, 15, 16, 17, 18, 19, 7, 6, 14, 13, 12, 11, 10],
  [2, 3, 7, 19, 18, 17, 16, 15],
  [0, 6, 7, 3, 9, 8],
  [0, 8, 20, 21, 22, 23, 24, 5],
  [8, 9, 25, 26, 27, 28, 29, 4, 5, 24, 23, 22, 21, 20],
  [9, 3, 4, 29, 28, 27, 26, 25]]
def rows : List ℕ := [354, 1029, 32778, 660, 536870952, 16777233, 16513, 524360, 1049089, 33554696, 2050, 5120, 10240, 20480, 8256, 65540, 163840, 327680, 655360, 262272, 2097408, 5242880, 10485760, 20971520, 8388640, 67109376, 167772160, 335544320, 671088640, 268435472]
def rootWalks : List (List V) := [
  [0],
  [0, 1],
  [0, 1, 2],
  [0, 1, 2, 3],
  [0, 5, 4],
  [0, 5],
  [0, 6],
  [0, 6, 7],
  [0, 8],
  [0, 8, 9],
  [0, 1, 10],
  [0, 1, 10, 11],
  [0, 1, 10, 11, 12],
  [0, 6, 14, 13],
  [0, 6, 14],
  [0, 1, 2, 15],
  [0, 1, 2, 15, 16],
  [0, 1, 2, 15, 16, 17],
  [0, 6, 7, 19, 18],
  [0, 6, 7, 19],
  [0, 8, 20],
  [0, 8, 20, 21],
  [0, 8, 20, 21, 22],
  [0, 5, 24, 23],
  [0, 5, 24],
  [0, 8, 9, 25],
  [0, 8, 9, 25, 26],
  [0, 8, 9, 25, 26, 27],
  [0, 5, 4, 29, 28],
  [0, 5, 4, 29]]
def rawLinks : List (List ℕ) := [
  [0, 36, 9, 41, 6, 40, 3, 37],
  [0, 36, 1, 38, 12, 37],
  [1, 36, 2, 39, 18, 38],
  [2, 36, 11, 43, 8, 40, 5, 39],
  [10, 36, 11, 43, 35, 42],
  [9, 36, 10, 42, 29, 41],
  [3, 37, 17, 38, 4, 40],
  [4, 38, 23, 39, 5, 40],
  [6, 40, 7, 42, 24, 41],
  [7, 40, 8, 43, 30, 42],
  [12, 37, 13, 38],
  [13, 37, 14, 38],
  [14, 37, 15, 38],
  [15, 37, 16, 38],
  [16, 37, 17, 38],
  [18, 38, 19, 39],
  [19, 38, 20, 39],
  [20, 38, 21, 39],
  [21, 38, 22, 39],
  [22, 38, 23, 39],
  [24, 41, 25, 42],
  [25, 41, 26, 42],
  [26, 41, 27, 42],
  [27, 41, 28, 42],
  [28, 41, 29, 42],
  [30, 42, 31, 43],
  [31, 42, 32, 43],
  [32, 42, 33, 43],
  [33, 42, 34, 43],
  [34, 42, 35, 43]]
def touchRows : List (List (List E)) := [
  [[0, 9], [0, 1], [1, 2], [2, 11], [10, 11], [9, 10], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[0, 3], [0, 12], [], [], [], [], [3, 17], [], [], [], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[], [1, 12], [1, 18], [], [], [], [4, 17], [4, 23], [], [], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [], [], [], [], [], [], [], [], [], []],
  [[], [], [2, 18], [2, 5], [], [], [], [5, 23], [], [], [], [], [], [], [], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [], [], [], [], [], [], [], [], [], []],
  [[3, 6], [], [], [5, 8], [], [], [3, 4], [4, 5], [6, 7], [7, 8], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[6, 9], [], [], [], [], [9, 29], [], [], [6, 24], [], [], [], [], [], [], [], [], [], [], [], [24, 25], [25, 26], [26, 27], [27, 28], [28, 29], [], [], [], [], []],
  [[], [], [], [], [10, 35], [10, 29], [], [], [7, 24], [7, 30], [], [], [], [], [], [], [], [], [], [], [24, 25], [25, 26], [26, 27], [27, 28], [28, 29], [30, 31], [31, 32], [32, 33], [33, 34], [34, 35]],
  [[], [], [], [8, 11], [11, 35], [], [], [], [], [8, 30], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [30, 31], [31, 32], [32, 33], [33, 34], [34, 35]]]
def sidesColor : List (Fin 2) := [0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]

def src (e : E) : V := (edges[e.val]?.getD (0,0)).1
def dst (e : E) : V := (edges[e.val]?.getD (0,0)).2
def left (e : E) : F := (sides[e.val]?.getD (0,0)).1
def right (e : E) : F := (sides[e.val]?.getD (0,0)).2
def on (f : F) (v : V) : Prop := v ∈ polygons[f.val]?.getD []
def touching (f : F) (v : V) : List E := (touchRows[f.val]?.getD [])[v.val]?.getD []
def rimAdj (u v : V) : Bool := (rows[u.val]?.getD 0).testBit v.val

instance (f : F) (v : V) : Decidable (on f v) :=
  inferInstanceAs (Decidable (v ∈ polygons[f.val]?.getD []))

set_option maxRecDepth 40000
set_option maxSynthPendingDepth 5000
set_option maxHeartbeats 0

private theorem symm_check : ∀ u v, rimAdj u v = true → rimAdj v u = true := by decide +kernel
private theorem diagonal_check : ∀ u, rimAdj u u = false := by decide +kernel

def H : SimpleGraph V where
  Adj u v := rimAdj u v = true
  symm := ⟨symm_check⟩
  loopless := ⟨fun u h => Bool.false_ne_true ((diagonal_check u).symm.trans h)⟩

instance : DecidableRel H.Adj := fun u v => inferInstanceAs (Decidable (rimAdj u v = true))

def incident (e : E) (v : V) : Prop := v = src e ∨ v = dst e
def atFace (e : E) (f : F) : Prop := f = left e ∨ f = right e

instance (e : E) (v : V) : Decidable (incident e v) :=
  inferInstanceAs (Decidable (v = src e ∨ v = dst e))
instance (e : E) (f : F) : Decidable (atFace e f) :=
  inferInstanceAs (Decidable (f = left e ∨ f = right e))

def faceAdj (f : F) (u v : V) : Prop :=
  ∃ e : E, u ≠ v ∧ incident e u ∧ incident e v ∧ atFace e f

instance (f : F) : DecidableRel (faceAdj f) := fun u v =>
  inferInstanceAs (Decidable (∃ e : E, u ≠ v ∧ incident e u ∧ incident e v ∧ atFace e f))

def link (v : V) : SimpleGraph (E ⊕ F) :=
  linkGraph (fun e f => incident e v ∧ atFace e f)

instance (v : V) : DecidableRel (link v).Adj := by
  intro x y
  rcases x with e|f <;> rcases y with e'|f'
  · exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable (incident e v ∧ atFace e f'))
  · exact inferInstanceAs (Decidable (incident e' v ∧ atFace e' f))
  · exact inferInstanceAs (Decidable False)

def decodeLink (i : ℕ) : E ⊕ F :=
  if h : i < 36 then .inl ⟨i,h⟩ else .inr (Fin.ofNat 8 (i-36))

def linkCodes (v : V) : List ℕ := rawLinks[v.val]?.getD []

def linkNodes (v : V) : List (E ⊕ F) := (linkCodes v).map decodeLink

private theorem incident_pair : ∀ f v e, e ∈ touching f v ↔ incident e v ∧ atFace e f := by decide +kernel

private theorem touching_shape : ∀ f v,
    if on f v then (touching f v).length = 2 ∧ (touching f v).Nodup else touching f v = [] := by
  decide +kernel

private theorem incidence : ∀ f v, on f v ↔ ∃ a b : E, a ≠ b ∧ ∀ e,
    (incident e v ∧ atFace e f) ↔ e = a ∨ e = b := by
  intro f v
  constructor
  · intro h
    have spec : (touching f v).length = 2 ∧ (touching f v).Nodup :=
      by simpa [h] using touching_shape f v
    obtain ⟨a,b,eq⟩ : ∃ a b : E, touching f v = [a,b] := by
      generalize es : touching f v = l at spec ⊢
      rcases l with _ | ⟨a,_|⟨b,rest⟩⟩
      · simp at spec
      · simp at spec
      · have emp : rest = [] := List.length_eq_zero_iff.mp (by simpa using spec.1)
        exact ⟨a,b,by rw [emp]⟩
    have ne : a ≠ b := by simpa [eq] using spec.2
    refine ⟨a,b,ne,fun e => ?_⟩
    rw [← incident_pair,eq]
    simp
  · rintro ⟨a,b,_,args⟩
    by_contra h
    have blank := by simpa [h] using touching_shape f v
    have hit := (incident_pair f v a).mpr ((args a).mpr (Or.inl rfl))
    simp [blank] at hit

private theorem connected_list {X : Type*} {R : X → X → Prop}
    (symmetric : ∀ u v, R u v → R v u) {l : List X} (walk : l.IsChain R)
    {a b : X} (ha : a ∈ l) (hb : b ∈ l) : Relation.ReflTransGen R a b := by
  have reverse {u v : X} (path : Relation.ReflTransGen R u v) : Relation.ReflTransGen R v u := by
    induction path with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ e ih => exact (Relation.ReflTransGen.single (symmetric _ _ e)).trans ih
  cases l with
  | nil => simp at ha
  | cons x rest =>
    have reach (v : X) (hv : v ∈ x :: rest) : Relation.ReflTransGen R x v :=
      List.IsChain.induction (Relation.ReflTransGen R x ·) (x :: rest) walk
        (fun _ _ hop prior => prior.tail hop) (fun _ => Relation.ReflTransGen.refl) _ hv
    exact (reverse (reach a ha)).trans (reach b hb)

private theorem face_chain : ∀ f, (polygons[f.val]?.getD []).IsChain (faceAdj f) := by decide +kernel
private theorem link_chain : ∀ v, (linkNodes v).IsChain (link v).Adj := by decide +kernel
private theorem walks_chain : ∀ v : V, (rootWalks[v.val]?.getD []).IsChain H.Adj := by decide +kernel
private theorem walks_entries :
    ∀ v : V, (0 : V) ∈ rootWalks[v.val]?.getD [] ∧ v ∈ rootWalks[v.val]?.getD [] := by decide +kernel

private theorem code_range : ∀ v : V, (linkCodes v).all (fun i => decide (i < 44)) = true := by
  decide +kernel

private theorem link_edge_mem (v : V) (e : E) :
    Sum.inl e ∈ linkNodes v ↔ e.val ∈ linkCodes v := by
  constructor
  · intro mem
    obtain ⟨i,hit,eq⟩ := List.mem_map.mp mem
    by_cases before : i < 36
    · simp only [decodeLink,dif_pos before] at eq
      have id : i = e.val := congrArg Fin.val (Sum.inl.inj eq)
      exact id ▸ hit
    · simp [decodeLink,before] at eq
  · intro hit
    exact List.mem_map.mpr ⟨e.val,hit,by simp [decodeLink,e.isLt]⟩

private theorem link_face_mem (v : V) (f : F) :
    Sum.inr f ∈ linkNodes v ↔ 36+f.val ∈ linkCodes v := by
  constructor
  · intro mem
    obtain ⟨i,hit,eq⟩ := List.mem_map.mp mem
    have small : i < 44 := of_decide_eq_true (List.all_eq_true.mp (code_range v) i hit)
    by_cases before : i < 36
    · simp [decodeLink,before] at eq
    · simp only [decodeLink,dif_neg before] at eq
      have id : (i-36)%8 = f.val := congrArg Fin.val (Sum.inr.inj eq)
      rw [Nat.mod_eq_of_lt (by omega)] at id
      have exactIdx : i = 36+f.val := by omega
      exact exactIdx ▸ hit
  · intro hit
    refine List.mem_map.mpr ⟨36+f.val,hit,?_⟩
    simp [decodeLink,show ¬ (36 + f.val < 36) by omega,Fin.ofNat_val_eq_self]

private theorem link_edges : ∀ v : V, ∀ e : E,
    e.val ∈ linkCodes v ↔ ∃ f : F, incident e v ∧ atFace e f := by decide +kernel

private theorem link_faces : ∀ v : V, ∀ f : F,
    36+f.val ∈ linkCodes v ↔ ∃ e : E, incident e v ∧ atFace e f := by decide +kernel

private theorem link_cover (v : V) (a : E ⊕ F) :
    a ∈ linkNodes v ↔ ∃ b, (link v).Adj a b := by
  rcases a with e|f
  · rw [link_edge_mem,link_edges]
    constructor
    · rintro ⟨f,corner⟩
      exact ⟨.inr f,corner⟩
    · rintro ⟨e'|f,corner⟩
      · exact corner.elim
      · exact ⟨f,corner⟩
  · rw [link_face_mem,link_faces]
    constructor
    · rintro ⟨e,corner⟩
      exact ⟨.inl e,corner⟩
    · rintro ⟨e|f',corner⟩
      · exact ⟨e,corner⟩
      · exact corner.elim

private theorem chain_reachable {X : Type*} {Q : SimpleGraph X} {a b : X}
    (h : Relation.ReflTransGen Q.Adj a b) : Q.Reachable a b := by
  induction h with
  | refl => exact SimpleGraph.Reachable.rfl
  | tail _ edge ih => exact ih.trans edge.reachable

private theorem graphConnected : H.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable H).mpr
  exact ⟨0,fun v => chain_reachable (connected_list (fun _ _ e => H.adj_symm e) (walks_chain v)
    (walks_entries v).1 (walks_entries v).2)⟩

def map : SphericalPolygonMap H E F where
  exterior := 0
  source := src
  target := dst
  firstFace := left
  secondFace := right
  onFace := on
  ends_distinct := by decide +kernel
  edges_unique := by decide +kernel
  graph_edges := by
    change ∀ u v, H.Adj u v ↔ ∃ e : E, u ≠ v ∧ incident e u ∧ incident e v
    decide +kernel
  faces_distinct := by decide +kernel
  face_nonempty := by decide +kernel
  edge_onFace := by
    change ∀ f e v, incident e v → atFace e f → on f v
    decide +kernel
  face_incidence := incidence
  face_connected := by
    intro f u v hu hv
    exact connected_list (fun _ _ ⟨e,n,a,b,onF⟩ => ⟨e,n.symm,b,a,onF⟩)
      (face_chain f) hu hv
  link_connected := by
    intro v
    dsimp only
    intro a b ha hb
    exact chain_reachable (connected_list (fun _ _ e => (link v).adj_symm e) (link_chain v)
      ((link_cover v a).mpr ha) ((link_cover v b).mpr hb))
  graph_connected := graphConnected
  euler := by decide

end NearEuler.StrengthenedSix
