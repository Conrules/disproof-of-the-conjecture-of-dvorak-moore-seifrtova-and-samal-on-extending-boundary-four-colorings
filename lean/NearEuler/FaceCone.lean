import NearEuler.PolygonBoundary
import Mathlib.Data.Fintype.Sigma

namespace NearEuler.FaceCone

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F] {G : SimpleGraph V}
variable (M : SphericalPolygonMap G E F) (p : F)

abbrev RimVertex := {v : V // M.onFace p v}
abbrev RimEdge := {e : E // M.faceEdge p e}
abbrev Unchanged := {f : F // f ≠ p}
abbrev Vertex := V ⊕ Unit
abbrev Edge := E ⊕ RimVertex M p
abbrev Face := Unchanged (F := F) p ⊕ RimEdge M p

def hub : Vertex (V := V) := .inr ()

def At (e : E) (v : V) : Prop := v = M.source e ∨ v = M.target e

private theorem rim_source (e : RimEdge M p) : M.onFace p (M.source e.val) :=
  M.edge_onFace p e.val _ (Or.inl rfl) e.property

private theorem rim_target (e : RimEdge M p) : M.onFace p (M.target e.val) :=
  M.edge_onFace p e.val _ (Or.inr rfl) e.property

theorem boundary_edges (v : RimVertex M p) : ∃ a b : RimEdge M p, a ≠ b ∧
    ∀ e : RimEdge M p, At M e.val v.val ↔ e = a ∨ e = b := by
  obtain ⟨a,b,ne,haveAt⟩ := (M.face_incidence p v.val).mp v.property
  have aOn := ((haveAt a).mpr (Or.inl rfl)).2
  have bOn := ((haveAt b).mpr (Or.inr rfl)).2
  refine ⟨⟨a,aOn⟩, ⟨b,bOn⟩, fun eq => ne (congrArg Subtype.val eq), fun e => ?_⟩
  have spec := haveAt e.val
  simp only [At, Subtype.ext_iff] at spec ⊢
  exact (and_iff_left e.property).symm.trans spec

noncomputable def first (v : RimVertex M p) : RimEdge M p := (boundary_edges M p v).choose
noncomputable def second (v : RimVertex M p) : RimEdge M p := (boundary_edges M p v).choose_spec.choose

theorem two (v : RimVertex M p) :
    first M p v ≠ second M p v ∧
      ∀ e : RimEdge M p, At M e.val v.val ↔ e = first M p v ∨ e = second M p v :=
  (boundary_edges M p v).choose_spec.choose_spec

def src : Edge M p → Vertex (V := V)
  | .inl e => .inl (M.source e)
  | .inr v => .inl v.val

def dst : Edge M p → Vertex (V := V)
  | .inl e => .inl (M.target e)
  | .inr _ => hub

theorem ends_distinct (e : Edge M p) : src M p e ≠ dst M p e := by
  rcases e with e | v
  · exact fun eq => M.ends_distinct e (Sum.inl.inj eq)
  · exact Sum.inl_ne_inr

def Incident (e : Edge M p) (v : Vertex (V := V)) : Prop := v = src M p e ∨ v = dst M p e

noncomputable def retag (f : F) (e : E) (on : M.faceEdge f e) : Face M p := by
  classical
  exact if same : f = p then .inr ⟨e, same ▸ on⟩ else .inl ⟨f,same⟩

noncomputable def left : Edge M p → Face M p
  | .inl e => retag M p (M.firstFace e) e (Or.inl rfl)
  | .inr v => .inr (first M p v)

noncomputable def right : Edge M p → Face M p
  | .inl e => retag M p (M.secondFace e) e (Or.inr rfl)
  | .inr v => .inr (second M p v)

def Side (e : Edge M p) (f : Face M p) : Prop := f = left M p e ∨ f = right M p e

theorem side_old_old (e : E) (f : Unchanged p) :
    Side M p (.inl e) (.inl f) ↔ M.faceEdge f.val e := by
  classical
  by_cases h₁ : M.firstFace e = p <;> by_cases h₂ : M.secondFace e = p <;>
    simp [Side,left,right,retag,h₁,h₂,SphericalPolygonMap.faceEdge,Subtype.ext_iff,f.property]

theorem side_spoke_old (v : RimVertex M p) (f : Unchanged p) :
    ¬ Side M p (.inr v) (.inl f) := by
  simp [Side,left,right]

theorem side_old_new (e : E) (f : RimEdge M p) :
    Side M p (.inl e) (.inr f) ↔ e = f.val := by
  classical
  constructor
  · intro h
    by_cases h₁ : M.firstFace e = p <;> by_cases h₂ : M.secondFace e = p <;>
      simpa [Side,left,right,retag,h₁,h₂,Subtype.ext_iff,eq_comm] using h
  · intro eq
    subst e
    have on := f.property
    rcases on with h | h
    · left
      simp [left,retag,h.symm]
    · right
      simp [right,retag,h.symm]

theorem side_spoke_new (v : RimVertex M p) (f : RimEdge M p) :
    Side M p (.inr v) (.inr f) ↔ At M f.val v.val := by
  simp [Side,left,right,(two M p v).2]

theorem old_incident (e : E) (v : V) : Incident M p (.inl e) (.inl v) ↔ At M e v := by
  simp [Incident,At,src,dst]

theorem old_off_hub (e : E) : ¬ Incident M p (.inl e) hub := by
  simp [Incident,src,dst,hub]

theorem spoke_incident (x : RimVertex M p) (v : V) :
    Incident M p (.inr x) (.inl v) ↔ v = x.val := by
  simp [Incident,src,dst,hub]

theorem spoke_hub (x : RimVertex M p) : Incident M p (.inr x) hub :=
  Or.inr rfl

def on : Face M p → Vertex (V := V) → Prop
  | .inl f,.inl v => M.onFace f.val v
  | .inl _,.inr _ => False
  | .inr e,.inl v => At M e.val v
  | .inr _,.inr _ => True

def graph : SimpleGraph (Vertex (V := V)) where
  Adj u v := u ≠ v ∧ ∃ e : Edge M p, Incident M p e u ∧ Incident M p e v
  symm := ⟨fun _ _ ⟨ne,e,hu,hv⟩ => ⟨ne.symm,e,hv,hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem graph_old {u v : V} :
    (graph M p).Adj (.inl u) (.inl v) ↔ G.Adj u v := by
  rw [M.graph_edges u v]
  constructor
  · rintro ⟨ne,e,hu,hv⟩
    rcases e with e | e
    · exact ⟨e, fun eq => ne (congrArg Sum.inl eq), (old_incident M p _ _).mp hu, (old_incident M p _ _).mp hv⟩
    · exact (ne (congrArg Sum.inl (((spoke_incident M p _ _).mp hu).trans
        ((spoke_incident M p _ _).mp hv).symm))).elim
  · rintro ⟨e,ne,hu,hv⟩
    exact ⟨fun eq => ne (Sum.inl.inj eq), .inl e, (old_incident M p _ _).mpr hu, (old_incident M p _ _).mpr hv⟩

theorem graph_spoke (v : V) :
    (graph M p).Adj (.inl v) hub ↔ M.onFace p v := by
  constructor
  · rintro ⟨_,e,atV,atHub⟩
    rcases e with e | e
    · exact ((old_off_hub M p e) atHub).elim
    · exact ((spoke_incident M p e v).mp atV).symm ▸ e.property
  · intro h
    exact ⟨Sum.inl_ne_inr, .inr ⟨v,h⟩, Or.inl rfl, spoke_hub M p ⟨v,h⟩⟩

theorem edge_on (f : Face M p) (e : Edge M p) (v : Vertex (V := V))
    (atV : Incident M p e v) (onSide : Side M p e f) : on M p f v := by
  rcases f with f | f <;> rcases e with e | e <;> rcases v with v | v
  · exact M.edge_onFace f.val e v ((old_incident M p e v).mp atV) ((side_old_old M p e f).mp onSide)
  · cases v
    exact ((old_off_hub M p e) atV).elim
  · exact ((side_spoke_old M p e f) onSide).elim
  · exact ((side_spoke_old M p e f) onSide).elim
  · change At M f.val v
    simpa only [(side_old_new M p e f).mp onSide] using (old_incident M p e v).mp atV
  · trivial
  · exact ((spoke_incident M p e v).mp atV).symm ▸ (side_spoke_new M p e f).mp onSide
  · trivial

theorem faces_distinct (e : Edge M p) : left M p e ≠ right M p e := by
  classical
  rcases e with e | e
  · have disjoint := M.faces_distinct e
    by_cases h₁ : M.firstFace e = p <;> by_cases h₂ : M.secondFace e = p
    · exact (disjoint (h₁.trans h₂.symm)).elim
    · simp [left,right,retag,h₁,h₂]
    · simp [left,right,retag,h₁,h₂]
    · simp [left,right,retag,h₁,h₂,Subtype.ext_iff,disjoint]
  · exact fun eq => (two M p e).1 (Sum.inr.inj eq)

theorem edges_unique (e e' : Edge M p) (same :
    (src M p e = src M p e' ∧ dst M p e = dst M p e') ∨
    (src M p e = dst M p e' ∧ dst M p e = src M p e')) : e = e' := by
  rcases e with e | e <;> rcases e' with e' | e'
  · refine congrArg Sum.inl (M.edges_unique e e' ?_)
    simpa [src,dst] using same
  · simp [src,dst,hub] at same
  · simp [src,dst,hub] at same
  · have value : e.val = e'.val := by simpa [src,dst,hub] using same
    exact congrArg Sum.inr (Subtype.ext value)

private theorem old_face_incidence (f : Unchanged p) (v : V) (h : M.onFace f.val v) :
    ∃ a b : Edge M p, a ≠ b ∧ ∀ e,
      (Incident M p e (.inl v) ∧ Side M p e (.inl f)) ↔ e = a ∨ e = b := by
  obtain ⟨a,b,ne,spec⟩ := (M.face_incidence f.val v).mp h
  refine ⟨.inl a,.inl b,fun eq => ne (Sum.inl.inj eq),fun e => ?_⟩
  rcases e with e | e
  · simpa only [old_incident,side_old_old,Sum.inl.injEq,At,SphericalPolygonMap.faceEdge] using spec e
  · simp [side_spoke_old]

private theorem triangle_old_incidence (f : RimEdge M p) (v : RimVertex M p)
    (h : At M f.val v.val) : ∀ e : Edge M p,
      (Incident M p e (.inl v.val) ∧ Side M p e (.inr f)) ↔ e = .inl f.val ∨ e = .inr v := by
  rintro (e|e)
  · rw [old_incident,side_old_new]
    simp only [Sum.inl.injEq,reduceCtorEq,or_false]
    exact ⟨And.right, fun eq => ⟨eq.symm ▸ h,eq⟩⟩
  · rw [spoke_incident,side_spoke_new]
    simp only [reduceCtorEq,Sum.inr.injEq,false_or,Subtype.ext_iff]
    exact ⟨fun h' => h'.1.symm, fun eq => ⟨eq.symm,eq.symm ▸ h⟩⟩

private theorem triangle_hub_incidence (f : RimEdge M p) :
    ∃ a b : Edge M p, a ≠ b ∧ ∀ e,
      (Incident M p e hub ∧ Side M p e (.inr f)) ↔ e = a ∨ e = b := by
  let u : RimVertex M p := ⟨M.source f.val,rim_source M p f⟩
  let v : RimVertex M p := ⟨M.target f.val,rim_target M p f⟩
  refine ⟨.inr u,.inr v, fun eq => M.ends_distinct f.val (congrArg Subtype.val (Sum.inr.inj eq)), fun e => ?_⟩
  rcases e with e | e
  · simp [old_off_hub]
  · simp [spoke_hub,side_spoke_new,At,Subtype.ext_iff,u,v]

theorem face_incidence (f : Face M p) (v : Vertex (V := V)) :
    on M p f v ↔ ∃ a b : Edge M p, a ≠ b ∧ ∀ e,
      (Incident M p e v ∧ Side M p e f) ↔ e = a ∨ e = b := by
  constructor
  · intro h
    rcases f with f | f <;> rcases v with v | v
    · exact old_face_incidence M p f v h
    · exact False.elim h
    · have vOn := M.edge_onFace p f.val v h f.property
      exact ⟨.inl f.val,.inr ⟨v,vOn⟩,Sum.inl_ne_inr,triangle_old_incidence M p f ⟨v,vOn⟩ h⟩
    · cases v
      exact triangle_hub_incidence M p f
  · rintro ⟨a,_,_,info⟩
    obtain ⟨inc,side⟩ := (info a).mpr (Or.inl rfl)
    exact edge_on M p f a v inc side

def faceAdj (f : Face M p) (u v : Vertex (V := V)) : Prop :=
  ∃ e : Edge M p, u ≠ v ∧ Incident M p e u ∧ Incident M p e v ∧ Side M p e f

theorem face_connected (f : Face M p) {u v : Vertex (V := V)}
    (hu : on M p f u) (hv : on M p f v) :
    Relation.ReflTransGen (faceAdj M p f) u v := by
  rcases f with f | f
  · rcases u with u | u <;> rcases v with v | v
    · have path := M.face_connected f.val hu hv
      clear hu hv
      induction path with
      | refl => exact .refl
      | tail _ h ih =>
        obtain ⟨e,ne,a,b,side⟩ := h
        exact ih.tail ⟨.inl e,fun eq => ne (Sum.inl.inj eq),(old_incident M p _ _).mpr a,
          (old_incident M p _ _).mpr b,(side_old_old M p _ _).mpr side⟩
    · exact hv.elim
    · exact hu.elim
    · exact hu.elim
  · have spokes {w : V} (on : At M f.val w) :
        faceAdj M p (.inr f) (.inl w) hub ∧ faceAdj M p (.inr f) hub (.inl w) := by
      let x : RimVertex M p := ⟨w,M.edge_onFace p f.val w on f.property⟩
      have side := (side_spoke_new M p x f).mpr on
      have inc := (spoke_incident M p x w).mpr rfl
      exact ⟨⟨.inr x,Sum.inl_ne_inr,inc,spoke_hub M p x,side⟩,
        ⟨.inr x,Sum.inr_ne_inl,spoke_hub M p x,inc,side⟩⟩
    have toward (x : Vertex (V := V)) (onX : on M p (.inr f) x) :
        Relation.ReflTransGen (faceAdj M p (.inr f)) x hub ∧
          Relation.ReflTransGen (faceAdj M p (.inr f)) hub x := by
      rcases x with w | ⟨⟩
      · exact ⟨Relation.ReflTransGen.single (spokes onX).1, Relation.ReflTransGen.single (spokes onX).2⟩
      · exact ⟨.refl,.refl⟩
    exact (toward u hu).1.trans (toward v hv).2

theorem connected : (graph M p).Connected := by
  obtain ⟨root,reaches⟩ := (SimpleGraph.connected_iff_exists_forall_reachable G).mp M.graph_connected
  let includeOld : G →g graph M p :=
    { toFun := Sum.inl
      map_rel' := fun edge => graph_old M p |>.mpr edge }
  apply (SimpleGraph.connected_iff_exists_forall_reachable (graph M p)).mpr
  refine ⟨.inl root,fun w => ?_⟩
  rcases w with v | ⟨⟩
  · exact (reaches v).map includeOld
  · obtain ⟨v,h⟩ := M.face_nonempty p
    exact ((reaches v).map includeOld).trans ((graph_spoke M p v).mpr h).reachable

def link (v : Vertex (V := V)) : SimpleGraph (Edge M p ⊕ Face M p) :=
  linkGraph (fun e f => Incident M p e v ∧ Side M p e f)

private theorem hub_link_step (f : RimEdge M p) (v : RimVertex M p) (h : At M f.val v.val) :
    (link M p hub).Adj (.inl (.inr v)) (.inr (.inr f)) :=
  ⟨spoke_hub M p v,(side_spoke_new M p v f).mpr h⟩

private theorem hub_spokes_reachable (v w : RimVertex M p) :
    (link M p hub).Reachable (.inl (.inr v)) (.inl (.inr w)) := by
  have lift {x y : V} (walk : Relation.ReflTransGen (M.polygon p).Adj x y) :
      ∀ (hx : M.onFace p x) (hy : M.onFace p y), 
        (link M p hub).Reachable (.inl (.inr ⟨x,hx⟩)) (.inl (.inr ⟨y,hy⟩)) := by
    induction walk with
    | refl => intros; exact .rfl
    | tail _ edge ih =>
      intro hx hy
      obtain ⟨f,_,a,b,onF⟩ := edge
      have mid := M.edge_onFace p f _ a onF
      have first := hub_link_step M p ⟨f,onF⟩ ⟨_,mid⟩ a
      have last := hub_link_step M p ⟨f,onF⟩ ⟨_,hy⟩ b
      exact (ih hx mid).trans (first.reachable.trans last.reachable.symm)
  obtain ⟨walk⟩ := M.polygon_reachable (f := p) v.property w.property
  exact lift ((SimpleGraph.reachable_iff_reflTransGen ..).mp ⟨walk⟩) v.property w.property

private theorem hub_link_connected {a b : Edge M p ⊕ Face M p}
    (ha : a ∈ (link M p hub).support) (hb : b ∈ (link M p hub).support) :
    (link M p hub).Reachable a b := by
  have comesFrom (q : Edge M p ⊕ Face M p) (h : q ∈ (link M p hub).support) :
      ∃ x : RimVertex M p, (link M p hub).Reachable (.inl (.inr x)) q := by
    obtain ⟨s,edge⟩ := h
    rcases q with q | q
    · rcases q with e | v
      · rcases s with e' | f
        · exact edge.elim
        · exact ((old_off_hub M p e) edge.1).elim
      · exact ⟨v,.rfl⟩
    · rcases s with e | f
      · rcases e with e | v
        · exact ((old_off_hub M p e) edge.1).elim
        · exact ⟨v,edge.reachable.symm⟩
      · exact edge.elim
  obtain ⟨x,rx⟩ := comesFrom a ha
  obtain ⟨y,ry⟩ := comesFrom b hb
  exact rx.symm.trans ((hub_spokes_reachable M p x y).trans ry)

private def oldLink (v : V) : SimpleGraph (E ⊕ F) :=
  linkGraph (fun e f => At M e v ∧ M.faceEdge f e)

private noncomputable def liftNode (outside : M.exterior ≠ p) (v : V) :
    E ⊕ F → Edge M p ⊕ Face M p := by
  classical
  exact fun x => match x with
  | .inl e => .inl (.inl e)
  | .inr f => if h : f = p then
      if hit : M.onFace p v then .inl (.inr ⟨v,hit⟩) else .inr (.inl ⟨M.exterior,outside⟩)
    else .inr (.inl ⟨f,h⟩)

private theorem oldLink_lift (outside : M.exterior ≠ p) (v : V) {a b : E ⊕ F}
    (edge : (oldLink M v).Adj a b) :
    (link M p (.inl v)).Reachable (liftNode M p outside v a) (liftNode M p outside v b) := by
  have directional (e : E) (f : F) (touch : At M e v) (side : M.faceEdge f e) :
      (link M p (.inl v)).Reachable (liftNode M p outside v (.inl e))
        (liftNode M p outside v (.inr f)) := by
    classical
    by_cases eq : f = p
    · subst f
      have on := M.edge_onFace p e v touch side
      let x : RimVertex M p := ⟨v,on⟩
      let g : RimEdge M p := ⟨e,side⟩
      have a : (link M p (.inl v)).Adj (.inl (.inl e)) (.inr (.inr g)) :=
        ⟨(old_incident M p e v).mpr touch, (side_old_new M p e g).mpr rfl⟩
      have b : (link M p (.inl v)).Adj (.inl (.inr x)) (.inr (.inr g)) :=
        ⟨Or.inl rfl,(side_spoke_new M p x g).mpr touch⟩
      simpa [liftNode,on,x] using a.reachable.trans b.reachable.symm
    · have a : (link M p (.inl v)).Adj (.inl (.inl e)) (.inr (.inl ⟨f,eq⟩)) :=
        ⟨(old_incident M p e v).mpr touch,(side_old_old M p e ⟨f,eq⟩).mpr side⟩
      simpa [liftNode,eq] using a.reachable
  rcases a with e | f <;> rcases b with e' | f'
  · exact edge.elim
  · exact directional e f' edge.1 edge.2
  · exact (directional e' f edge.1 edge.2).symm
  · exact edge.elim

private theorem oldLink_covers (outside : M.exterior ≠ p) (v : V) (q : Edge M p ⊕ Face M p)
    (h : q ∈ (link M p (.inl v)).support) :
    ∃ x : E ⊕ F, x ∈ (oldLink M v).support ∧
      (link M p (.inl v)).Reachable (liftNode M p outside v x) q := by
  classical
  obtain ⟨a,edge⟩ := h
  have edgeSupport (e : E) (touch : At M e v) : Sum.inl e ∈ (oldLink M v).support :=
    ⟨.inr (M.firstFace e),touch,Or.inl rfl⟩
  rcases q with (e|x) | (f|f) <;> rcases a with a | a
  · exact edge.elim
  · have touch := (old_incident M p e v).mp edge.1
    exact ⟨.inl e,edgeSupport e touch,.rfl⟩
  · exact edge.elim
  · have same := (spoke_incident M p x v).mp edge.1
    subst v
    have hit := x.property
    obtain ⟨e,_,_,spec⟩ := (M.face_incidence p x.val).mp hit
    have corner := (spec e).mpr (Or.inl rfl)
    refine ⟨.inr p, ⟨.inl e,corner⟩, ?_⟩
    simp [liftNode,hit]
  · rcases a with e | x
    · have corner : (oldLink M v).Adj (.inr f.val) (.inl e) :=
        ⟨(old_incident M p e v).mp edge.1,(side_old_old M p e f).mp edge.2⟩
      exact ⟨.inr f.val, ⟨.inl e,corner⟩, by simp [liftNode,f.property]⟩
    · exact ((side_spoke_old M p x f) edge.2).elim
  · exact edge.elim
  · have touch : At M f.val v := edge_on M p (.inr f) a (.inl v) edge.1 edge.2
    have reaches : (link M p (.inl v)).Adj (.inl (.inl f.val)) (.inr (.inr f)) :=
      ⟨(old_incident M p f.val v).mpr touch,(side_old_new M p f.val f).mpr rfl⟩
    exact ⟨.inl f.val,edgeSupport f.val touch,reaches.reachable⟩
  · exact edge.elim

theorem link_connected (outside : M.exterior ≠ p) (v : Vertex (V := V)) {a b : Edge M p ⊕ Face M p}
    (ha : a ∈ (link M p v).support) (hb : b ∈ (link M p v).support) :
    (link M p v).Reachable a b := by
  rcases v with v | ⟨⟩
  · obtain ⟨x,hx,ax⟩ := oldLink_covers M p outside v a ha
    obtain ⟨y,hy,by'⟩ := oldLink_covers M p outside v b hb
    obtain ⟨walk⟩ := M.link_connected v x y hx hy
    have liftPath {u w : E ⊕ F} (path : (oldLink M v).Walk u w) :
        (link M p (.inl v)).Reachable (liftNode M p outside v u) (liftNode M p outside v w) := by
      induction path with
      | nil => exact .rfl
      | cons edge wear ih => exact (oldLink_lift M p outside v edge).trans ih
    exact ax.symm.trans ((liftPath walk).trans by')
  · exact hub_link_connected M p ha hb

private def Corners := {a : RimVertex M p × RimEdge M p // At M a.2.val a.1.val}

private noncomputable def fromVertex (a : RimVertex M p × Fin 2) : Corners M p := by
  classical
  refine ⟨(a.1,if a.2 = 0 then first M p a.1 else second M p a.1), ?_⟩
  apply ((two M p a.1).2 _).mpr
  split <;> simp

private theorem fromVertex_bijective : Function.Bijective (fromVertex M p) := by
  classical
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩ eq
    have same := congrArg (fun a : Corners M p => a.val.1) eq
    change x = y at same
    subst y
    have edge := congrArg (fun a : Corners M p => a.val.2) eq
    change (if i = 0 then first M p x else second M p x) =
      (if j = 0 then first M p x else second M p x) at edge
    fin_cases i <;> fin_cases j <;> simp_all [(two M p x).1,(two M p x).1.symm]
  · rintro ⟨⟨x,e⟩,hit⟩
    rcases ((two M p x).2 e).mp hit with same|same
    · exact ⟨(x,0),Subtype.ext (by simp [fromVertex,same])⟩
    · exact ⟨(x,1),Subtype.ext (by simp [fromVertex,same])⟩

private noncomputable def fromEdge (a : RimEdge M p × Fin 2) : Corners M p := by
  classical
  refine ⟨(if a.2 = 0 then ⟨M.source a.1.val,rim_source M p a.1⟩
    else ⟨M.target a.1.val,rim_target M p a.1⟩,a.1), ?_⟩
  split <;> simp [At]

private theorem fromEdge_bijective : Function.Bijective (fromEdge M p) := by
  classical
  constructor
  · rintro ⟨e,i⟩ ⟨f,j⟩ eq
    have same := congrArg (fun a : Corners M p => a.val.2) eq
    change e = f at same
    subst f
    have vertex := congrArg (fun a : Corners M p => a.val.1.val) eq
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (M.ends_distinct e.val (by simpa [fromEdge] using vertex))
    · exact False.elim ((M.ends_distinct e.val).symm (by simpa [fromEdge] using vertex))
    · rfl
  · rintro ⟨⟨x,e⟩,hit⟩
    rcases hit with same|same
    · exact ⟨(e,0),Subtype.ext (Prod.ext (Subtype.ext same.symm) rfl)⟩
    · exact ⟨(e,1),Subtype.ext (Prod.ext (Subtype.ext same.symm) rfl)⟩

theorem rim_card : Nat.card (RimVertex M p) = Nat.card (RimEdge M p) := by
  classical
  have eq := (Nat.card_congr (Equiv.ofBijective _ (fromVertex_bijective M p))).trans
    (Nat.card_congr (Equiv.ofBijective _ (fromEdge_bijective M p))).symm
  simp only [Nat.card_prod,Nat.card_fin] at eq
  omega

noncomputable instance edgeFintype : Fintype (Edge M p) := by
  classical
  unfold Edge RimVertex
  infer_instance

noncomputable instance faceFintype : Fintype (Face M p) := by
  classical
  unfold Face Unchanged RimEdge
  infer_instance

private theorem unchanged_card :
    Nat.card (Unchanged p) + 1 = Nat.card F := by
  classical
  let equiv : (Unchanged p ⊕ Unit) ≃ F := {
    toFun := Sum.elim Subtype.val (fun _ => p)
    invFun := fun f => if h : f = p then .inr () else .inl ⟨f,h⟩
    left_inv := by
      rintro (f|⟨⟩)
      · simp [f.property]
      · simp
    right_inv := by
      intro f
      by_cases h : f = p <;> simp [h] }
  simpa using Nat.card_congr equiv

/-- Inserting a hub in a bounded polygon and replacing it by its wheel triangles
preserves the spherical polygon map. The original vertices and edges stay in place. -/
noncomputable def map (outside : M.exterior ≠ p) :
    SphericalPolygonMap (graph M p) (Edge M p) (Face M p) where
  exterior := .inl ⟨M.exterior,outside⟩
  source := src M p
  target := dst M p
  firstFace := left M p
  secondFace := right M p
  onFace := on M p
  ends_distinct := ends_distinct M p
  edges_unique := edges_unique M p
  graph_edges u v := by
    constructor
    · rintro ⟨ne,e,a,b⟩
      exact ⟨e,ne,a,b⟩
    · rintro ⟨e,ne,a,b⟩
      exact ⟨ne,e,a,b⟩
  faces_distinct := faces_distinct M p
  face_nonempty := by
    rintro (f|f)
    · obtain ⟨v,onV⟩ := M.face_nonempty f.val
      exact ⟨.inl v,onV⟩
    · exact ⟨hub,True.intro⟩
  edge_onFace := edge_on M p
  face_incidence := face_incidence M p
  face_connected := face_connected M p
  link_connected v a b := fun ha hb => link_connected M p outside v ha hb
  graph_connected := connected M p
  euler := by
    simp only [← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_unique]
    have old := M.euler
    simp only [← Nat.card_eq_fintype_card] at old
    have rims := rim_card M p
    have outsideCount := unchanged_card (F := F) p
    omega

end NearEuler.FaceCone

#print axioms NearEuler.FaceCone.map
