import NearEuler.PolygonBoundary

namespace NearEuler.FaceCut

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F] {G : SimpleGraph V}

def At (M : SphericalPolygonMap G E F) (e : E) (v : V) : Prop :=
  v = M.source e ∨ v = M.target e

def Arc (M : SphericalPolygonMap G E F) (p : F) (moved : E → Bool) (b : Bool) (v : V) : Prop :=
  ∃ e, At M e v ∧ M.faceEdge p e ∧ moved e = b

def ArcAdj (M : SphericalPolygonMap G E F) (p : F) (moved : E → Bool) (b : Bool) (u v : V) : Prop :=
  ∃ e, u ≠ v ∧ At M e u ∧ At M e v ∧ M.faceEdge p e ∧ moved e = b

/-- Two connected boundary arcs, with precisely their two endpoints shared. -/
structure Cut (M : SphericalPolygonMap G E F) where
  polygon : F
  interior : polygon ≠ M.exterior
  first : V
  last : V
  distinct : first ≠ last
  no_chord : ¬ G.Adj first last
  moved : E → Bool
  meet : ∀ v, (Arc M polygon moved false v ∧ Arc M polygon moved true v) ↔ v = first ∨ v = last
  reach : ∀ b v, Arc M polygon moved b v →
    Relation.ReflTransGen (ArcAdj M polygon moved b) first v

abbrev Edge := E ⊕ Unit
abbrev Face := F ⊕ Unit
def chord : Edge (E := E) := .inr ()

namespace Cut

variable {M : SphericalPolygonMap G E F} (C : Cut M)

def tagged (b : Bool) : Face (F := F) := if b then .inr () else .inl C.polygon

def src : Edge (E := E) → V
  | .inl e => M.source e
  | .inr _ => C.first

def dst : Edge (E := E) → V
  | .inl e => M.target e
  | .inr _ => C.last

def Incident (e : Edge (E := E)) (v : V) : Prop := v = C.src e ∨ v = C.dst e

noncomputable def retag (f : F) (e : E) : Face (F := F) := by
  classical
  exact if f = C.polygon ∧ C.moved e = true then .inr () else .inl f

noncomputable def left : Edge (E := E) → Face (F := F)
  | .inl e => C.retag (M.firstFace e) e
  | .inr _ => C.tagged false

noncomputable def right : Edge (E := E) → Face (F := F)
  | .inl e => C.retag (M.secondFace e) e
  | .inr _ => C.tagged true

def Side (f : Face (F := F)) (e : Edge (E := E)) : Prop :=
  f = C.left e ∨ f = C.right e

theorem side_unchanged {f : F} (h : f ≠ C.polygon) (e : E) :
    C.Side (.inl f) (.inl e) ↔ M.faceEdge f e := by
  classical
  by_cases a : M.firstFace e = C.polygon <;> by_cases b : M.secondFace e = C.polygon <;>
    cases m : C.moved e <;>
      simp [Side,left,right,retag,SphericalPolygonMap.faceEdge,a,b,m,h]

@[simp] theorem chord_side (b : Bool) : C.Side (C.tagged b) chord := by
  cases b <;> simp [Side,left,right,chord,tagged]

theorem chord_not_unchanged {f : F} (h : f ≠ C.polygon) : ¬ C.Side (.inl f) chord := by
  simp [Side,left,right,chord,tagged,h]

theorem side_old (b : Bool) (e : E) :
    C.Side (C.tagged b) (.inl e) ↔ M.faceEdge C.polygon e ∧ C.moved e = b := by
  classical
  have check (f : F) :
      C.tagged b = C.retag f e ↔ f = C.polygon ∧ C.moved e = b := by
    by_cases h : f = C.polygon
    · subst f
      cases b <;> cases m : C.moved e <;> simp [tagged,retag,m]
    · have h' := Ne.symm h
      cases b <;> simp [tagged,retag,h,h']
  simp only [Side,left,right,check,SphericalPolygonMap.faceEdge]
  tauto

theorem faces_distinct (e : Edge (E := E)) : C.left e ≠ C.right e := by
  classical
  rcases e with e | ⟨⟩
  · intro eq
    have distinct := M.faces_distinct e
    by_cases a : M.firstFace e = C.polygon <;> by_cases b : M.secondFace e = C.polygon
    · exact distinct (a.trans b.symm)
    · cases m : C.moved e <;> simp_all [left,right,retag]
    · cases m : C.moved e <;> simp_all [left,right,retag]
    · simp_all [left,right,retag]
  · simp [left,right,tagged]

noncomputable def on (f : Face (F := F)) (v : V) : Prop := by
  classical
  exact match f with
  | .inl f => if f = C.polygon then Arc M C.polygon C.moved false v else M.onFace f v
  | .inr _ => Arc M C.polygon C.moved true v

theorem on_tagged (b : Bool) (v : V) : C.on (C.tagged b) v ↔ Arc M C.polygon C.moved b v := by
  classical
  cases b <;> simp [on,tagged]

theorem on_unchanged {f : F} (h : f ≠ C.polygon) (v : V) : C.on (.inl f) v ↔ M.onFace f v := by
  classical
  simp [on,h]

theorem side_cases (f : Face (F := F)) :
    (∃ b, f = C.tagged b) ∨ ∃ g : F, g ≠ C.polygon ∧ f = .inl g := by
  rcases f with f | ⟨⟩
  · by_cases eq : f = C.polygon
    · exact Or.inl ⟨false,congrArg Sum.inl eq⟩
    · exact Or.inr ⟨f,eq,rfl⟩
  · exact Or.inl ⟨true,rfl⟩

theorem edge_onFace (f : Face (F := F)) (e : Edge (E := E)) (v : V)
    (inc : C.Incident e v) (side : C.Side f e) : C.on f v := by
  rcases C.side_cases f with ⟨b,rfl⟩ | ⟨f,hf,rfl⟩
  · apply (C.on_tagged b v).mpr
    rcases e with e | ⟨⟩
    · exact ⟨e,inc,(C.side_old b e).mp side⟩
    · have on := (C.meet v).mpr inc
      cases b
      · exact on.1
      · exact on.2
  · apply (C.on_unchanged hf v).mpr
    rcases e with e | ⟨⟩
    · exact M.edge_onFace f e v inc ((C.side_unchanged hf e).mp side)
    · exact ((C.chord_not_unchanged hf) side).elim

def graph : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ e : Edge (E := E), C.Incident e a ∧ C.Incident e b
  symm := ⟨fun _ _ ⟨ne,e,ha,hb⟩ => ⟨ne.symm,e,hb,ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem graph_adj {u v : V} :
    C.graph.Adj u v ↔ G.Adj u v ∨ (u = C.first ∧ v = C.last) ∨ (u = C.last ∧ v = C.first) := by
  constructor
  · rintro ⟨ne,(e|⟨⟩),a,b⟩
    · exact Or.inl ((M.graph_edges u v).mpr ⟨e,ne,a,b⟩)
    · rcases a with rfl | rfl <;> rcases b with rfl | rfl
      · exact (ne rfl).elim
      · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
      · exact (ne rfl).elim
  · rintro (original | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · obtain ⟨e,ne,a,b⟩ := (M.graph_edges u v).mp original
      exact ⟨ne,.inl e,a,b⟩
    · exact ⟨C.distinct,chord,Or.inl rfl,Or.inr rfl⟩
    · exact ⟨C.distinct.symm,chord,Or.inr rfl,Or.inl rfl⟩

theorem edges_unique (e e' : Edge (E := E)) (same :
    (C.src e = C.src e' ∧ C.dst e = C.dst e') ∨
    (C.src e = C.dst e' ∧ C.dst e = C.src e')) : e = e' := by
  rcases e with e | ⟨⟩ <;> rcases e' with e' | ⟨⟩
  · exact congrArg Sum.inl (M.edges_unique e e' same)
  · exfalso
    apply C.no_chord
    apply (M.graph_edges C.first C.last).mpr
    rcases same with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨e,C.distinct,Or.inl a.symm,Or.inr b.symm⟩
    · exact ⟨e,C.distinct,Or.inr b.symm,Or.inl a.symm⟩
  · exfalso
    apply C.no_chord
    apply (M.graph_edges C.first C.last).mpr
    rcases same with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨e',C.distinct,Or.inl a,Or.inr b⟩
    · exact ⟨e',C.distinct,Or.inr a,Or.inl b⟩
  · rfl

private theorem split_regular (b : Bool) (v : V) (arc : Arc M C.polygon C.moved b v)
    (notEnd : ¬ (v = C.first ∨ v = C.last)) :
    ∀ e, At M e v → M.faceEdge C.polygon e → C.moved e = b := by
  intro e touch side
  cases moved : C.moved e <;> cases b
  · rfl
  · exact (notEnd ((C.meet v).mp ⟨⟨e,touch,side,moved⟩,arc⟩)).elim
  · exact (notEnd ((C.meet v).mp ⟨arc,⟨e,touch,side,moved⟩⟩)).elim
  · rfl

private theorem split_endpoint (b : Bool) (v : V) (ending : v = C.first ∨ v = C.last) :
    ∃ e : E, ∀ q, (At M q v ∧ M.faceEdge C.polygon q ∧ C.moved q = b) ↔ q = e := by
  have ⟨⟨a,ha,ap,am⟩,⟨d,hd,dp,dm⟩⟩ := (C.meet v).mpr ending
  have distinct : a ≠ d := by
    intro eq
    subst d
    rw [am] at dm
    cases dm
  have on := M.edge_onFace C.polygon a v ha ap
  obtain ⟨x,y,ne,spec⟩ := (M.face_incidence C.polygon v).mp on
  have both (e : E) (touch : At M e v) (side : M.faceEdge C.polygon e) : e = a ∨ e = d := by
    have path := (spec e).mp ⟨touch,side⟩
    have ha' := (spec a).mp ⟨ha,ap⟩
    have hd' := (spec d).mp ⟨hd,dp⟩
    rcases ha' with eq|eq <;> rcases hd' with he|he <;> rcases path with hp|hp
    all_goals first | exact Or.inl (hp.trans eq.symm) | exact Or.inr (hp.trans he.symm) |
      exact (distinct (eq.trans he.symm)).elim
  cases b
  · refine ⟨a,fun q => ⟨fun h => ?_,fun eq => eq.symm ▸ ⟨ha,ap,am⟩⟩⟩
    rcases both q h.1 h.2.1 with eq | rfl
    · exact eq
    · rw [dm] at h
      cases h.2.2
  · refine ⟨d,fun q => ⟨fun h => ?_,fun eq => eq.symm ▸ ⟨hd,dp,dm⟩⟩⟩
    rcases both q h.1 h.2.1 with rfl | eq
    · rw [am] at h
      exact (Bool.false_ne_true h.2.2).elim
    · exact eq

theorem face_incidence (f : Face (F := F)) (v : V) :
    C.on f v ↔ ∃ a b : Edge (E := E), a ≠ b ∧ ∀ e,
      (C.Incident e v ∧ C.Side f e) ↔ e = a ∨ e = b := by
  constructor
  · intro h
    rcases C.side_cases f with ⟨b,rfl⟩ | ⟨f,ne,rfl⟩
    · have h := (C.on_tagged b v).mp h
      by_cases ending : v = C.first ∨ v = C.last
      · obtain ⟨e,one⟩ := C.split_endpoint b v ending
        refine ⟨.inl e,chord,Sum.inl_ne_inr,?_⟩
        rintro (q|dummy)
        · simpa [Incident,src,dst,At,C.side_old,chord] using one q
        · cases dummy
          change ((v = C.first ∨ v = C.last) ∧ C.Side (C.tagged b) chord) ↔ _ ∨ chord = chord
          simp [ending,C.chord_side]
      · obtain ⟨e,hit,face,_⟩ := h
        have atPivot := M.edge_onFace C.polygon e v hit face
        obtain ⟨e₁,e₂,distinct,two⟩ := (M.face_incidence C.polygon v).mp atPivot
        refine ⟨.inl e₁,.inl e₂,fun eq => distinct (Sum.inl.inj eq),?_⟩
        rintro (q|dummy)
        · simp only [C.side_old,Sum.inl.injEq]
          rw [← two q]
          change (At M q v ∧ M.faceEdge C.polygon q ∧ C.moved q = b) ↔ At M q v ∧ M.faceEdge C.polygon q
          have arc := (C.on_tagged b v).mp (show C.on (C.tagged b) v from by assumption)
          exact ⟨fun h' => ⟨h'.1,h'.2.1⟩, fun h' => ⟨h'.1,h'.2,C.split_regular b v arc ending q h'.1 h'.2⟩⟩
        · cases dummy
          simp [Incident,src,dst,ending]
    · have h := (C.on_unchanged ne v).mp h
      obtain ⟨a,b,distinct,two⟩ := (M.face_incidence f v).mp h
      refine ⟨.inl a,.inl b,fun eq => distinct (Sum.inl.inj eq),?_⟩
      rintro (q|dummy)
      · simpa only [C.side_unchanged ne, SphericalPolygonMap.faceEdge, Sum.inl.injEq, Incident,src,dst]
          using two q
      · cases dummy
        change (C.Incident chord v ∧ C.Side (.inl f) chord) ↔ _
        simp only [reduceCtorEq, or_self]
        exact ⟨fun h' => C.chord_not_unchanged ne h'.2, False.elim⟩
  · rintro ⟨e,_,_,spec⟩
    have ⟨inc,side⟩ := (spec e).mpr (Or.inl rfl)
    exact C.edge_onFace f e v inc side

def faceAdj (f : Face (F := F)) (u v : V) : Prop :=
  ∃ e, u ≠ v ∧ C.Incident e u ∧ C.Incident e v ∧ C.Side f e

private theorem reverseFace {f : Face (F := F)} {u v : V}
    (path : Relation.ReflTransGen (C.faceAdj f) u v) :
    Relation.ReflTransGen (C.faceAdj f) v u := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨e,ne,h₁,h₂,side⟩ := edge
    exact ih.head ⟨e,ne.symm,h₂,h₁,side⟩

theorem face_connected (f : Face (F := F)) {u v : V} (hu : C.on f u) (hv : C.on f v) :
    Relation.ReflTransGen (C.faceAdj f) u v := by
  rcases C.side_cases f with ⟨b,rfl⟩ | ⟨f,ne,rfl⟩
  · have follows {u v : V} (h : Relation.ReflTransGen (ArcAdj M C.polygon C.moved b) u v) :
        Relation.ReflTransGen (C.faceAdj (C.tagged b)) u v := by
      induction h with
      | refl => exact .refl
      | tail _ edge ih =>
        obtain ⟨e,ne,h₁,h₂,hf,hm⟩ := edge
        exact ih.tail ⟨.inl e,ne,h₁,h₂,(C.side_old b e).mpr ⟨hf,hm⟩⟩
    have lift (w : V) (hw : C.on (C.tagged b) w) :=
      follows (C.reach b w ((C.on_tagged b w).mp hw))
    exact (C.reverseFace (lift u hu)).trans (lift v hv)
  · have path := M.face_connected f ((C.on_unchanged ne u).mp hu) ((C.on_unchanged ne v).mp hv)
    clear hu hv
    induction path with
    | refl => exact .refl
    | tail _ edge ih =>
      obtain ⟨e,h,a,b,side⟩ := edge
      exact ih.tail ⟨.inl e,h,a,b,(C.side_unchanged ne e).mpr side⟩

def link (v : V) : SimpleGraph (Edge (E := E) ⊕ Face (F := F)) :=
  linkGraph (fun e f => C.Incident e v ∧ C.Side f e)

private def oldLink (v : V) : SimpleGraph (E ⊕ F) :=
  linkGraph (fun e f => At M e v ∧ M.faceEdge f e)

private noncomputable def liftNode (v : V) : E ⊕ F → Edge (E := E) ⊕ Face (F := F) := by
  classical
  exact fun x => match x with
  | .inl e => .inl (.inl e)
  | .inr f => if f = C.polygon then
      if v = C.first ∨ v = C.last then .inl chord
      else .inr (C.tagged (decide (Arc M C.polygon C.moved true v)))
    else .inr (.inl f)

private theorem oldLink_lift (v : V) {a b : E ⊕ F} (edge : (oldLink (M := M) v).Adj a b) :
    (C.link v).Reachable (C.liftNode v a) (C.liftNode v b) := by
  have directional (e : E) (f : F) (inc : At M e v) (side : M.faceEdge f e) :
      (C.link v).Reachable (C.liftNode v (.inl e)) (C.liftNode v (.inr f)) := by
    classical
    by_cases eq : f = C.polygon
    · subst f
      have first : (C.link v).Adj (.inl (.inl e)) (.inr (C.tagged (C.moved e))) :=
        ⟨inc,(C.side_old (C.moved e) e).mpr ⟨side,rfl⟩⟩
      by_cases ending : v = C.first ∨ v = C.last
      · have second : (C.link v).Adj (.inr (C.tagged (C.moved e))) (.inl chord) :=
          ⟨ending,C.chord_side (C.moved e)⟩
        simpa [liftNode,ending] using first.reachable.trans second.reachable
      · have eq : decide (Arc M C.polygon C.moved true v) = C.moved e := by
          cases flag : C.moved e
          · have no : ¬ Arc M C.polygon C.moved true v := fun h =>
              ending ((C.meet v).mp ⟨⟨e,inc,side,flag⟩,h⟩)
            simp [no]
          · simp [show Arc M C.polygon C.moved true v from ⟨e,inc,side,flag⟩]
        simpa [liftNode,ending,eq] using first.reachable
    · have first : (C.link v).Adj (.inl (.inl e)) (.inr (.inl f)) :=
        ⟨inc,(C.side_unchanged eq e).mpr side⟩
      simpa [liftNode,eq] using first.reachable
  rcases a with e | f <;> rcases b with e' | f'
  · exact edge.elim
  · exact directional e f' edge.1 edge.2
  · exact (directional e' f edge.1 edge.2).symm
  · exact edge.elim

private theorem oldLink_covers (v : V) (q : Edge (E := E) ⊕ Face (F := F))
    (hq : q ∈ (C.link v).support) : ∃ a : E ⊕ F, a ∈ (oldLink (M := M) v).support ∧
      (C.link v).Reachable (C.liftNode v a) q := by
  classical
  obtain ⟨a,edge⟩ := hq
  rcases q with (e|⟨⟩) | f
  · rcases a with a | a
    · exact edge.elim
    · exact ⟨.inl e,⟨.inr (M.firstFace e),edge.1,Or.inl rfl⟩,.rfl⟩
  · rcases a with a | a
    · exact edge.elim
    · have ending : v = C.first ∨ v = C.last := edge.1
      obtain ⟨e,inc,side,_⟩ := ((C.meet v).mpr ending).1
      exact ⟨.inr C.polygon,⟨.inl e,inc,side⟩,by simp [liftNode,ending,chord]⟩
  · rcases C.side_cases f with ⟨b,rfl⟩ | ⟨f,ne,rfl⟩
    · rcases a with e | a
      · by_cases ending : v = C.first ∨ v = C.last
        · obtain ⟨d,inc,side,_⟩ := ((C.meet v).mpr ending).1
          have chordAdj : (C.link v).Adj (.inl chord) (.inr (C.tagged b)) := ⟨ending,C.chord_side b⟩
          exact ⟨.inr C.polygon,⟨.inl d,inc,side⟩, by simpa [liftNode,ending] using chordAdj.reachable⟩
        · have arc := (C.on_tagged b v).mp (C.edge_onFace _ _ _ edge.1 edge.2)
          obtain ⟨d,inc,side,flag⟩ := arc
          have choose : decide (Arc M C.polygon C.moved true v) = b := by
            cases b
            · have no : ¬ Arc M C.polygon C.moved true v := fun h =>
                ending ((C.meet v).mp ⟨⟨d,inc,side,flag⟩,h⟩)
              simp [no]
            · simp [show Arc M C.polygon C.moved true v from ⟨d,inc,side,flag⟩]
          exact ⟨.inr C.polygon,⟨.inl d,inc,side⟩,by simp [liftNode,ending,choose]⟩
      · exact edge.elim
    · rcases a with (e|⟨⟩) | a
      · exact ⟨.inr f,⟨.inl e,edge.1,(C.side_unchanged ne e).mp edge.2⟩, by simp [liftNode,ne]⟩
      · exact ((C.chord_not_unchanged ne) edge.2).elim
      · exact edge.elim

theorem link_connected (v : V) {a b : Edge (E := E) ⊕ Face (F := F)}
    (ha : a ∈ (C.link v).support) (hb : b ∈ (C.link v).support) : (C.link v).Reachable a b := by
  obtain ⟨x,hx,ax⟩ := C.oldLink_covers v a ha
  obtain ⟨y,hy,by'⟩ := C.oldLink_covers v b hb
  obtain ⟨walk⟩ := M.link_connected v x y hx hy
  have lift {u w : E ⊕ F} (path : (oldLink (M := M) v).Walk u w) :
      (C.link v).Reachable (C.liftNode v u) (C.liftNode v w) := by
    induction path with
    | nil => exact .rfl
    | cons edge rest ih => exact (C.oldLink_lift v edge).trans ih
  exact ax.symm.trans ((lift walk).trans by')

/-- Adding the chord between the ends of the arcs and splitting the polygon
into two preserves the spherical polygon map. -/
noncomputable def map : SphericalPolygonMap C.graph (Edge (E := E)) (Face (F := F)) where
  exterior := .inl M.exterior
  source := C.src
  target := C.dst
  firstFace := C.left
  secondFace := C.right
  onFace := C.on
  ends_distinct := by rintro (e|⟨⟩); exact M.ends_distinct e; exact C.distinct
  edges_unique := C.edges_unique
  graph_edges u v := by
    constructor
    · rintro ⟨ne,e,a,b⟩
      exact ⟨e,ne,a,b⟩
    · rintro ⟨e,ne,a,b⟩
      exact ⟨ne,e,a,b⟩
  faces_distinct := C.faces_distinct
  face_nonempty := by
    intro f
    rcases C.side_cases f with ⟨b,rfl⟩ | ⟨f,ne,rfl⟩
    · have a := (C.meet C.first).mpr (Or.inl rfl)
      exact ⟨C.first,(C.on_tagged b C.first).mpr (by cases b; exact a.1; exact a.2)⟩
    · obtain ⟨v,onV⟩ := M.face_nonempty f
      exact ⟨v,(C.on_unchanged ne v).mpr onV⟩
  edge_onFace := C.edge_onFace
  face_incidence := C.face_incidence
  face_connected := C.face_connected
  link_connected v _ _ := C.link_connected v
  graph_connected := by
    apply M.graph_connected.mono
    exact fun _ _ adj => C.graph_adj.mpr (Or.inl adj)
  euler := by
    simp only [Fintype.card_sum,Fintype.card_unit]
    have h := M.euler
    omega

end Cut

end NearEuler.FaceCut

#print axioms NearEuler.FaceCut.Cut.map
