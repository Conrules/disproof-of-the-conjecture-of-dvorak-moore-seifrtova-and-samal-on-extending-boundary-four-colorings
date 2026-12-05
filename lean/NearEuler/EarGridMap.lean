import NearEuler.EarGridBase
import NearEuler.InflationGeometry

noncomputable section

namespace NearEuler.EarGrid

open EarStrip

variable (P : Parameters)

abbrev cut := EarGridBase.splitData P
abbrev M₀ := (cut P).map
abbrev short : FaceCut.Face (F := P.Face) := (cut P).tagged false
abbrev middle : FaceCut.Face (F := P.Face) := (cut P).tagged true
abbrev long : FaceCut.Face (F := P.Face) := .inl P.wideFace

private theorem short_bounded : (M₀ P).exterior ≠ short P := by
  intro eq
  cases eq

private theorem long_bounded : (M₀ P).exterior ≠ long P := by
  intro eq
  cases eq

abbrev M₁ := FaceCone.map (M₀ P) (short P) (short_bounded P)

private theorem long_ne_short : long P ≠ short P := by
  intro eq
  cases eq

abbrev long₁ : FaceCone.Face (M₀ P) (short P) := .inl ⟨long P, long_ne_short P⟩

private theorem long₁_bounded : (M₁ P).exterior ≠ long₁ P := by
  intro eq
  exact long_bounded P (congrArg Subtype.val (Sum.inl.inj eq))

abbrev M₂ := FaceCone.map (M₁ P) (long₁ P) (long₁_bounded P)

abbrev BaseV := (P.Vertex ⊕ Unit) ⊕ Unit
abbrev BaseE := FaceCone.Edge (M₁ P) (long₁ P)
abbrev BaseF := FaceCone.Face (M₁ P) (long₁ P)

def vertex (v : P.Vertex) : BaseV P := .inl (.inl v)
def edge (e : P.Edge) : BaseE P := .inl (.inl (.inl e))
def bar : BaseE P := .inl (.inl FaceCut.chord)

theorem vertex_injective : Function.Injective (vertex P) :=
  fun _ _ eq => Sum.inl.inj (Sum.inl.inj eq)

def face (f : P.Face) (s : f ≠ P.smallFace) (l : f ≠ P.wideFace) : BaseF P :=
  .inl ⟨.inl ⟨.inl f, fun eq => s (Sum.inl.inj eq)⟩,
    fun eq => l (Sum.inl.inj (congrArg Subtype.val (Sum.inl.inj eq)))⟩

def middleFace : BaseF P :=
  .inl ⟨.inl ⟨middle P, by simp [FaceCut.Cut.tagged]⟩,
    by simp [long₁, FaceCut.Cut.tagged]⟩

private def color : BaseV P → ℕ
  | .inl (.inl v) => P.parity v
  | _ => 0

private def height : BaseV P → ℕ
  | .inl (.inl v) => P.height v
  | _ => 0

private theorem color_lt (v : BaseV P) : color P v < 2 := by
  rcases v with ((v|⟨⟩)|⟨⟩)
  · exact P.parity_lt v
  · change 0 < 2; decide
  · change 0 < 2; decide

private theorem height_le (v : BaseV P) : height P v ≤ P.spineLength := by
  rcases v with ((v|⟨⟩)|⟨⟩)
  · rcases v with i|(i|⟨j,i⟩)
    · exact Nat.zero_le _
    · exact (min_le_right _ _).trans (Nat.sub_le ..)
    · have bound := P.attach_bound j
      change P.attach j ≤ 2 * P.span + 1
      omega
  · exact Nat.zero_le _
  · exact Nat.zero_le _

def extra (e : BaseE P) : ℕ :=
  match e with
  | .inl (.inl (.inl _)) => 0
  | .inl (.inl (.inr _)) => 2
  | _ => 2 * (P.spineLength + P.perimeter + 1) +
      if color P ((M₂ P).source e) = color P ((M₂ P).target e) then 1 else 0

@[simp] theorem extra_old (e : P.Edge) : extra P (edge P e) = 0 := rfl
@[simp] theorem extra_bar : extra P (bar P) = 2 := rfl

theorem extra_first_spoke (v : FaceCone.RimVertex (M₀ P) (short P)) :
    P.perimeter < extra P (.inl (.inr v)) := by
  simp only [extra]
  split <;> omega

theorem extra_second_spoke (v : FaceCone.RimVertex (M₁ P) (long₁ P)) :
    P.perimeter < extra P (.inr v) := by
  simp only [extra]
  split <;> omega

abbrev H := EdgeInflation.graph (M₂ P) (extra P)
abbrev S := EdgeInflation.map (M₂ P) (extra P)
abbrev V := EdgeInflation.Vertex (V := BaseV P) (extra P)
abbrev E := EdgeInflation.Edge (extra P)

def old (v : P.Vertex) : V P := .inl (vertex P v)

theorem old_injective : Function.Injective (old P) :=
  fun _ _ eq => vertex_injective P (Sum.inl.inj eq)

theorem old_adj {u v : P.Vertex} (adj : P.graph.Adj u v) : (H P).Adj (old P u) (old P v) := by
  obtain ⟨e,ne,a,b⟩ := (P.spherical.graph_edges u v).mp adj
  apply (EdgeInflation.adj_old (M₂ P) (extra P)).mpr
  refine ⟨edge P e, rfl, ?_⟩
  rcases a with a|a <;> rcases b with b|b <;>
    first | exact (ne (a.trans b.symm)).elim | exact Or.inl ⟨congrArg (vertex P) a, congrArg (vertex P) b⟩ |
      exact Or.inr ⟨congrArg (vertex P) a, congrArg (vertex P) b⟩

def boundary : Boundary (H P) P.perimeter where
  label := ⟨old P ∘ P.rim, (old_injective P).comp P.outer.label.injective⟩
  edge i := old_adj P (P.outer.edge i)

private theorem endParity (e : BaseE P) :
    color P ((M₂ P).target e) % 2 =
      (color P ((M₂ P).source e) + extra P e + 1) % 2 := by
  rcases e with ((e|q)|v)|v
  · have ne := P.parity_adj ((P.spherical.graph_edges _ _).mpr
      ⟨e,P.source_ne_target e,Or.inl rfl,Or.inr rfl⟩)
    have a := P.parity_lt (P.source e)
    have b := P.parity_lt (P.target e)
    change P.parity (P.target e) % 2 = (P.parity (P.source e) + 0 + 1) % 2
    omega
  · cases q
    change P.parity P.finish % 2 = (P.parity P.start + extra P (bar P) + 1) % 2
    simp [Parameters.parity,Parameters.start,Parameters.finish,Parameters.rim]
  · have a := color_lt P ((M₂ P).source (.inl (.inr v)))
    have b := color_lt P ((M₂ P).target (.inl (.inr v)))
    simp only [extra]
    split <;> omega
  · have a := color_lt P ((M₂ P).source (.inr v))
    have b := color_lt P ((M₂ P).target (.inr v))
    simp only [extra]
    split <;> omega

theorem bipartite : (H P).IsBipartite :=
  EdgeInflation.bipartite_of_parity (M₂ P) (extra P) (color P) (endParity P)

private theorem length_height (e : BaseE P) :
    height P ((M₂ P).source e) ≤ height P ((M₂ P).target e) + extra P e + 1 ∧
    height P ((M₂ P).target e) ≤ height P ((M₂ P).source e) + extra P e + 1 := by
  rcases e with ((e|⟨⟩)|v)|v
  · have adj := (P.spherical.graph_edges _ _).mpr
      ⟨e,P.source_ne_target e,Or.inl rfl,Or.inr rfl⟩
    exact ⟨P.height_adj adj.symm,P.height_adj adj⟩
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · have a := height_le P ((M₂ P).source (.inl (.inr v)))
    have b := height_le P ((M₂ P).target (.inl (.inr v)))
    simp only [extra]
    split <;> omega
  · have a := height_le P ((M₂ P).source (.inr v))
    have b := height_le P ((M₂ P).target (.inr v))
    simp only [extra]
    split <;> omega

theorem height_walk {u v : P.Vertex} (w : (H P).Walk (old P u) (old P v)) :
    P.height v ≤ P.height u + w.length :=
  EdgeInflation.profile_walk (M₂ P) (extra P) (height P) (length_height P) w

end NearEuler.EarGrid

#print axioms NearEuler.EarGrid.bipartite
#print axioms NearEuler.EarGrid.height_walk
