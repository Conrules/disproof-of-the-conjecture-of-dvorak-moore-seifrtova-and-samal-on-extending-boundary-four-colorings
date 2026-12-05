import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.ZMod.Basic

/-!
The boundary extension problem of Dvořák, Moore, Seifrtová and Šámal,
Conjecture 4. Viability uses exactly the triangular grid and its two labels
from the original paper.
-/

namespace NearEuler

abbrev Color := ZMod 2 × ZMod 2
abbrev Hue := ZMod 3
abbrev Point := Int × Int

def gridHue (p : Point) : Hue := (p.1 + p.2 : Int)

def gridColor (p : Point) : Color := ((p.1 : ZMod 2), (p.2 : ZMod 2))

def gridSteps : List Point := [(1,0), (0,1), (1,1), (-1,0), (0,-1), (-1,-1)]

def GridAdjacent (p q : Point) : Prop := (q.1 - p.1, q.2 - p.2) ∈ gridSteps

instance : DecidableRel GridAdjacent := fun p q =>
  show Decidable ((q.1 - p.1, q.2 - p.2) ∈ gridSteps) from inferInstance

def next {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- An oriented simple boundary cycle. This does not exclude chords. -/
structure Boundary {V : Type*} (G : SimpleGraph V) (n : Nat) where
  label : Fin n ↪ V
  edge : ∀ i, G.Adj (label i) (label (next i))

def Viable {V : Type*} {G : SimpleGraph V} {n : Nat} (C : Boundary G n)
    (h : G.Coloring Hue) (p : Fin n → Color) : Prop :=
  ∃ grid : Fin n → Point,
    (∀ i, GridAdjacent (grid i) (grid (next i))) ∧
    (∀ i, gridHue (grid i) = h (C.label i)) ∧
    (∀ i, gridColor (grid i) = p i)

def Extends {V : Type*} {G : SimpleGraph V} {n : Nat} (C : Boundary G n)
    (p : Fin n → Color) : Prop :=
  ∃ c : G.Coloring Color, ∀ i, c (C.label i) = p i

def alternatingHue (i : Nat) : Hue := if i % 2 = 0 then 0 else 1

end NearEuler
