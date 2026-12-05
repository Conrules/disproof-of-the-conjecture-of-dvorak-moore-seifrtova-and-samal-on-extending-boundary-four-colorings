import NearEuler.Contract
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace NearEuler.Grid

def a : Point := (0,0)
def b : Point := (1,0)
def c : Point := (1,-1)
def d : Point := (2,-1)

def firstPath : Fin 4 → Point := ![a,b,c,d]

private theorem ab : GridAdjacent a b := by decide
private theorem ba : GridAdjacent b a := by decide
private theorem bc : GridAdjacent b c := by decide
private theorem cb : GridAdjacent c b := by decide
private theorem cd : GridAdjacent c d := by decide
private theorem dc : GridAdjacent d c := by decide

private theorem hue_a : gridHue a = 0 := by decide
private theorem hue_b : gridHue b = 1 := by decide
private theorem hue_c : gridHue c = 0 := by decide
private theorem hue_d : gridHue d = 1 := by decide

/-- The three-edge obstruction, followed by the required back-and-forth
traversals, then the reverse three-edge path to close the boundary. -/
def lift (n i : Nat) : Point :=
  if i = 0 then a else
  if i = 1 ∨ i + 1 = n then b else
  if i % 2 = 0 then c else d

theorem lift_first {n : Nat} (atLeast : 6 ≤ n) (i : Fin 4) :
    lift n i.val = firstPath i := by
  fin_cases i <;> simp [lift, firstPath, show 3 ≠ n by omega, show 4 ≠ n by omega]

theorem lift_hue {n : Nat} (even : n % 2 = 0) (i : Nat) :
    gridHue (lift n i) = alternatingHue i := by
  unfold lift alternatingHue
  by_cases h0 : i = 0
  · simp [h0, hue_a]
  · by_cases h1 : i = 1 ∨ i+1 = n
    · have hOdd : ¬ (i % 2 = 0) := by omega
      simp [h0, h1, hOdd, hue_b]
    · by_cases hEven : i % 2 = 0
      · simp [h0, h1, hEven, hue_c]
      · simp [h0, h1, hEven, hue_d]

private theorem steps_without_wrap {n i : Nat} (large : 6 ≤ n) (even : n % 2 = 0)
    (hi : i + 1 < n) : GridAdjacent (lift n i) (lift n (i+1)) := by
  by_cases h0 : i = 0
  · simpa [lift, h0] using ab
  by_cases h1 : i = 1
  · simpa [lift, h1, show 3 ≠ n by omega] using bc
  by_cases lastEdge : i + 2 = n
  · have hEven : i % 2 = 0 := by omega
    simpa [lift, h0, h1, hi.ne, show i+1 ≠ 0 by omega, show i+1 ≠ 1 by omega,
      show i+1+1 = n by omega, hEven] using cb
  · have hn : i + 1 + 1 ≠ n := by omega
    have hNext0 : i + 1 ≠ 0 := by omega
    have hNext1 : i + 1 ≠ 1 := by omega
    by_cases hiEven : i % 2 = 0
    · have hjOdd : ¬ (i + 1) % 2 = 0 := by omega
      simpa [lift, h0, h1, hi.ne, hn, hNext0, hNext1, hiEven, hjOdd] using cd
    · have hjEven : (i + 1) % 2 = 0 := by omega
      simpa [lift, h0, h1, hi.ne, hn, hNext0, hNext1, hiEven, hjEven] using dc

theorem lift_next {n : Nat} (large : 6 ≤ n) (even : n % 2 = 0) (i : Fin n) :
    GridAdjacent (lift n i.val) (lift n (next i).val) := by
  have le : i.val + 1 ≤ n := i.isLt
  change GridAdjacent (lift n i.val) (lift n ((i.val+1)%n))
  rcases lt_or_eq_of_le le with hi | hWrap
  · rw [Nat.mod_eq_of_lt hi]
    exact steps_without_wrap large even hi
  · simpa [hWrap, lift, show i.val ≠ 0 by omega] using ba

def chosenColors (n : Nat) : Fin n → Color := fun i => gridColor (lift n i.val)

theorem chosen_viable {V : Type*} {G : SimpleGraph V} {n : Nat}
    (C : Boundary G n) (h : G.Coloring Hue)
    (large : 6 ≤ n) (even : n % 2 = 0)
    (align : ∀ i : Fin n, h (C.label i) = alternatingHue i.val) :
    Viable C h (chosenColors n) :=
  ⟨fun i => lift n i.val, lift_next large even,
    fun i => (lift_hue even i.val).trans (align i).symm, fun _ => rfl⟩

private theorem all_four : ∀ color : Color, ∃ i : Fin 4,
    gridColor (firstPath i) = color := by decide

/-- The specifically viable coloring cannot extend if the first four
boundary vertices have a common neighbor. -/
theorem blocks_at_common_neighbor {V : Type*} {G : SimpleGraph V} {n : Nat}
    (C : Boundary G n) (large : 6 ≤ n) (z : V)
    (edges : ∀ i : Fin 4, G.Adj z (C.label (i.castLE (by omega : 4 ≤ n)))) :
    ¬ Extends C (chosenColors n) := by
  rintro ⟨f, agrees⟩
  obtain ⟨i, color⟩ := all_four (f z)
  let j : Fin n := i.castLE (by omega : 4 ≤ n)
  have h := (agrees j)
  change f (C.label j) = gridColor (lift n i.val) at h
  rw [lift_first large i, color] at h
  exact (f.valid (edges i)) h.symm

end NearEuler.Grid
