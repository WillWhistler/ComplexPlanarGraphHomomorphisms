module

public import SymPlGH.Problem.OppositeDiamondClassProjector
public import Mathlib.Order.Setoid.Basic

/-!
# Joins and reversal of Hadamard dual relations

Phase constancy on two equivalences is phase constancy on their
join. For a symmetric Hadamard table, the crossing identity puts
every original equivalence into its double dual.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical Matrix

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Duality reverses inclusion of equivalences. -/
theorem hadamardColumnDual_antitone (H : Matrix C C ℂ) (hadamard : H.IsHadamard) :
    Antitone (hadamardColumnDual H hadamard) := by
  intro S T included i j equal a b related
  exact equal a b (included related)

/-- The constancy conditions at a join are exactly the two
constancy conditions on its generators. -/
theorem hadamardColumnDual_sup
    (H : Matrix C C ℂ) (hadamard : H.IsHadamard) (S T : Setoid C) :
    hadamardColumnDual H hadamard (S ⊔ T) =
      hadamardColumnDual H hadamard S ⊓ hadamardColumnDual H hadamard T := by
  ext i j
  constructor
  · intro same
    exact ⟨hadamardColumnDual_antitone H hadamard (le_sup_left : S ≤ S ⊔ T) same,
      hadamardColumnDual_antitone H hadamard (le_sup_right : T ≤ S ⊔ T) same⟩
  · rintro ⟨left,right⟩
    let fibres := Setoid.ker (diamondColumnPhase H j i)
    have leftBound : S ≤ fibres := by
      intro a b equal
      exact left a b equal
    have rightBound : T ≤ fibres := by
      intro a b equal
      exact right a b equal
    exact fun a b same => (sup_le leftBound rightBound) same

/-- Symmetry of the Hadamard table exchanges the two pairs in
the condition defining the dual. -/
theorem le_hadamardColumnDual_dual
    (H : Matrix C C ℂ) (hadamard : H.IsHadamard) (symmetric : ∀ a b, H a b = H b a)
    (classes : Setoid C) : classes ≤ hadamardColumnDual H hadamard (hadamardColumnDual H hadamard classes) := by
  intro a b related i j phase
  have original := phase a b related
  change H a j * star (H a i) = H b j * star (H b i) at original
  change H i b * star (H i a) = H j b * star (H j a)
  rw [symmetric i b, symmetric i a, symmetric j b, symmetric j a]
  calc
    H b i * star (H a i) =
        (H a j * star (H a i)) * (star (H a j) * H b i) := by
      calc
        _ = (H a j * star (H a j)) * (H b i * star (H a i)) := by
          rw [Unitary.mul_star_self_of_mem (hadamard.apply_mem a j), one_mul]
        _ = _ := by ring
    _ = H b j * star (H a j) := by
      rw [original]
      calc
        _ = (H b i * star (H b i)) * (H b j * star (H a j)) := by ring
        _ = _ := by rw [Unitary.mul_star_self_of_mem (hadamard.apply_mem b i),one_mul]

end SymPlGH.TwoSorted
