module

public import SymPlGH.Problem.Counting.CountingVerifierCanonicalInitialRelationSemantics
public import SymPlGH.Problem.Counting.CountingTM2TransitionRelationCircuit

/-!
# Semantic canonical transition target

The fixed-machine one-step formula can be transported along the
canonical row-coordinate equivalence. This gives a precise semantic
target for a direct physical transition printer.
-/

@[expose] public section

namespace SymPlGH.Problem.VerifierCanonicalTransitionSemantics

open scoped Classical
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2CanonicalBitIndex
open SymPlGH.Problem.VerifierCanonicalInitialBitStreams
open SymPlGH.Problem.VerifierCanonicalExplicitBitList
open SymPlGH.Problem.BooleanExpression

/-- The one-step formula, with each input read at its canonical
row coordinate. This definition is semantic; it does not itself give
a uniform source-to-formula machine. -/
noncomputable def stepBit
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) (bit : BitIndex tm width) :
    BooleanExpression (palette.dimension width) :=
  (TM2TotalStepCircuit.totalStepFormula tm width bit).reindex
    (palette.oldToCanonical width)

/-- The canonical step bit evaluates as the total step formula. -/
theorem stepBit_eval
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) (bit : BitIndex tm width)
    (first : Fin (palette.dimension width) → Bool) :
    (stepBit tm palette width bit).eval first =
      (TM2TotalStepCircuit.totalStepFormula tm width bit).eval
        (palette.toOld width first) := by
  rw [stepBit, reindex_eval]
  rfl

/-- One canonical pair-of-rows equation. -/
noncomputable def transitionBit
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) (bit : BitIndex tm width) :
    BooleanExpression
      (palette.dimension width + palette.dimension width) :=
  equal
    ((stepBit tm palette width bit).reindex
      (Fin.castAdd (palette.dimension width)))
    (.input (Fin.natAdd (palette.dimension width)
      (palette.wire width bit)))

/-- On a pair of rows, the transition bit evaluates to whether the step bit on the first row equals
    the second row at that bit's palette wire. -/
theorem transitionBit_eval
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) (bit : BitIndex tm width)
    (first second : Fin (palette.dimension width) → Bool) :
    (transitionBit tm palette width bit).eval
        (Fin.append first second) =
      decide ((stepBit tm palette width bit).eval first =
        second (palette.wire width bit)) := by
  rw [transitionBit, equal_eval, reindex_eval]
  have hleft :
      Fin.append first second ∘
        Fin.castAdd (palette.dimension width) = first := by
    funext index
    exact Fin.append_left first second index
  rw [hleft]
  change decide (_ = Fin.append first second
    (Fin.natAdd (palette.dimension width)
      (palette.wire width bit))) = _
  rw [Fin.append_right]

/-- The canonical local transition relation in the explicit physical
bit order. -/
noncomputable def formula
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) :
    BooleanExpression
      (palette.dimension width + palette.dimension width) :=
  bigAnd ((bitList tm palette width).map
    (transitionBit tm palette width))

/-- The canonical transition formula holds on two rows exactly when the second is the machine step
    of the first. -/
theorem formula_eval_true_iff
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ)
    (first second : Fin (palette.dimension width) → Bool) :
    (formula tm palette width).eval
        (Fin.append first second) = true ↔
      ∀ bit : BitIndex tm width,
        (stepBit tm palette width bit).eval first =
          second (palette.wire width bit) := by
  rw [formula,
    VerifierCanonicalExplicitBitList.bigAnd_eval_true_iff]
  constructor
  · intro hall bit
    have hterm := hall bit
    rw [transitionBit_eval] at hterm
    exact of_decide_eq_true hterm
  · intro hall bit
    rw [transitionBit_eval]
    exact decide_eq_true (hall bit)

/-- Exact semantic equivalence with the original relation after both
rows are transported back to their old chosen coordinates. -/
theorem formula_iff_old
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ)
    (first second : Fin (palette.dimension width) → Bool) :
    (formula tm palette width).eval
        (Fin.append first second) = true ↔
      (TM2TransitionRelationCircuit.transitionFormula tm width).eval
        (Fin.append (palette.toOld width first)
          (palette.toOld width second)) = true := by
  rw [formula_eval_true_iff,
    TM2TransitionRelationCircuit.transitionFormula_eval_true_iff]
  simp only [stepBit_eval,
    VerifierCanonicalInitialRelationSemantics.toOld_wire]

end SymPlGH.Problem.VerifierCanonicalTransitionSemantics
