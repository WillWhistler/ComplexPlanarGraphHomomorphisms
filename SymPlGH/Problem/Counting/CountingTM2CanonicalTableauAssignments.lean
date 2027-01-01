module

public import SymPlGH.Problem.Counting.CountingTM2CanonicalBitIndex
public import SymPlGH.Problem.Counting.CountingTM2TransitionRelationCircuit
public import SymPlGH.Problem.Counting.CountingTM2InitialRelationCircuit
public import SymPlGH.Problem.Counting.CountingTM2TargetRowCircuit
public import SymPlGH.Problem.Counting.CountingTM2WholeTableauCorrectness
public import SymPlGH.Problem.Counting.CountingTableauBitEquiv

/-!
# Bijection of old and canonical complete tableau assignments

Reordering every row by the fixed canonical bit palette gives an
equivalence on rectangular raw Boolean tableaux and on complete flat
circuit inputs. The unique-extension theorem transfers
through that equivalence, so the number of satisfying assignments
is unchanged. This is the counting justification for replacing the
old width-dependent wire order in a physical printer.
-/

@[expose] public section

namespace SymPlGH.Problem.TM2CanonicalBitIndex

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2TransitionRelationCircuit
open SymPlGH.Problem.TM2WholeTableauFormula
open SymPlGH.Problem.TM2WholeTableauCorrectness
open SymPlGH.Problem.TableauBitIndex
open SymPlGH.Problem.BooleanExpression

/-- Reorder every row of a rectangular raw tableau independently. -/
noncomputable def Palette.rowsEquiv
    {tm : Turing.FinTM2}
    (palette : Palette tm) (width time : ℕ) :
    (Fin (time + 1) → Fin (rowBits tm width) → Bool) ≃
      (Fin (time + 1) →
        Fin (palette.dimension width) → Bool) where
  toFun rows step := palette.toCanonical width (rows step)
  invFun rows step := palette.toOld width (rows step)
  left_inv := by
    intro rows
    funext step
    simp
  right_inv := by
    intro rows
    funext step
    simp

/-- The rows equivalence converts each row to canonical indices. -/
@[simp] theorem Palette.rowsEquiv_apply
    {tm : Turing.FinTM2}
    (palette : Palette tm) (width time : ℕ)
    (rows : Fin (time + 1) →
      Fin (rowBits tm width) → Bool)
    (step : Fin (time + 1)) :
    palette.rowsEquiv width time rows step =
      palette.toCanonical width (rows step) := rfl

/-- Reorder every row in a complete flat witness/tableau input,
leaving witness bits fixed. -/
noncomputable def Palette.flatEquiv
    {tm : Turing.FinTM2}
    (palette : Palette tm)
    (witnessLength time width : ℕ) :
    (Fin (witnessLength +
      (time + 1) * rowBits tm width) → Bool) ≃
      (Fin (witnessLength +
        (time + 1) * palette.dimension width) → Bool) :=
  ((inputEquiv witnessLength time
    (rowBits tm width)).symm.trans
      (Equiv.prodCongr
        (Equiv.refl (Fin witnessLength → Bool))
        (palette.rowsEquiv width time))).trans
          (inputEquiv witnessLength time
            (palette.dimension width))

/-- The flat equivalence sends an input bit of the tableau to the corresponding input bit at
    canonical indices. -/
@[simp] theorem Palette.flatEquiv_input
    {tm : Turing.FinTM2}
    (palette : Palette tm)
    (witnessLength time width : ℕ)
    (witness : Fin witnessLength → Bool)
    (rows : Fin (time + 1) →
      Fin (rowBits tm width) → Bool) :
    palette.flatEquiv witnessLength time width
        (TableauBitIndex.input witnessLength time
          (rowBits tm width) witness rows) =
      TableauBitIndex.input witnessLength time
        (palette.dimension width) witness
          (palette.rowsEquiv width time rows) := by
  simp [Palette.flatEquiv,
    inputEquiv, Palette.rowsEquiv,
    decodeWitness_input, decodeRows_input]

/-- The transported truth value on canonical flat inputs. The
old formula is used here only to state and prove semantic
comparison, not as the public word that a TM2 must print. -/
noncomputable def Palette.transportEval
    {tm : Turing.FinTM2}
    (palette : Palette tm)
    (witnessLength time width : ℕ)
    (expr : BooleanExpression
      (witnessLength + (time + 1) * rowBits tm width))
    (assignment : Fin (witnessLength +
      (time + 1) * palette.dimension width) → Bool) : Bool :=
  expr.eval
    ((palette.flatEquiv witnessLength time width).symm
      assignment)

/-- On a canonical rectangular assignment, the transported complete
tableau relation has exactly the old truth value on the inverse row
permutation. -/
theorem Palette.transportEval_input
    {tm : Turing.FinTM2}
    (palette : Palette tm)
    (witnessLength time width : ℕ)
    (expr : BooleanExpression
      (witnessLength + (time + 1) * rowBits tm width))
    (witness : Fin witnessLength → Bool)
    (rows : Fin (time + 1) →
      Fin (palette.dimension width) → Bool) :
    palette.transportEval witnessLength time width expr
      (TableauBitIndex.input witnessLength time
        (palette.dimension width) witness rows) =
      expr.eval
        (TableauBitIndex.input witnessLength time
          (rowBits tm width) witness
            ((palette.rowsEquiv width time).symm rows)) := by
  unfold Palette.transportEval
  have hinput := palette.flatEquiv_input
    witnessLength time width witness
      ((palette.rowsEquiv width time).symm rows)
  have hcanonical :
      palette.flatEquiv witnessLength time width
        (TableauBitIndex.input witnessLength time
          (rowBits tm width) witness
            ((palette.rowsEquiv width time).symm rows)) =
      TableauBitIndex.input witnessLength time
        (palette.dimension width) witness rows := by
    simpa only [Equiv.apply_symm_apply] using hinput
  have hinverse := congrArg
    (palette.flatEquiv witnessLength time width).symm
      hcanonical
  simp only [Equiv.symm_apply_apply] at hinverse
  exact congrArg expr.eval hinverse.symm

end SymPlGH.Problem.TM2CanonicalBitIndex
