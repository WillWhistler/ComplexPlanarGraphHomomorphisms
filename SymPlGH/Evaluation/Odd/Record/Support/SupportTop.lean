module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportAssembly
public import SymPlGH.Evaluation.Odd.Record.Support.SupportGram
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import SymPlGH.Evaluation.Symmetric.SeparabilityOpposite
public import SymPlGH.Evaluation.Symmetric.FrobeniusTrace
public import SymPlGH.Tensor.Symmetry.CurlBalance
public import Mathlib.CategoryTheory.Monoidal.Mon
public import SymPlGH.Evaluation.Odd.Record.Support.SupportMate
public import SymPlGH.Algebra.SuperStar.MatrixSuperalgebra
public import SymPlGH.Evaluation.Odd.Record.Support.SupportSepReading
public import SymPlGH.Evaluation.Odd.Record.Support.SupportDimReading
public import SymPlGH.Evaluation.Odd.Record.LetterClosureRanges
public import SymPlGH.Evaluation.Odd.Record.Support.SupportRangesCross
public import SymPlGH.Evaluation.Odd.Record.Support.SupportRangesUnit
public import SymPlGH.Evaluation.Odd.Record.Support.SupportMateLeft
public import SymPlGH.Evaluation.Odd.Record.Support.SupportMateRight

/-!
# The supports of the letter algebra of a selected piece

See Section 15.

At a verification component over the datum with the wire adjoined, the letter algebra `H = X[a_b]` of a selected
piece over `b` has the supports `T_i = X[a_i]`, `T_j = X[a_j]` at the pieces of the left and right support letters
over `V^v` and `V`, with the algebra maps `ψ_i`, `ψ_j` the lifts of the diagrams reading as the inclusions of the
fused wire letters times the scales `s_i`, `s_j` of the support pieces, the left one cut by the left support,
`a_b` of scale one (`VWord.letterSupportsOfPieces`): the letter algebra of a support piece has the product multiplied
by its scale and the unit divided by it (Lemma 15.17). The inputs:

* the record data of the pieces: the base letters, the projections and passages at `a_j`, `a_i`, the readings of the
  two diagrams, the units of the two support letters carried to the unit of the piece cut by its projection
  (`LeftUnit`, `RightUnit`), and the passages of the support letter with their cable laws (Section 15), unitary on
  the range of its projection and carrying its compressed unit past `V^v` (`SupportPassages.UnitFlip`);
* the laws of the supports as letter algebras at the blocks (Lemma 15.17): standard loops `δ_x`, separability and
  fibre dimension `d_B = spin a_b`; the fibre dimension `d_B²` and the unit norm `δ_i δ_j` of `H` (Section 15).

The mate relations of `ψ_i` and `ψ_j` with the copairings (Lemma 15.17) are `VWord.psiL_ranges_copair` and
`VWord.psiR_ranges_copair`. The twists are the curls of the Frobenius cups (`frobCurl`); the twisted traces, the
evenness of the chart, the closure laws, the separability constants (equal to one), the sizes and the surjectivity of
the chart are derived.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws}

section General

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

end General

namespace VWord

variable {D : VComponent (adjoinWire_laws laws hW)} (H : CrossingLaws D)

end VWord

end SymPlGH.Evaluation.Odd.Record
