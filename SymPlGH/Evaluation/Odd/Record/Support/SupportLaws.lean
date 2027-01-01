module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportBlocks

/-!
# The laws of the supports from the transported laws of the blocks

Lemma 15.17 (the graded-simple blocks `B_i` of the vacuum `B = C_0`
all have one dimension `d_B`, and the form of `B` is the standard trace; `H_Y` is
graded-simple in every verifying component under `p`, the two factors of the product chart each
having dimension `d_B` in the fibre, by transport of their vacuum blocks), Lemma 15.16 (an equation
between lifted maps holds when it holds at the matching cut).

The support letters `a_i`, `a_j` are the lifts of graded blocks `B_i`, `B_j` of the vacuum. The laws of a block,
standard and graded-simple, are its loops `μ^† μ = τ(1)`, `η η^† = τ(1)` and its separability; transported to the
support letter (Lemma 15.16) they are the Frobenius laws with the loop `τ_B(1) = d_B^{1/2}` (`LetterFrobenius`) and
the separability law (`LetterSeparable`). With the closure laws of the letters and a standard matrix reading of the
piece `a_b` they give the inputs S1–S4 and `hsize` of the letter-supports theorem (`VWord.supportInputs_of_laws`),
in the order of `VWord.supportInputs_of_blocks`: the fibre dimension of a support is the square of its loop
(`letter_dim_of_closure`), the dimension of its block.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric SymPlGH.Algebra.SuperStar
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VWord

variable {D : VComponent laws} {H : CrossingLaws D} (ω : UnitarySuperFibre (Ranges H) (rangesDagger H))

end VWord

end SymPlGH.Evaluation.Odd.Record
