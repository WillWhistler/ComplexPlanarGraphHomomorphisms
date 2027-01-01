module

public import SymPlGH.Evaluation.Odd.Entrance
public import SymPlGH.Evaluation.Odd.Skeleton
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryCyclicEntrance
public import SymPlGH.Evaluation.Summation.Common
public import SymPlGH.Evaluation.SortedRoots

/-!
# The odd cyclic evaluator from the common evaluation theorem

Theorem 15.1 (Theorem 12.10 is applied to the five statements and the values are multiplied
over components) and Theorem 12.10 (the five hypotheses, with the fourth a program for the
ratio `F(z)/F(z₀)` at a supported reference and the fifth a program for `c F(z₀) S`).

Theorem 12.10 in the form `Summation.CommonEvaluation` asks for ratios of entries, not for
entries: the bit heights of all suffix marginals then follow from the finitely many rays of
the family (`CommonEvaluation.exists_height`), and no height bound on the entries themselves
is needed. This file reads the odd cyclic value through that theorem.

* `oddConnected_of_commonEvaluation`: the five hypotheses of Theorem 12.10 for the value of
  the nonzero connected edgeful inputs of the local palette, read in `L`, give the connected
  solver.
* `SupportPairCommonEvaluationAt C`: the content of Section 15 at one cyclic presentation with
  finite raw type whose field has a conjugation and the square roots `√n`, `n ≤ q`
  (`FramedProductData.ConjugationRoots`; Theorem 15.1 uses `√q`), in the form of Theorem 12.10.
* `valueInFP_of_supportPairCommonEvaluationAt`, `oddCyclicEvaluatorsAtRoots_of_commonEvaluations`:
  the Lemma 15.7 theorem from it, in the form `OddCyclicEvaluatorsAtRoots` consumed by the
  sorted evaluation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {period : ℕ} {L : ExactFieldPresentation}

/-- Write a coordinate vector of `L` in the public value codec. -/
def publicValueProgram (L : ExactFieldPresentation) :
    Program L.K L.K (fieldBits L) (valueBitEncoding L.toValueCodecPresentation) :=
  let basisBits := (PlanarHom.Complexity.numberFieldEncoding L.planarHomBasis).toFinEncoding
  let recode := (PlanarHomFieldAnswerReverse.presentation_to_source_basis_fp L.toValueCodecPresentation
    L.planarHomBasis (LinearMap.id : L.K →ₗ[ℚ] L.K)).toLocalProgram basisBits (fun _ => rfl)
  (SymPlGH.GHStatement.ghFieldAnswerToPublic L).comp recode

/-- **Theorem 15.1, conclusion, through Theorem 12.10.** The five hypotheses of the common
evaluation theorem for the value of the nonzero connected edgeful inputs give the connected
solver. -/
theorem oddConnected_of_commonEvaluation (ι : D.presentation.field.K →ₐ[ℚ] L.K)
    {Context : Type} {contextBits : BitEncoding Context} {d : ℕ}
    (data : CommonEvaluation L (oddContextBits D period ι) contextBits d (oddValue ι)) :
    OddConnectedEvaluation D period ι := by
  obtain ⟨program, exact⟩ := data.exists_program
  let solver := (publicValueProgram L).comp program
  have read : solver.run = oddValue ι := funext fun x => exact x
  change PolytimeComputable _ _ (oddValue ι)
  rw [← read]
  exact solver.polytime

/-- The content of Section 15 at a cyclic presentation with finite raw type, in the form of
Theorem 12.10: from a support pair of its local palette with its flat normalizations, a record
field and the five hypotheses of the common evaluation theorem for the connected value. -/
def SupportPairCommonEvaluationAt {D : FramedProductData P R} {period : ℕ}
    (C : FramedCyclicPresentation D period) : Prop :=
  C.HasFiniteRawType → D.ConjugationRoots →
    ∀ pair : OddSupportPair (FramedCyclicPresentation.localPalette D period),
      pair.left.FlatSupportResources → pair.right.FlatSupportResources →
        ∃ (L : ExactFieldPresentation) (ι : D.presentation.field.K →ₐ[ℚ] L.K) (Context : Type)
          (contextBits : BitEncoding Context) (d : ℕ),
          Nonempty (CommonEvaluation L (oddContextBits D period ι) contextBits d (oddValue ι))

/-- **Theorem 15.1 at finite raw type, through Theorem 12.10.** -/
theorem valueInFP_of_supportPairCommonEvaluationAt {D : FramedProductData P R} {period : ℕ}
    (C : FramedCyclicPresentation D period)
    (tagOne : TwinPhaseCompletionData.HasLocalTagOneWord
      (FramedCyclicPresentation.localPalette D period))
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (evaluate : SupportPairCommonEvaluationAt C) : C.ValueInFP := by
  obtain ⟨pair, left, right⟩ := exists_oddEntrance C tagOne finite
  obtain ⟨L, ι, Context, contextBits, d, ⟨data⟩⟩ := evaluate finite roots pair left right
  exact valueInFP_of_oddConnected C ι (oddConnected_of_commonEvaluation ι data)

end SymPlGH.Evaluation.Odd
