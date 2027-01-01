module

public import SymPlGH.Evaluation.Odd.Outer
public import SymPlGH.Problem.CaiChen.CaiChenRecordWitnessEvaluator
public import SymPlGH.Bridge.PlanarHomFieldAnswerReverse
public import SymPlGH.Problem.AdaptivePublicAnswerWriter

/-!
# The odd cyclic evaluator from the five record obligations

Theorem 15.1 (the five obligations) and Theorem 12.10.

The record of Theorem 15.1 is issued on each nonzero connected edgeful input of the local
palette with coefficients in the record field `L` (`Outer.lean`). Its entries are
read by a program over `L` and its support by a Mal'tsev frame;
`recordEntryWitnessEvaluatorProgram` (Section 12 for direct entries) computes the
assignment sum, and a final program restores the scale.

* `OddRecordDesign`: the programs, fixed with the datum before the input.
* `OddRecordObligations`: the five obligations of Theorem 15.1, each a proposition:
  (i) `value`, (ii) `malTsev` with `marginal`, (iii) `support`, (iv) `height`,
  (v) the `finish` program inside `value`.
* `OddRecordObligations.valueInFP`: the cyclic datum is in FP from these.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.Core
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {period : ℕ} {L : ExactFieldPresentation}

/-- The context of the record: a nonzero connected edgeful legal input (Section 15). -/
abbrev OddContext (D : FramedProductData P R) (period : ℕ)
    (ι : D.presentation.field.K →ₐ[ℚ] L.K) :=
  ResidueNonzeroConnectedInput (recordPalette D period ι)

/-- The bit encoding of `OddContext D period ι`. -/
abbrev oddContextBits (D : FramedProductData P R) (period : ℕ)
    (ι : D.presentation.field.K →ₐ[ℚ] L.K) : BitEncoding (OddContext D period ι) :=
  residueNonzeroConnectedInputBits (recordPalette D period ι)

/-- The coordinate encoding of the record field used by the summation programs. -/
abbrev fieldBits (L : ExactFieldPresentation) : BitEncoding L.K :=
  L.toValueCodecPresentation.bitEncoding

/-- The value of a context: the original graph value read in `L`. -/
abbrev oddValue (ι : D.presentation.field.K →ₐ[ℚ] L.K) (x : OddContext D period ι) : L.K :=
  fieldedValue (recordPresentation D ι) x.val.val.val.val

/-- The executable data of Theorem 15.1, fixed with the datum before the input: the record
alphabet `Fin d` with a fallback letter Lemma 12.1, the Mal'tsev operation of the
numerical family (Lemma 15.19), the entry reader (Section 15), the arity and support
witness (Lemma 15.23), the bit-height constants (Lemmas 15.24 and 15.25, Theorem 12.6) and
the program restoring the scale from the assignment sum (Lemma 15.25; it may return zero
on a zero sum before computing any scale). -/
structure OddRecordDesign (D : FramedProductData P R) (period : ℕ)
    (ι : D.presentation.field.K →ₐ[ℚ] L.K) (d : ℕ) where
  fallback : Fin d
  operation : Fin d → Fin d → Fin d → Fin d
  arity : OddContext D period ι → ℕ
  entry : Program (RecordEntryQuery (OddContext D period ι) d) L.K
    (recordEntryQueryBits (oddContextBits D period ι)) (fieldBits L)
  witness : Program (OddContext D period ι) (List Unit × List (List (Fin d)))
    (oddContextBits D period ι) (physicalTypeSearchSourceEncoding d)
  finish : Program (OddContext D period ι × L.K) L.K
    (prodBitEncoding (oddContextBits D period ι) (fieldBits L)) (fieldBits L)
  heightC : ℕ
  heightE : ℕ

namespace OddRecordDesign

variable {ι : D.presentation.field.K →ₐ[ℚ] L.K} {d : ℕ}

/-- The record table `F` of a context (Lemma 15.18: `F(z) = ζ_α(t_final(z))`). -/
abbrev table (design : OddRecordDesign D period ι d) (x : OddContext D period ι) (a : List (Fin d)) : L.K :=
  design.entry.run (x,a)

/-- The assignment sum `∑_z F(z)`. -/
abbrev recordSum (design : OddRecordDesign D period ι d) (x : OddContext D period ι) : L.K :=
  ∑ a : Fin (design.arity x) → Fin d, design.table x (List.ofFn a)

end OddRecordDesign

/-- The five obligations of Theorem 15.1, as propositions on one design.
`malTsev` and `marginal` are Lemma 15.19 (one numerical family, closed under the
operations of Lemma 12.1, with finitely many rays: `RecordMarginalStructure.of_closedFamily`
produces `marginal` from a closed family); `support` is Lemma 15.23 (the witness is a
Mal'tsev frame of the support, Lemma 15.23); `height` is the bit bound of
Lemmas 15.24 and 15.25 on all suffix marginals (Theorems 12.6 and 15.22, Lemma 15.24); `value`
is Lemma 15.18 with Lemma 15.25: the record identity `Z(G) = q^{n_E/2} ∑_z F(z)` with the scale
restored by `finish`. -/
structure OddRecordObligations (ι : D.presentation.field.K →ₐ[ℚ] L.K) {d : ℕ}
    (design : OddRecordDesign D period ι d) : Prop where
  malTsev : IsMalTsev design.operation
  marginal : RecordMarginalStructure L (oddContextBits D period ι) design.operation design.entry design.arity
  support : ∀ x, IsRecordSupportSource L (oddContextBits D period ι) design.entry design.arity
    (x,design.witness.run x)
  height : RecordMarginalBitHeight L (oddContextBits D period ι) design.entry design.arity
    design.heightC design.heightE
  value : ∀ x, design.finish.run (x,design.recordSum x) = oddValue ι x

namespace OddRecordObligations

variable {ι : D.presentation.field.K →ₐ[ℚ] L.K} {d : ℕ} {design : OddRecordDesign D period ι d}

private abbrev V (L : ExactFieldPresentation) := valueBitEncoding L.toValueCodecPresentation

/-- Write a coordinate vector of `L` in the public value codec. -/
private def toPublic (L : ExactFieldPresentation) : Program L.K L.K (fieldBits L) (V L) :=
  let basisBits := (PlanarHom.Complexity.numberFieldEncoding L.planarHomBasis).toFinEncoding
  let recode := (PlanarHomFieldAnswerReverse.presentation_to_source_basis_fp L.toValueCodecPresentation
    L.planarHomBasis (LinearMap.id : L.K →ₗ[ℚ] L.K)).toLocalProgram basisBits (fun _ => rfl)
  (SymPlGH.GHStatement.ghFieldAnswerToPublic L).comp recode

private theorem toPublic_run (L : ExactFieldPresentation) (z : L.K) : (toPublic L).run z = z := rfl

end OddRecordObligations

end SymPlGH.Evaluation.Odd
