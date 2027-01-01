module

public import SymPlGH.Evaluation.Odd.Components
public import SymPlGH.Problem.Cyclic.CyclicUnitaryNormalization
public import SymPlGH.Problem.Cyclic.CyclicFramedPresentation
public import SymPlGH.Problem.RouteSAssembly

/-!
# The outer conversion of the odd cyclic evaluator

Lemma 15.7 (the cyclic query, the passage to the local
palette, zero states, isolated vertices and the product over components) and
Theorem 15.1 (conclusion).

The record of Theorem 15.1 is read in a fixed number field `L` containing the original
field (the square root of `q` of Lemma 15.25 and the algebraic coordinates of
Lemma 15.24, chosen with the datum by Lemma 17.29). This file reduces
`C.ValueInFP` to a polynomial-time solver on the connected edgeful inputs with
nonzero states of the local palette with coefficients extended to `L`. No parity
condition is used: the passage from the cyclic query to the local palette is
`C.toLocalFiniteQuery`, the field descent is `exists_residueCoefficientDescentFiniteQuery`,
and the components are routed by `residueValue_polytime_of_nonzeroConnected`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Reduction.Exact
open SymPlGH.GHStatement (ghFieldAnswerToPublic ghPublicAnswerReader ghFieldAnswerToPublic_run
  ghPublicAnswerReader_run)

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {period : ℕ}

/-- The local palette of the cyclic datum with its coefficients read in `L`. -/
abbrev recordPalette (D : FramedProductData P R) (period : ℕ) {L : ExactFieldPresentation}
    (ι : D.presentation.field.K →ₐ[ℚ] L.K) :=
  (FramedCyclicPresentation.localPalette D period).coefficientExtend ι.toRingHom

/-- The presentation of `recordPalette`. -/
abbrev recordPresentation (D : FramedProductData P R) {L : ExactFieldPresentation}
    (ι : D.presentation.field.K →ₐ[ℚ] L.K) :=
  D.presentation.coefficientExtend ι.toRingHom

/-- The connected evaluation problem the odd record solves (Lemma 15.18: a connected
input with at least one edge; zero states are settled before). -/
abbrev OddConnectedEvaluation (D : FramedProductData P R) (period : ℕ) {L : ExactFieldPresentation}
    (ι : D.presentation.field.K →ₐ[ℚ] L.K) :=
  PolytimeComputable (residueNonzeroConnectedInputBits (recordPalette D period ι))
    (valueBitEncoding L.toValueCodecPresentation)
    (fun x => fieldedValue (recordPresentation D ι) x.val.val.val.val)

/-- **Outer conversion (odd).** (Lemma 15.7): a polynomial-time evaluator on the nonzero
connected edgeful inputs of the local palette, read in any coefficient field `L`, gives the
cyclic value in FP. -/
theorem valueInFP_of_oddConnected (C : FramedCyclicPresentation D period)
    {L : ExactFieldPresentation} (ι : D.presentation.field.K →ₐ[ℚ] L.K)
    (solve : OddConnectedEvaluation D period ι) : C.ValueInFP := by
  have extended := residueValue_polytime_of_nonzeroConnected (recordPalette D period ι) solve
  obtain ⟨descent⟩ := exists_residueCoefficientDescentFiniteQuery ι
    (FramedCyclicPresentation.localPalette D period)
  let recoded := descent.recodeValues (ghFieldAnswerToPublic D.presentation.field)
    (ghPublicAnswerReader L) (ghFieldAnswerToPublic_run D.presentation.field) (ghPublicAnswerReader_run L)
  exact C.toLocalFiniteQuery.fp_of_targetFP (recoded.fp_of_targetFP extended)

end SymPlGH.Evaluation.Odd
