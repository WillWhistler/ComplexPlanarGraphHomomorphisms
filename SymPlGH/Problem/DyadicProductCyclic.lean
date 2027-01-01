module

public import SymPlGH.Problem.ProductOneTableOpen
public import SymPlGH.Problem.RouteSDyadicEntrance
public import SymPlGH.Problem.TwoSorted.TwoSortedWordLabelReduction
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOpenRawType

/-!
# The cyclic entrance for legal words of two-primary marks
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.Bridge SymPlGH.Reduction.Exact
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open scoped Matrix

abbrev V_dyadicProductCyclic (F : ExactFieldPresentation) := valueBitEncoding F.toValueCodecPresentation

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (roots : ProductRootResources P)

local notation "ProductPalette" => productOneTablePresentation P R roots
local notation "ProductGrades" => productOneTableResiduePalette P R roots

set_option backward.isDefEq.respectTransparency false in
/-- The costed forward comparison starts with arbitrary legal words.
The finite product labels retain each original vertex, table and grade
and are followed by the same field, gauge and cyclic comparisons as
singleton inputs. -/
theorem exists_productWordToCyclicFiniteQuery
    {L : ExactFieldPresentation} (embed : P.field.K →ₐ[ℚ] L.K)
    (frame : FramedProductData (Presentation.coefficientExtend ProductPalette embed.toRingHom)
      (ResiduePalette.coefficientExtend (P := ProductPalette) embed.toRingHom ProductGrades)) (period : ℕ)
    (cyclic : FramedCyclicPresentation frame period) :
    Nonempty (StructuredFiniteQuery (residueInputBits R) cyclic.inputBits
      (V_dyadicProductCyclic P.field) (V_dyadicProductCyclic cyclic.field) (residueValue R) cyclic.value) := by
  obtain ⟨inclusion⟩ := exists_singleCoefficientDescentFiniteQuery (P := ProductPalette) embed ProductGrades
  let includeQuery := inclusion.recodeValues (ghFieldAnswerToPublic P.field) (ghPublicAnswerReader L)
    (ghFieldAnswerToPublic_run P.field) (ghPublicAnswerReader_run L)
  obtain ⟨gauge⟩ := frame.exists_forwardSingleResidueFiniteQuery _ _
  let words := (singleToWordResidueFiniteQuery frame.presentation frame.residuePalette).recodeValues
    (ghFieldAnswerToPublic L) (ghPublicAnswerReader L) (ghFieldAnswerToPublic_run L) (ghPublicAnswerReader_run L)
  let localQuery := residueToLocalPeriodFiniteQuery frame.residuePalette period
  obtain ⟨toCyclic⟩ := cyclic.exists_fromLocalFiniteQuery
  exact ⟨toCyclic.comp (localQuery.comp (words.comp (gauge.comp
    (includeQuery.comp (residueToProductOneTableFiniteQuery P R roots)))))⟩

end SymPlGH.TwoSorted
