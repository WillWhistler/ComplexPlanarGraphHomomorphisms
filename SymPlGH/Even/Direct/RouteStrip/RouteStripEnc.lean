module

public import SymPlGH.Even.Direct.Route.RouteFoldBounds
public import SymPlGH.Evaluation.Odd.Record.OptionCodes

/-!
# The code of the turns of the readings of the word subdivisions at the route

See Lemma 14.36, with Lemma 12.4. The labels of the
fold at the route take their values in `Fin (routeFoldR X n)`, above the number of the text labels (`routeFoldR_text`);
a turn of a reading of a word subdivision, a text label or its absence, is coded injectively there (`routeStripEnc`,
`routeStripEnc_injective`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

attribute [local instance] routeFoldGFintype

/-- **The bound of the labels of the fold at the route is above the number of the text labels.** -/
theorem routeFoldR_text (n : ℕ) : textLabelCount (routeTDatum X) + 1 ≤ routeFoldR X n := by
  unfold routeFoldR
  omega

/-- **The code of a turn of a reading of a word subdivision at the route**: a text label `c` as `c + 1`, its absence
as `0`, among the labels of the fold. -/
def routeStripEnc (n : ℕ) : Option (Fin (textLabelCount (routeTDatum X))) → Fin (routeFoldR X n) :=
  optSuccCode (routeFoldR_text X n)

/-- The strip encoding of the route is injective. -/
theorem routeStripEnc_injective (n : ℕ) : Function.Injective (routeStripEnc X n) :=
  optSuccCode_injective (routeFoldR_text X n)

end Route

end SymPlGH.Record.Direct
