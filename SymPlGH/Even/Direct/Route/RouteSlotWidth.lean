module

public import SymPlGH.Even.Direct.Even.EvenDatumTies
public import SymPlGH.Even.Direct.Route.RouteOpenInputs

/-!
# The slots of an even datum and of the typed datum of the route

Lemma 14.24 (the record frame of `frameSize + 2` slots, sorted by `sort`), read in the labelled frame.

The slots of the datum of an even datum core are those of its frame (`datum_slots`), which the sorts number one for one
(`slotSigma`), so the datum has `frameSize + 2` slots in all (`EvenDatumCore.datum_slotWidth`). In particular the typed
datum of the route has at least two slots (`routeTD_two_le_slotWidth`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Frames
open PlanarCounting.Statement (ExactFieldPresentation)

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **The datum of an even datum core has the slots of its frame**: `frameSize + 2` slots in all, numbered by the sorts
one for one (`slotSigma`). -/
theorem datum_slotWidth : (C.datum f conj).slotWidth = C.frameSize + 2 := by
  show Fintype.card (Σ s, Fin ((C.datum f conj).slots s)) = C.frameSize + 2
  rw [← Fintype.card_fin (C.frameSize + 2)]
  exact Fintype.card_congr ((slotSigma C.sort).trans
    (Equiv.sigmaCongrRight fun s => finCongr (C.datum_slots f conj s).symm)).symm

/-- The datum of an even datum core has at least two slots. -/
theorem two_le_datum_slotWidth : 2 ≤ (C.datum f conj).slotWidth := by
  rw [C.datum_slotWidth f conj]
  omega

end EvenDatumCore

section Route

open SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
open SymPlGH.NativeOwner SymPlGH.Decision.Spaces SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The typed datum of the route has at least two slots**: the slots of the frame of its datum core. -/
theorem routeTD_two_le_slotWidth : 2 ≤ (routeTDatum X).slotWidth :=
  (routeTD X (routeTyping X)).two_le_datum_slotWidth (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)

end Route

end SymPlGH.Record.Direct
