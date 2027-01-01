module

public import SymPlGH.Problem.Native.NativeBasedCarrySplitPorts
public import SymPlGH.Problem.NativeRight.NativeRightTailSuffixWeld

/-!
# Weld consecutive original splits at the chosen source

The original suffix has its occupied self-comparison at the same
base as the split that emits it. The weld preserves the preceding
arm and exposes the physical continuation at that exact suffix.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (base : NativeSourceUnit period phasePeriod)

local notation "Label" => RightCarryLabel period phasePeriod
local notation "own" => C.carryRosterAt DL DR base
local notation "enc[" s "]" => (own).encoding s
local notation "roster" => C.basedGeneratorRoster DL DR base
local notation "coupons" => C.numberedBasedGeneratorCoupons DL DR base
local notation "Colour" => Fin q ⊕ Fin q
local notation "emb" => D.presentation.field.complexEmbedding

/-- The exact occupied self-comparison paid on this original named
suffix. -/
def basedCarrySuffixComparison (suffix : Label) :
    MarkedRectangularOperator D.residuePalette (enc[suffix]).word (enc[suffix]).word
      (enc[suffix]).currents (enc[suffix]).currents :=
  (roster).completedSelfComparisonRectangle (coupons) (.inl suffix)

/-- The field factor printed with this same original comparison. -/
def basedCarrySuffixComparisonScale (suffix : Label) : D.presentation.field.K :=
  (roster).completedSelfComparisonRectangleScale (coupons) (.inl suffix)

/-- The embedded table of the based carry suffix comparison is its scale times the ambient
    inclusion composed with its adjoint. -/
theorem basedCarrySuffixComparison_map (suffix : Label) :
    let enc := enc[suffix]
    let _ := enc.finiteIndex
    (C.basedCarrySuffixComparison DL DR base suffix).table.map emb =
      emb (C.basedCarrySuffixComparisonScale DL DR base suffix) • (enc.ambientInclusion * enc.ambientInclusionᴴ) :=
  (roster).completedSelfComparisonRectangle_map (coupons) (.inl suffix)

variable (s : RightCarryLabel.Adjacent period phasePeriod)

local notation "parent" => enc[RightCarryLabel.joined s]
local notation "arm" => enc[s.val.1]
local notation "tail" => enc[s.val.2]

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
