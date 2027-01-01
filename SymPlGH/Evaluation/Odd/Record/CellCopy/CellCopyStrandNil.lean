module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassage
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyAssoc
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The transported passage of the strand through the empty word

The passage of the strand of the lift through the empty word is the unitor comparison, whose transport is the
transported identity of the lift read through the coordinates of the unit (`copyUnitCoords`); the same holds for the
adjoint passage.
-/

@[expose] public section



noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FVacY
  Notation.FObjY Notation.LObjY Notation.EActY

section Base


/-- The passage of the strand of the lift through the empty word is the unitor comparison. -/
theorem copyStrandPassF_nil_hom (x : Bool) :
    copyStrandPassF Y x (𝟙_ (Detectors.Alpha.AWords (FObjY))) =
      (ρ_ (copyLiftLetter Y x)).hom ≫ (λ_ (copyLiftLetter Y x)).inv :=
  (copyStrand Y x).unit

/-- The transport of the passage through the empty word is the transport of the unitor comparison. -/
theorem copyTransport_strandPass_nil_unitors (x : Bool) :
    copyTransport Y (copyStrandPassF Y x (𝟙_ (Detectors.Alpha.AWords (FObjY)))) =
      copyTransport Y ((ρ_ (copyLiftLetter Y x)).hom ≫ (λ_ (copyLiftLetter Y x)).inv) := by
  have h := copyStrandPassF_nil_hom Y x
  exact copyTransport_congr_hom Y (f := copyStrandPassF Y x (𝟙_ (Detectors.Alpha.AWords (FObjY))))
    (g := (ρ_ (copyLiftLetter Y x)).hom ≫ (λ_ (copyLiftLetter Y x)).inv) (congrArg InducedCategory.Hom.hom h)

/-- The transport of the unitor comparison is the transport of the right unitor. -/
theorem copyTransport_rightUnitor_leftInv (x : Bool) :
    copyTransport Y ((ρ_ (copyLiftLetter Y x)).hom ≫ (λ_ (copyLiftLetter Y x)).inv) =
      copyTransport Y (ρ_ (copyLiftLetter Y x)).hom :=
  copyTransport_comp_leftUnitor_inv Y (copyLiftLetter Y x)
    (copyLiftLetter Y x ⊗ 𝟙_ (Detectors.Alpha.AWords (FObjY))) (ρ_ (copyLiftLetter Y x)).hom

end Base

end RNatCell

end SymPlGH.Evaluation.Odd.Record
