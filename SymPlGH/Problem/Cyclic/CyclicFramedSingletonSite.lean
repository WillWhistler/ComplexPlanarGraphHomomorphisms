module

public import SymPlGH.Problem.SingletonSquareOpenedSite
public import SymPlGH.Problem.Cyclic.CyclicFramedSignedReader
public import SymPlGH.Problem.SingletonSquareColours
public import SymPlGH.Problem.BlackFace.BlackFaceFineCyclicHadamard

/-!
# Read the actual marked cyclic singleton site

A width-one square chart reduces the work vector to one original
colour. The fixed cyclic roots and splitters then expose the four
ordered ports of every arm and corner with an exact nonzero factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.Record SymPlGH.Record.CheckerboardSiteCoupon
open SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry
local notation "one[" x "]" => (fun _ : Fin 1 => x)
private abbrev gradeTwo := ((2 : ℕ) : (localPalette D entry).PortCurrent)
private abbrev eqScale : D.presentation.field.K := ((q : D.presentation.field.K)^2)^2
private abbrev Left := (Nat.gcd_dvd_left D.leftFramedOrder entry).trans C.leftDivides
private abbrev Right := (Nat.gcd_dvd_left D.rightFramedOrder entry).trans C.rightDivides

private theorem unchanged (x y : Fin q) : D.presentation.block x y = (1 : D.presentation.field.K) * (RingHom.id D.presentation.field.K) (D.presentation.block x y) :=
  (one_mul _).symm

private abbrev leftSplit (k : Fin C.tagPeriod) :=
  checkerboardCyclicLeftSplitter Local C.tagPeriod C.two_le (Left C) (Right C) (grade := -gradeTwo) rfl k.val

private abbrev rightSplit (k : Fin C.tagPeriod) :=
  checkerboardCyclicRightSplitter Local C.tagPeriod C.two_le (Left C) (Right C) (grade := -gradeTwo) rfl k.val

variable (positive : 0 < q) (conj : D.presentation.field.K →+* D.presentation.field.K)
    (compatible : ∀ x, D.presentation.field.complexEmbedding (conj x) = star (D.presentation.field.complexEmbedding x))
    (leftChart : FieldReaderClassChart conj (leftSquareRows D.presentation) q)
    (rightChart : FieldReaderClassChart conj (rightSquareRows D.presentation) q)

private abbrev splitScale (k : Fin C.tagPeriod) :=
  checkerboardCyclicSplitterScale (P := D.presentation) C.tagPeriod (1 : D.presentation.field.K) k.val

theorem CyclicFramedSingletonSite.singleWord {A : Type} (pins : Fin 1 → A) : one[pins 0] = pins :=
  funext fun i => congrArg pins (Fin.eq_zero i).symm
open CyclicFramedSingletonSite

/-- The original coordinate numbers of the physical site shore. -/
def singletonSiteColour (side : Bool) : Fin q ≃ Colour q q side :=
  Equiv.ofBijective (fun x => ⟨decoderOutput side x 0,decoderOutput_shore side x 0⟩) ⟨by
    intro x y equal
    apply (decoderOutputEmbedding side).injective
    change decoderOutput side x = decoderOutput side y
    have coordinates : decoderOutput side x 0 = decoderOutput side y 0 := congrArg Subtype.val equal
    rw [← singleWord (decoderOutput side x),← singleWord (decoderOutput side y),coordinates],
  by
    intro x
    obtain ⟨a,read⟩ := decoderOutputEmbedding_complete side one[x.val] (fun _ => x.property)
    exact ⟨a,Subtype.ext (congrFun read 0)⟩⟩

/-- The singleton site colour is the decoder output. -/
@[simp] theorem singletonSiteColour_val (side : Bool) (x : Fin q) :
    (singletonSiteColour side x).val = decoderOutput side x 0 := rfl

variable (leftSingleton : leftChart.width = 1) (rightSingleton : rightChart.width = 1)

end SymPlGH.TwoSorted.FramedCyclicPresentation
