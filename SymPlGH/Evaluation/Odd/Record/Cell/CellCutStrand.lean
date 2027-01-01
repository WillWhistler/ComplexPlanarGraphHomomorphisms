module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOld
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyBase
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftPresent
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandRecordCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cut strands of the cell (Lemmas 15.16 and 15.17)

Lemma 15.16 (the passage of a lift through a word is the passage of its power of the probe, cut by its projection),
Lemma 15.17 (the copies at the position pairs).

At the record a lift of the cell passes as a strand of the probe word of the lift cut by its projection: the record
word of the letter of a vacuum lift is the base word of the probe, its realized identity the projection of the lift.
The projection rule at the record is stated for such cut strands:

* `CellCutStrand`: **a cut strand of the cell**: a word `obj` over the alphabet of the cell, an actual self-adjoint
  idempotent `cut` of it, actual passages of `obj` through every word absorbing the cut, and the passages of the word
  of `obj` carried to the position pair of the cell through the words of all the shores;
* `vacStrand x`: the strand of the vacuum lift `x`, with the identity as the cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.CBaseY Notation.LObjY Notation.EActY Notation.EDagY Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2
  Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY
  Notation.FRngY Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY

/-- **A word over the alphabet of the cell carried to the position pair of the cell**, among the words of all the
shores. -/
abbrev copyWordOf (A : Detectors.Alpha.AWords (LObjY)) : Detectors.Alpha.AWords (FObjY) :=
  cellWordAtPair Y.M Y.O (cellPair₀ Y) A


/-- **The passages of a word through the words over the alphabet of the cell.** -/
def StrandPasses (A : Detectors.Alpha.AWords (LObjY)) : Type :=
  ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A

/-- **The passages of a word of all the shores through the words of all the shores.** -/
def CopyPasses (Z : Detectors.Alpha.AWords (FObjY)) : Type :=
  ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z

/-- The coordinates of the base word of a word of all the shores identified with those of a word of the cell. -/
def CopyCoords (Z : Detectors.Alpha.AWords (FObjY)) (A : Detectors.Alpha.AWords (LObjY)) : Type :=
  Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)

/-- The passages of a word are actual. -/
def StrandPassesActual {A : Detectors.Alpha.AWords (LObjY)} (p : StrandPasses Y A) : Prop :=
  ∀ V, (p V).hom ∈ (EActY).actual

/-- The passages of a word absorb a map of the word before them. -/
def StrandPassesAbsorb {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (p : StrandPasses Y A) : Prop :=
  ∀ V, (e ▷ V) ≫ p V = p V

/-- **The passages of a word of all the shores through a tensor product are the cable of the passages through the
factors.** -/
def CopyPassesTensor {Z : Detectors.Alpha.AWords (FObjY)} (p : CopyPasses Y Z) : Prop :=
  ∀ U U' : Detectors.Alpha.AWords (FObjY), p (U ⊗ U') =
    (α_ Z U U').inv ≫ (p U ▷ U') ≫ (α_ U Z U').hom ≫ (U ◁ p U') ≫ (α_ U U' Z).inv

set_option maxHeartbeats 1000000 in
set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- **A cut strand of the cell** (Lemma 15.16): a word `obj` over the alphabet of the cell with an actual
self-adjoint idempotent `cut`, actual passages of `obj` through every word over the alphabet of the cell absorbing the
cut, and the passages of the word of `obj` carried to the position pair of the cell through every word of all the
shores. -/
structure CellCutStrand : Type where
  /-- The word of the strand. -/
  obj : Detectors.Alpha.AWords (LObjY)
  /-- The cut of the strand. -/
  cut : obj ⟶ obj
  cut_actual : cut.hom ∈ (EActY).actual
  cut_idem : cut ≫ cut = cut
  cut_adj : (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint cut = cut
  /-- The passages of the strand through the words over the alphabet of the cell. -/
  pass : StrandPasses Y obj
  pass_actual : StrandPassesActual Y pass
  cut_pass : StrandPassesAbsorb Y cut pass
  /-- The word of the strand carried to the position pair of the cell, among the words of all the shores. -/
  copyObj : Detectors.Alpha.AWords (FObjY)
  /-- The coordinates of the base word of the carried word are those of the word of the strand. -/
  copyCoords : CopyCoords Y copyObj obj
  /-- The passages of the carried word through the words of all the shores. -/
  copyPass : CopyPasses Y copyObj

/-- **The cut strand of the vacuum lift `x` of the cell**: the letter of the lift with the identity as the cut, the
passages of its strand, and the passages of the strand of the lift of the cell through the words of all the
shores. -/
abbrev vacStrand (x : Bool) : CellCutStrand Y where
  obj := cellLiftLetter Y x
  cut := 𝟙 _
  cut_actual := (EActY).id_mem _
  cut_idem := Category.id_comp _
  cut_adj := (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint_id _
  pass := (StrandY x).pass
  pass_actual := cellLiftPass_actual Y x
  cut_pass V := by rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
  copyObj := copyLiftLetter Y x
  copyCoords := copyBaseEquiv Y (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inr x)))
  copyPass := copyStrandPassF Y x

/-- The passages of the strand of a vacuum lift through tensor products are cables. -/
theorem vacStrand_copyPassesTensor (x : Bool) : CopyPassesTensor Y (vacStrand Y x).copyPass :=
  fun U U' => copyStrandPassF_tensor Y x U U'

end RNatCell

end SymPlGH.Evaluation.Odd.Record
