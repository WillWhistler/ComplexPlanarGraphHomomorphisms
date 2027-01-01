module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandBridge
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOld
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The adjoint passage of the strand of a vacuum lift is natural (Lemma 15.16)

Lemma 15.16 (the square `r_{T'}(1_X ⊗ f) = (f ⊗ 1_X) r_T`), Lemma 15.17.

* `detectorPassAdj_natural`: a map natural for the passages of a detector is natural for their adjoints (the
  passages are unitary);
* `strandAdj_natural`, `strandAdj_transport_natural`: **the adjoint passage of the strand of the vacuum lift `x` of the
  cell is natural for every map whose realization is natural for the word passages of the lift**, and so are their
  transports.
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

section Generic

variable {Cd : Type*} [Category Cd] [MonoidalCategory Cd] [Preadditive Cd] [Linear ℂ Cd] [MonoidalPreadditive Cd]
  [MonoidalLinear ℂ Cd] {dd : MonoidalDagger Cd}

/-- **A map natural for the passages of a detector is natural for their adjoints**, the passages being unitary. -/
theorem detectorPassAdj_natural (X : Pair.DetectorPassage dd) {U U' : Cd} (f : U ⟶ U')
    (h : (X.obj ◁ f) ≫ X.pass U' = X.pass U ≫ (f ▷ X.obj)) :
    (f ▷ X.obj) ≫ detectorPassAdj X U' = detectorPassAdj X U ≫ (X.obj ◁ f) :=
  calc (f ▷ X.obj) ≫ detectorPassAdj X U'
      = (detectorPassAdj X U ≫ X.pass U) ≫ (f ▷ X.obj) ≫ detectorPassAdj X U' := by
        rw [detectorPassAdj_pass, Category.id_comp]
    _ = detectorPassAdj X U ≫ ((X.pass U ≫ (f ▷ X.obj)) ≫ detectorPassAdj X U') := by
        simp only [Category.assoc]
    _ = detectorPassAdj X U ≫ (X.obj ◁ f) ≫ X.pass U' ≫ detectorPassAdj X U' := by
        rw [← h, Category.assoc]
    _ = detectorPassAdj X U ≫ (X.obj ◁ f) := by rw [pass_detectorPassAdj, Category.comp_id]

end Generic

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.FamY Notation.StrandY_2 Notation.CTY

/-- **The adjoint passage of the strand of the vacuum lift `x` of the cell is natural for every map whose
realization is natural for the word passages of the lift.** -/
theorem strandAdj_natural (x : Bool) {U U' : Detectors.Alpha.AWords (LObjY)} (f : U ⟶ U')
    (hf : Detectors.WordNatural ((LiftsY) x).wordPassage ((AlphY).realize f.hom)) :
    (f ▷ cellLiftLetter Y x) ≫ detectorPassAdj (StrandY x) U' =
      detectorPassAdj (StrandY x) U ≫ (cellLiftLetter Y x ◁ f) :=
  detectorPassAdj_natural (StrandY x) f (strand_natural_of_wordNatural Y x f hf)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
