module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOldRange
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedWireRangeAdj
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The comparisons of words with a larger range (Section 15)

See Section 15.

* `realize_rwordCmp_rangeIn`, `realize_rwordCmp_symm_rangeIn`: for the range of `w` in that of `w'`, the realized
  comparisons `w → w'`, `w' → w` are the range projection of the realization of `w` after, resp. before, the
  identification of the realization words;
* `copyTransport_rwordCmp_rangeIn`, `copyTransport_rwordCmp_symm_rangeIn`: the same for their transports.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.EDagY_cellCopy

variable (w w' : Detectors.Alpha.AWords (FObjY)) (h : (FAlphY).rword w = (FAlphY).rword w')
  (hl : (FAlphY).RangeIn w w' h)

include hl in
/-- **The realized comparison `w → w'` of a word with a larger range** is the range projection of the realization of
`w` followed by the identification of the realization words. -/
theorem realize_rwordCmp_rangeIn :
    (FAlphY).realize (rwordCmp Y w w' h).hom =
      (FAlphY).realize (InducedCategory.Hom.hom (𝟙 w)) ≫ eqToHom (congrArg (FExtY).wordObj h) := by
  unfold Detectors.Alpha.Realized.realize rwordCmp
  change (EDagY).adjoint ((FAlphY).rincl w) ≫ ((FAlphY).rincl w ≫ eqToHom (congrArg (FExtY).wordObj h) ≫
      (EDagY).adjoint ((FAlphY).rincl w')) ≫ (FAlphY).rincl w' =
    ((EDagY).adjoint ((FAlphY).rincl w) ≫ 𝟙 _ ≫ (FAlphY).rincl w) ≫ eqToHom (congrArg (FExtY).wordObj h)
  have k := (FAlphY).rangeIn_eq hl
  simp only [Category.assoc, Category.id_comp]
  exact congrArg (fun g => (EDagY).adjoint ((FAlphY).rincl w) ≫ g) k

include hl in
/-- **The realized comparison `w' → w` of a word with a larger range** is the identification of the realization words
followed by the range projection of the realization of `w`. -/
theorem realize_rwordCmp_symm_rangeIn :
    (FAlphY).realize (rwordCmp Y w' w h.symm).hom =
      eqToHom (congrArg (FExtY).wordObj h.symm) ≫ (FAlphY).realize (InducedCategory.Hom.hom (𝟙 w)) := by
  unfold Detectors.Alpha.Realized.realize rwordCmp
  change (EDagY).adjoint ((FAlphY).rincl w') ≫ ((FAlphY).rincl w' ≫ eqToHom (congrArg (FExtY).wordObj h.symm) ≫
      (EDagY).adjoint ((FAlphY).rincl w)) ≫ (FAlphY).rincl w =
    eqToHom (congrArg (FExtY).wordObj h.symm) ≫ (EDagY).adjoint ((FAlphY).rincl w) ≫ 𝟙 _ ≫ (FAlphY).rincl w
  have k := (FAlphY).rangeIn_adjoint hl
  simp only [Category.assoc, Category.id_comp]
  exact (reassoc_of% k) _

include hl in
/-- **The transport of the comparison `w → w'` of a word with a larger range** is the transport of the identity of
`w` followed by the transport of the identification of the realization words. -/
theorem copyTransport_rwordCmp_rangeIn :
    copyTransport Y (rwordCmp Y w w' h) =
      copyTransportE Y (eqToHom (congrArg (FExtY).wordObj h)) * copyTransport Y (𝟙 w) :=
  (congrArg (copyTransportE Y) (realize_rwordCmp_rangeIn Y w w' h hl)).trans (copyTransportE_comp Y _ _)

include hl in
/-- **The transport of the comparison `w' → w` of a word with a larger range** is the transport of the
identification of the realization words followed by the transport of the identity of `w`. -/
theorem copyTransport_rwordCmp_symm_rangeIn :
    copyTransport Y (rwordCmp Y w' w h.symm) =
      copyTransport Y (𝟙 w) * copyTransportE Y (eqToHom (congrArg (FExtY).wordObj h.symm)) :=
  (congrArg (copyTransportE Y) (realize_rwordCmp_symm_rangeIn Y w w' h hl)).trans (copyTransportE_comp Y _ _)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
