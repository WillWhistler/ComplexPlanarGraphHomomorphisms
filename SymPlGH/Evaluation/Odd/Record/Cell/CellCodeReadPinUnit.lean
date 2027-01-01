module

public import SymPlGH.Evaluation.Odd.Record.PinUnitTest
public import SymPlGH.Evaluation.Odd.Codes.OpenedLeftAction
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHeadPinScalar
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodePairRelations
public import SymPlGH.Evaluation.Odd.Record.LiveRowsSupport
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedPins
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeMapMul
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCrossedRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZPositionsOld
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeFlips
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The compressed reading of a map of words carries the relative units (Lemma 15.17)

Lemma 15.17 (the relative left action at a pair of points: the point indicator through the
embedding), Lemma 15.17 (the position map; the unit test at every pin).

The reading of an actual map between the opened words of two codes of the cell is diagonal in the pins
(`rhat_opened_pinDiag`, from `pairReadAll_pinDiag'`), so it commutes with the pin indicators
(`pinDiag_indicator_comm`). With the relative left actions of both codes the pin indicators through their embeddings
(`CellWordCode.relLeft_diag`), the compressed reading carries the relative units to the relative units:
`R L_K(r_p) = L_K'(r_p) R` (`codeReadR_relLeft`). With the unit carried to the unit, the first marginal of the
reading sends the relative unit of the source at every pin to the relative unit of the target there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY

variable {Y} {U U' : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} {e' : U' ⟶ U'} {mu' : U' ⊗ U' ⟶ U'}
  {u' : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U'} (K : CellWordCode Y U e mu u) (K' : CellWordCode Y U' e' mu' u')

/-- **The reading of an actual map in the opened coordinates is diagonal in the pins.** -/
theorem rhat_opened_pinDiag {f : U ⟶ U'} (hf : f.hom ∈ (EActY).actual) :
    ∀ x y, x.1 ≠ y.1 → rhat Y f x y = 0 := by
  intro x y hxy
  rw [rhat_eq_pairReadAll]
  exact pairReadAll_pinDiag' Y hf x.1 y.1 (cellKeptEquiv Y U' x.2) (cellKeptEquiv Y U y.2) hxy

end RNatCell

end SymPlGH.Evaluation.Odd.Record
