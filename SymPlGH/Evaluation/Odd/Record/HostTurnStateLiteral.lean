module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedPins
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitPinK3
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostTurnRead
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Complex.Basic
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnColumnRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The turned action of the host on a state through a literal passage at the copied fibre (Lemma 15.17)

Lemma 15.17 (on an opened copy the matrix on centre points is a scalar magic matrix, hence a permutation; the
transported index is used at the far end of a passage; on the diagonal at the common reference,
`r_(B,S)(j_i ⊗ 1_S) = 1_S ⊗ ĵ_i`).

At the pin `t`, the pin reading of `(s ▷ Wᵛ) ≫ hostTurn` is `Σ_a M_a W_a` (`Codes.stateLegRead_eq`): `M_a` the
right leg of the chart read at the coordinate `a` of the host, `Q_t Q_t X_a Q_t` (`cellMidR_legR_of_cut`), and
`W_a(j, i) = Σ_h ŝ(t, h) c_t((j, a), (h, i))` the state passed through `Wᵛ` by the host, read at `a`
(`statePassRead`). If the passage is literal at the copied fibre on the state, `Q_t W_a Q_t = h(a) Q_t` for a vector
`h` of the host coordinates (the state carried to its transported copy), then the turned action reads as
`Q_t (Σ_a h(a) X_a) Q_t`, the transported form of `hostTurnRead_eq` (`hostTurn_state_read_of_literal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.ExtCY_2
  SymPlGH.Evaluation.Odd.Record.Notation.CRY Notation.HostY

open scoped Notation.BraidedY

/-- The passage of the host through `Wᵛ`, with the host word as its object. -/
def hostPassH : (HostY).obj ⊗ cellWv Y ⟶ cellWv Y ⊗ (HostY).obj := (BraidedY).hostDetector.pass (cellWv Y)

/-- The passage of the host through the literal passage is actual. -/
theorem hostPassH_actual : (hostPassH Y).hom ∈ (EActY).actual := hostPassWv_actual Y

end RNatCell

end SymPlGH.Evaluation.Odd.Record
