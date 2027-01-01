module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPtRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadPinPass
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinAct
public import SymPlGH.Evaluation.Odd.Chains.TurnMul
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostTurnRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartLeftAct
public import Mathlib.LinearAlgebra.Span.Defs
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The turned action of the range columns of the centre at one pair of points (Lemma 15.17)

Lemma 15.17 (the reading of the diagonal: `κ(j_i ⊗ x) = x p_i`), Lemma 15.17 (the turned action of the
host on `Sᵛ`), Lemma 15.16 (the vacuum chart is onto each block).

At the cell the turned action of an actual state `y` of the host, read at a pair `t`, depends only on the column of
the reading of `y` at the copied pair: it is `Q_t (Σ_a ŷ(t₀, a) X_a) Q_t` with the charts `X_a` of the right leg and the
block `Q_t` of the passage of the pins through `Wᵛ` into the copied pair. The map `turnColRead t` extends this to all
columns, linearly. On the span of the columns of actual states it is anti-multiplicative for a bilinear product of
columns that reads the product of states, so a column of the span central and idempotent for that product, for
instance a range column of the centre, has turned reading `0` or `Q_t` (`turnColRead_eq_zero_or`,
`Codes.stateCols_reading_eq_zero_or`). The reading of the turned action of an actual state is the turned reading of
its column (`turnBlock_eq_turnColRead`, from `hostTurnRead_eq`).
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

open scoped Notation.LObjY Notation.EActY Notation.PosEY Notation.VIY Notation.WY Notation.padIncl_2 Notation.BraidedY
  Notation.HostY Notation.YB Notation.CBaseY Notation.ExtCY_2 Notation.CrossEY Notation.MuCY Notation.padιY Notation.sY
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.EDagY
  Notation.ιP Notation.MP

/-- The columns of the host word at all point pairs. -/
abbrev HostCol := oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (HostY).obj) → ℂ

/-- **The column of the reading of a state at every point pair.** -/
def stateCol (ε : Fine.wordTy (YB) ((CBaseY) (𝟙_ (Detectors.Alpha.AWords (LObjY)))))
    (y : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (HostY).obj) : HostCol Y :=
  fun u => pairReadAll Y y u (u.1, ε)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
