module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnPinScalar
public import SymPlGH.Evaluation.Odd.Codes.OpenedLeftAction
public import SymPlGH.Evaluation.Odd.Codes.PinSliceCut
public import SymPlGH.Evaluation.Odd.Record.CompReaderMiddle
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorPins
public import SymPlGH.Evaluation.Odd.Codes.PinReadAction
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedAction
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadCutsQ
public import SymPlGH.Evaluation.Odd.Codes.ConjAct
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartLamLegPremises
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegsChart
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActPinSum
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The head actions of the centre by multiples of the junction blocks (Lemma 15.17)

Lemma 15.17 (the turned action of a copy of the centre is the
multiplication by its block unit; the right shore reads `l(L, −1)` along the unitary `Ū` of its
grade).

When the turned action of the centre acts on each coordinate `(p, v)` of the opened host word by a multiple of the
junction block of its pin, `A_(p, v) = c_(p, v) Q_p`:

* the head actions `centreHeadAct` act on the two head letters by multiples of the head pin blocks `Q_p` and
  `Ūᴴ Q_p Ū`, orthogonal self-adjoint idempotents (`centreHeadAct_pinScalar`, `headPinBlock_herm`,
  `headPinBlock_orth`): the premise `hA` of `centreHostAction_char`;
* their coordinates commute with the middle actions of the scaled legs of the chart `χ_W` of the host letters
  (`centreHeadAct_legComm`): `χ_W` is actual and fixed by the position of the cell (`jHostChartW_actual`,
  `realize_jHostChartW_lact`), so it meets the premises of the junction cut directly.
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

open scoped Notation.LObjY Notation.EActY Notation.HostY

variable {e : (HostY).obj ⟶ (HostY).obj}

/-- **The head pin blocks**: the junction block `Q_p` on `l(L, −1)` and `Ūᴴ Q_p Ū` on `l(R, 1)`. -/
def headPinBlock : Fin 2 → oneSlotPt S → Matrix (Fin q) (Fin q) ℂ
  | 0, p => cellWvPinBlock Y (cellPairPt S) p
  | 1, p => (rightHeadSrc (D := D) (period := period))ᴴ * cellWvPinBlock Y (cellPairPt S) p *
    rightHeadSrc (D := D) (period := period)

/-- Conjugation by a unitary keeps orthogonal idempotents. -/
theorem conj_orth_of_unitary {n : Type} [Fintype n] [DecidableEq n] (U Q Q' : Matrix n n ℂ) (hU : U * Uᴴ = 1) :
    Uᴴ * Q * U * (Uᴴ * Q' * U) = Uᴴ * (Q * Q') * U := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U, hU, Matrix.one_mul]

/-- The head pin blocks of one head letter are orthogonal idempotents. -/
theorem headPinBlock_orth (j : Fin 2) (p p' : oneSlotPt S) :
    headPinBlock Y j p * headPinBlock Y j p' = if p = p' then headPinBlock Y j p else 0 := by
  match j with
  | 0 => exact cellWvPinBlock_orth Y p p'
  | 1 =>
    have hU := srcMat_unitary Y.M (Charged.keptGradeOf period (Charged.chargeOf period
      (Charged.dletter period true Degree.one)) (Charged.isKeptD_one period true))
    have e := conj_orth_of_unitary (rightHeadSrc (D := D) (period := period)) (cellWvPinBlock Y (cellPairPt S) p)
      (cellWvPinBlock Y (cellPairPt S) p') hU
    refine e.trans ?_
    rw [cellWvPinBlock_orth Y p p']
    by_cases hp : p = p'
    · rw [ite_eq_left hp, ite_eq_left hp]
      rfl
    · rw [ite_eq_right hp, ite_eq_right hp, Matrix.mul_zero, Matrix.zero_mul]

/-- **The structural pin support of the centre** (Lemma 15.17): the turned action `centreTurnAct κ e` acts on
every coordinate `x = (p, v)` of the opened host word by a multiple of the junction block `Q_p` of its pin. -/
def CentrePinScalar (κ : ℂ) (e : (HostY).obj ⟶ (HostY).obj) : Prop :=
  ∃ cZ : openedIdx S (keptWord Y (HostY).obj) → ℂ,
    ∀ x, centreTurnAct Y κ e x = cZ x • cellWvPinBlock Y (cellPairPt S) x.1

variable {Dt : RNatSort → OpenedCode S}

end RNatCell

end SymPlGH.Evaluation.Odd.Record
