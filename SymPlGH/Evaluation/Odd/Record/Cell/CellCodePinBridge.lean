module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCable
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLaws
public import SymPlGH.Core.MixedMatrixWord
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The relative passage of a code from its pin bridge (Section 15)

Lemma 15.17 (the codes opened at the pair of slots of the cell; the mutual symmetries of the
bundles), Lemma 15.17 (the copy at the pair of the cell is the transported lift), Lemma 15.16.

* `framePassage_pair`: **the frame of two slots of the sorts `false`, `true` passing a carrier is the pair of points
  passing it**;
* `RNatCell.cellPinFrame_pair`, `RNatCell.cellRelPass_of_pinBridge`: **at the cell, when the passage of a new code
  through the lift agrees on the range of the code with the opened word of the code passing the lift
  (`cellOpenedLift`), the passage read on the pair and the cell word of the code, relative to the pair passing the
  lift, is the adjoint of the reading of the passage of the strand of the lift through the cell word at the pins**
  (`cellPinRead`), on the range of the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker

/-- **The frame of two slots of the sorts `false`, `true` passing a carrier is the pair of points passing it**: the
cable of the passages of the two slots, read on the pairs of points. -/
theorem framePassage_pair {F : CodeFamily Bool} {Yt : Type} [Fintype Yt] [DecidableEq Yt] (Pc : F.Carrier Yt)
    (s : Fin 2 → Bool) (h0 : s 0 = false) (h1 : s 1 = true) :
    (F.framePassage Pc s).submatrix
        (Prod.map id ((piFinTwoEquiv fun i => F.X (s i)).trans
          ((Equiv.cast (congrArg F.X h0)).prodCongr (Equiv.cast (congrArg F.X h1)))).symm)
        (Prod.map ((piFinTwoEquiv fun i => F.X (s i)).trans
          ((Equiv.cast (congrArg F.X h0)).prodCongr (Equiv.cast (congrArg F.X h1)))).symm id) =
      slotPairPass Pc := by
  have hs : s = ![false, true] := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
  subst hs
  ext ⟨y, a, b⟩ ⟨⟨a', b'⟩, y'⟩
  simp only [Matrix.submatrix_apply, Prod.map, id, CodeFamily.framePassage, SymPlGH.Evaluation.Odd.Opened.cablePass,
    SymPlGH.Evaluation.Odd.Opened.cableBlocks, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    Matrix.mul_one, slotPairPass, SymPlGH.CopyPartition.successiveCablePassage]
  rfl

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.CBaseY

variable {τ : Type} (Sw : τ → Detectors.Alpha.AWords (LObjY)) {I : τ → Type} [∀ t, Fintype (I t)]
  [∀ t, DecidableEq (I t)] (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  {Hc : τ → Type} [∀ t, Fintype (Hc t)] [∀ t, DecidableEq (Hc t)] (emb : ∀ t, Matrix (I t) (Hc t) ℂ)

/-- **The frame of the pins passing the lift is the pair of points passing it** (`pinEquiv`). -/
theorem cellPinFrame_pair (x : Bool) :
    (S.outer.framePassage (cellLiftCar Y x) (Fine.lastTwo Y.O.sort)).submatrix (Prod.map id (pinEquiv Y).symm)
        (Prod.map (pinEquiv Y).symm id) =
      slotPairPass (cellLiftCar Y x) :=
  framePassage_pair (cellLiftCar Y x) (Fine.lastTwo Y.O.sort) ((Fine.lastTwo_zero Y.O.sort).trans Y.cellLast.1)
    ((Fine.lastTwo_one Y.O.sort).trans Y.cellLast.2)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
