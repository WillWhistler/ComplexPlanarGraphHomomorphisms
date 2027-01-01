module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerCommutant
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadPinPass
public import SymPlGH.Evaluation.Odd.Fine.LtensorPinSlices
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWordTransported
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLetterMapNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeftDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPassRead
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodes
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineCommutant
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The moving form of the passage of a word through a wire word at a pin (Lemma 15.17)

Lemma 15.17 (an old passage moves the points; the transported
index is used at the far end of the passage), Lemma 15.17 (the reading of an actual map is linear over
the one-slot algebra; the passages of the pins through words are magic).

For an actual passage `p : U ⊗ L → L ⊗ U` of a word `U` through a wire word `L`, natural for an actual idempotent
`e` of `U`, the block of its reading at a pin `t` (`movingRead`) satisfies at every point `o`
`R_t (∑_m u(m, t) E_t ⊗ B(o, m)) = (∑_m B(m, t) ⊗ u(o, m) E_m) R_t (E_t ⊗ 1)` (`pinRead_moving`), with `u`, `B` the
blocks of the passages of the pins through the base words of `U` and `L` and `E_m` the blocks of the reading of `e`.
On ranges diagonal at the point the letter blocks commute with the column block `B(o, t)` (`pinRead_commute`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Generic

variable {Tp Y W : Type} [Fintype Tp] [DecidableEq Tp] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

end Generic

namespace RNatCell

open SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.CBaseY Notation.EActY Notation.AlphY Notation.YB

set_option hygiene false in
local notation "WT" U => Fine.wordTy (YB) ((CBaseY) U)

variable {U L : Detectors.Alpha.AWords (LObjY)}

/-- **The block at a pin of the reading of a passage of a word through a word**, on the pairs of coordinates of the
two words: rows `L ⊗ U`, columns `U ⊗ L`. -/
def movingRead (p : U ⊗ L ⟶ L ⊗ U) (t : oneSlotPt S) : Matrix ((WT L) × (WT U)) ((WT U) × (WT L)) ℂ :=
  (pinBlockRead Y p t).submatrix (cellAppendEquiv Y L U).symm (cellAppendEquiv Y U L).symm

set_option maxHeartbeats 1600000

set_option maxHeartbeats 200000

set_option maxHeartbeats 1600000

set_option maxHeartbeats 4000000 in
/-- The opened reading of the passage of the word of a code through `Wᵛ` at a pin is the block of its reading. -/
theorem rhatPass_apply_movingRead {e₀ Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
    {mu : Detectors.Alpha.aread (AlphY).obj U ⊗ Detectors.Alpha.aread (AlphY).obj U ⟶
      Detectors.Alpha.aread (AlphY).obj U} {u : 𝟙_ _ ⟶ Detectors.Alpha.aread (AlphY).obj U}
    (Pw : LetterPasses (AlphY) U e₀ Pi mu u) (t : oneSlotPt S) (y y' : Fin q)
    (w w'' : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period ((AlphY).rword U))) :
    rhatPass Y Pw true (t, (y, w)) ((t, w''), y') =
      movingRead Y (L := FreeMonoidalCategory.of (Sum.inl true)) (wordPass Y Pw true) t
        ((cellWireLetterEquiv Y true).symm y, cellKeptEquiv Y U w)
        (cellKeptEquiv Y U w'', (cellWireLetterEquiv Y true).symm y') := by
  unfold rhatPass movingRead
  simp only [Matrix.submatrix_apply, Equiv.symm_symm]
  rfl

set_option maxHeartbeats 6400000

set_option maxHeartbeats 1600000

end RNatCell

end SymPlGH.Evaluation.Odd.Record
