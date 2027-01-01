module

public import SymPlGH.Evaluation.Odd.Record.Wire.WirePieceRange
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotTies
public import SymPlGH.Evaluation.Odd.Record.MateReadingFactor
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedWire
public import SymPlGH.Evaluation.Odd.Fine.CellTurnTools

@[expose] public section

attribute [local simp] Function.swap

/-!
# The turn of the wire word through the reading of a fused letter is the swapped transpose (Section 15)

Lemmas 15.17 and 15.18.

The coordinate matrix of the reading of a fused letter on the wire word `[wireDual, wire]` (`wirePieceU`) is the
source pair `Ā ⊗ A` on the coordinates of the pair of the letter: `A = 1` on the left shore (the matching of
coordinates), `A` the source on the right shore (`ResolvedChargedData.wirePieceU_eq`). The cap and the cup of the
fused letter are the crossing pairings of its pair (`capLetterM_wemb_fusedSys`, `cupLetterM_wemb_fusedSys`). So the
turn of the wire word read through the reading of the fused letter, for a piece and its genuine dual piece on the
same fused letter, is the swapped transpose on both shores: `T(X ⊗ Y) = Yᵀ ⊗ Xᵀ`
(`ResolvedChargedData.conjTurn_wirePieceU`), from `Fine.conjTurn_sourcePair` and `U Uᴴ = 1` alone.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- The coordinates of the wire word `[wireDual, wire]` as pairs of coordinates. -/
def wirePairEquiv :
    WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wireDual, RecordDatum.wire] ≃ Fin qP × Fin qP where
  toFun x := (x.1, x.2.1)
  invFun p := (p.1, (p.2, ()))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The reading of a fused letter on the wire word, on pairs of coordinates of both. -/
abbrev wirePieceK (UL : Matrix (Fin qP) (Fin qP) X.L.K) (c : Fin 2) :
    Matrix (Fin qP × Fin qP) (Fin ((X.adjoinWireDatum E false).letterDim
      (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) c))) ℂ :=
  (X.wirePieceU R E UL c).submatrix (X.wirePairEquiv R E).symm fun y => (y, ())

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
