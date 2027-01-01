module

public import SymPlGH.Evaluation.Odd.Record.RefinedPieceReads
public import SymPlGH.Evaluation.Odd.Record.RefinedExtended
public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotMates
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotTies
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The reader of a refined piece at the bend wire datum (Lemma 15.17)

Lemma 15.17 (the refined pieces `E_c Θ_i`), Lemma 15.17.

For refined extended readers `H.refinedExtended HL LR` the reader of the slot piece of a reader `i` of the fused letter
`j`, at the bend wire datum, is the opened piece `E_c Θ_(i₀)` (`(i₀, c)` the piece of `i`) on the opened pair word,
reindexed along the explicit matching `slotWordEquiv` of the coordinates of the piece with those of the pair word
(`HeadCuts.unitValC_refinedReader_slot`). On the coordinates of the piece split along the wire word
(`ExtendedReaders.wireSplitG`) this matching is the concatenation (`ExtendedReaders.slotWordEquiv_wireSplitG`), so the
reader is the product of the cut `E_c` and the piece, both read along the matching
(`HeadCuts.unitValC_refinedReader_srcCut`), and a cut reading on the cut by `L_z` as a matrix `B` on the head letter
beside the identity reads there as `1 ⊗ (B ⊗ 1)` on the split coordinates (`HeadCuts.refinedCut_srcCut_hM`). The cut
`E_c` is any head cut: the head cuts of the old place pairs, or those refined by a further leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open scoped Kronecker

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period Fr Lt letterSort lrd} {E : X.ExtendedReaders}

namespace ResolvedChargedData.ExtendedReaders.HeadCuts

open scoped Notation.Er Notation.Ib_Wb_etc

/-- **The reader of a refined slot piece at the bend wire datum** (Lemma 15.17): the opened piece
`E_c Θ_(i₀)` of the reader at the slot, with `(i₀, c)` the piece of the slot, reindexed along the matching
`slotWordEquiv` of the coordinates of the piece with those of the pair word. -/
theorem unitValC_refinedReader_slot (H : E.HeadCuts) (HL : H.Legs) (LR : H.LegReads HL)
    (p : Fin (Ib).datum.slotMatePieces) (s : (Ib).datum.SlotPiece)
    (hp : (Ib).datum.slotMateEquiv.symm p = Sum.inl s) (hs : s.2.val < (Ib).datum.readerCount s.1) :
    (Rb).unitValC (lawsb) (RecordDatum.wireSmReader (Wb) (Ib).laws p) =
      (H.cut s.1 (H.pieceEquiv s.1 ⟨s.2.val, hs⟩).2 *
          X.legPairReader E.srt E.rs E.img E.act s.1 (H.pieceEquiv s.1 ⟨s.2.val, hs⟩).1).submatrix
        (Equiv.prodCongr (Equiv.refl _) (RecordDatum.slotWordEquiv (Wb) hp (ExtendedReaders.cd (X := X) s.1)))
        (Equiv.prodCongr (Equiv.refl _) (RecordDatum.slotWordEquiv (Wb) hp (ExtendedReaders.cd (X := X) s.1))) := by
  have h := ((H.refinedExtended HL LR).map_rL s.1 ⟨s.2.val, hs⟩).trans
    (congrArg (fun M => Matrix.submatrix M (ExtendedReaders.cd2 (X := X) s.1) (ExtendedReaders.cd2 (X := X) s.1))
      (LR.refinedLeg_eq s.1 ⟨s.2.val, hs⟩))
  exact RecordDatum.unitValC_wireSmReader_slot_mat (Ib).laws (hWb) p s hp hs _ _ h

end ResolvedChargedData.ExtendedReaders.HeadCuts

namespace ResolvedChargedData.ExtendedReaders

set_option hygiene false in
local notation "IbE" => X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws

set_option hygiene false in
local notation "WbE" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
  (X.fusedWireSys E.srt E.rs E.readerL false)

set_option hygiene false in
local notation "RbE" => (IbE).datum.adjoinWire (WbE)

variable (E)

/-- **The coordinates of a fused letter at the bend wire datum split along the wire word** `[wireDual] ++ [wire]`. -/
def wireSplitG (c : Fin 2) :
    WordIdx (RbE).letterDim [RecordDatum.wemb (R := X.fusedDatum E) c] ≃
      WordIdx (RbE).letterDim [RecordDatum.wireDual] × WordIdx (RbE).letterDim [RecordDatum.wire] :=
  ((Equiv.prodPUnit _).trans (X.fusedCoord E c)).trans
    (appendEquiv (RbE).letterDim [RecordDatum.wireDual] [RecordDatum.wire])

/-- **The matching of a refined slot piece with its pair word, on the split coordinates**: the concatenation. -/
theorem slotWordEquiv_wireSplitG (p : Fin (IbE).datum.slotMatePieces) (s : (IbE).datum.SlotPiece)
    (hp : (IbE).datum.slotMateEquiv.symm p = Sum.inl s)
    (y₁ : WordIdx (RbE).letterDim [RecordDatum.wireDual]) (y₂ : WordIdx (RbE).letterDim [RecordDatum.wire]) :
    RecordDatum.slotWordEquiv (WbE) hp (cd (X := X) s.1)
        ((wireSplitG E ((IbE).datum.smBase p)).symm (y₁, y₂)) =
      (appendEquiv (RbE).letterDim [RecordDatum.wireDual] [RecordDatum.wire]).symm (y₁, y₂) := by
  obtain ⟨j, i⟩ := s
  have hb : (IbE).datum.smBase p = j := RecordDatum.smBase_eq_of_slot hp
  subst hb
  simp only [RecordDatum.slotWordEquiv, wireSplitG]
  exact (cd (X := X) _).apply_symm_apply _


end ResolvedChargedData.ExtendedReaders


namespace ResolvedChargedData.ExtendedReaders.HeadCuts

open scoped Notation.Er Notation.Ib_Wb_etc_2

set_option hygiene false in
local notation "PcE" => Equiv.prodCongr (Equiv.refl _) ((wireSplitG (Er) ((Ib).datum.smBase p)).symm.trans
  (RecordDatum.slotWordEquiv (Wb) hp (cd (X := X) s.1)))

end ResolvedChargedData.ExtendedReaders.HeadCuts

end SymPlGH.Evaluation.Odd.Record
