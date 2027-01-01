module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireFactorMoves
public import SymPlGH.Evaluation.Odd.Record.FrameCoupons

/-!
# The images of the points moved through the host of the bent wire datum (Lemmas 15.17 and 13.19)

Lemma 15.17 (an old passage can move the points; for a word, the later whole factors pass all preceding physical
letters before acting at their reached supports), Lemma 13.19.

The bend datum of the fused datum with the wire has the passages, the reference and the product of the fused datum
with the wire, so the moves of the images of the points through the wire pair
(`ResolvedChargedData.rightCutMat_wirePair_image`) hold there, and through the host word, four wire pairs, by
`RecordDatum.movesAppend` three times (`ResolvedChargedData.rightCutMat_bendHost_image`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort lrd)
  (E : X.ExtendedReaders) (lawsb : (X.bendWireDatum E false).Laws)

/-- **The moving matrices of the images of the points through the wire pair**: at the output `h` and the input `z`,
`E (P_(z h))ᴴ Eᴴ`. -/
def wirePairMoves (s : σ) (h z : (F.code s).H) :
    Matrix (WordIdx (X.bendWireDatum E false).letterDim [RecordDatum.wireDual, RecordDatum.wire])
      (WordIdx (X.bendWireDatum E false).letterDim [RecordDatum.wireDual, RecordDatum.wire]) ℂ :=
  let U : Matrix (WordIdx (X.bendWireDatum E false).letterDim [RecordDatum.wireDual, RecordDatum.wire])
      (WordIdx (X.bendWireDatum E false).letterDim [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin
          2)]) ℂ :=
    (Matrix.of fun x y => if x = X.fusedWireEquiv E y then (1 : X.L.K) else 0).map X.L.complexEmbedding
  let B : Matrix
      (WordIdx (X.bendWireDatum E false).letterDim [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin
          2)])
      (WordIdx (X.bendWireDatum E false).letterDim [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin
          2)]) ℂ :=
    (passageBlock ((X.frobLetterCarrier R E 0).pass s) z h)ᴴ.submatrix
      (Equiv.prodPUnit (Fin ((X.bendWireDatum E false).letterDim
        (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)))))
      (Equiv.prodPUnit (Fin ((X.bendWireDatum E false).letterDim
        (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)))))
  HMul.hMul (HMul.hMul U B) Uᴴ

/-- **The images of the points moved through the host of the bent wire datum** (Lemmas 15.17 and 13.19): lifts `y_h` of
`γ_j(e_h)`, times a factor `c` passing the fused letter of the left shore, move through the four wire pairs of the
host as `∑_h R(c y_h) ⊗ B_(z h)`, `B` the three-fold `movesAppend` of `wirePairMoves`. -/
theorem rightCutMat_bendHost_image (s : σ) (j : Cd.PlaceQ) {c : (X.bendWireDatum E false).Reg → X.L.K}
    (hc : (X.bendWireDatum E false).SlotComm (wordPassage ((X.bendWireDatum E false).refPassage lawsb)
      [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)]) ((X.bendWireDatum E false).rightMul c))
    (y : (F.code s).H → (X.bendWireDatum E false).Reg → X.L.K)
    (hy : ∀ h t, X.L.complexEmbedding (y h t) = R.image ⟨s, h⟩ j t ()) (z : (F.code s).H) :
    RecordDatum.rightCutMat ((X.bendWireDatum E false).wordPassC lawsb
        ([RecordDatum.wireDual, RecordDatum.wire] ++ ([RecordDatum.wireDual, RecordDatum.wire] ++
          ([RecordDatum.wireDual, RecordDatum.wire] ++ [RecordDatum.wireDual, RecordDatum.wire]))))
        (((X.bendWireDatum E false).rightMul ((X.bendWireDatum E false).prod c (y z))).map X.L.complexEmbedding) =
      ∑ h, ((X.bendWireDatum E false).rightMul ((X.bendWireDatum E false).prod c (y h))).map X.L.complexEmbedding ⊗ₖ
        (X.bendWireDatum E false).movesAppend (X.wirePairMoves R E s)
          ((X.bendWireDatum E false).movesAppend (X.wirePairMoves R E s)
            ((X.bendWireDatum E false).movesAppend (X.wirePairMoves R E s) (X.wirePairMoves R E s))) h z := by
  have hpass : ∀ y'' r r' y', X.L.complexEmbedding ((X.bendWireDatum E false).passage
      (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)) (y'', r) (r', y')) =
      R.carrierPass (X.frobLetterCarrier R E 0) (y'', r) (r', y') :=
    fun y'' r r' y' => X.frob_letterPassage_tie R E 0 y'' r r' y'
  have hmul : ∀ i b c, X.L.complexEmbedding ((X.bendWireDatum E false).mul i (b, c)) =
      Cd.compMul R.ι i (b, c) := fun i b c => X.emb_mul_eq i b c
  have hφ := RecordDatum.obimod_permOMap lawsb (X.fusedWireEquiv E) fun a r r' b => X.fusedWire_passage E a b r r'
  have hU := RecordDatum.unitValC_permOMap lawsb (X.fusedWireEquiv E) fun a r r' b => X.fusedWire_passage E a b r r'
  have hl := fun x => RecordDatum.rightCutMat_letter_carrier_moves lawsb R
    (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)) (X.frobLetterCarrier R E 0) hpass hmul s j y
        hy x
  have hcut := RecordDatum.rightCutMat_wordPassC_moves_cut lawsb hc y _ hl
  have hw := RecordDatum.rightCutMat_wordPassC_moves_of_iso lawsb hφ hU
    (matching_mul_conjTranspose (X.fusedWireEquiv E)) _ _ hcut
  exact RecordDatum.rightCutMat_wordPassC_four_moves lawsb [RecordDatum.wireDual, RecordDatum.wire]
    (fun h => (X.bendWireDatum E false).prod c (y h)) (X.wirePairMoves R E s) hw z
end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
