module

public import SymPlGH.Evaluation.Odd.Record.HostFactorMoves
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceFactorWordMoves

/-!
# The reference factors of a slot reader moved through a host word of four wire pairs (Lemmas 15.17 and 13.19)

Lemma 15.17 (an old passage can move the points; for a word, the later whole factors pass all
preceding physical letters before acting at their reached supports), Lemma 13.19.

For a central element `c` passing the embedded letters and lifts `y_h` of the images `γ_j(e_h)` of a code at a place,
the factors `R(c y_h)` move through any host word equal to four wire pairs `[V^∨, V]` as `∑_h R(c y_h) ⊗ B_(h z)`,
with `B` the three-fold `movesAppend` of the moves through one wire pair, reindexed along the word
(`ResolvedChargedData.rightCutMat_host_image`).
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

/-- **The moving matrices of the images through the host word of four wire pairs**: the three-fold `movesAppend` of
the moves through one wire pair. -/
def hostPairMoves (s : σ) (h z : (F.code s).H) :
    Matrix (WordIdx (X.bendWireDatum E false).letterDim
        ([RecordDatum.wireDual, RecordDatum.wire] ++ ([RecordDatum.wireDual, RecordDatum.wire] ++
          ([RecordDatum.wireDual, RecordDatum.wire] ++ [RecordDatum.wireDual, RecordDatum.wire]))))
      (WordIdx (X.bendWireDatum E false).letterDim
        ([RecordDatum.wireDual, RecordDatum.wire] ++ ([RecordDatum.wireDual, RecordDatum.wire] ++
          ([RecordDatum.wireDual, RecordDatum.wire] ++ [RecordDatum.wireDual, RecordDatum.wire])))) ℂ :=
  (X.bendWireDatum E false).movesAppend (X.wirePairMoves R E s)
    ((X.bendWireDatum E false).movesAppend (X.wirePairMoves R E s)
      ((X.bendWireDatum E false).movesAppend (X.wirePairMoves R E s) (X.wirePairMoves R E s))) h z

/-- **The reference factors of a slot reader moved through a host word of four wire pairs** (Lemmas 15.17 and 13.19):
for `c` central and passing the embedded letters, lifts `y_h` of `γ_j(e_h)` and a word `hw` equal to four wire pairs,
`R(c y_z)` moves through `hw` as `∑_h R(c y_h) ⊗ B_(h z)`, `B` the moves `hostPairMoves` reindexed along `hw`. -/
theorem rightCutMat_host_image (s : σ) (j : Cd.PlaceQ) {c : (X.bendWireDatum E false).Reg → X.L.K}
    (hc : (X.bendWireDatum E false).LetterCentralOn lawsb (Set.range RecordDatum.wemb) c)
    (y : (F.code s).H → (X.bendWireDatum E false).Reg → X.L.K)
    (hy : ∀ h t, X.L.complexEmbedding (y h t) = R.image ⟨s, h⟩ j t ())
    {hw : List (Fin (X.bendWireDatum E false).letters)}
    (hhw : hw = [RecordDatum.wireDual, RecordDatum.wire] ++ ([RecordDatum.wireDual, RecordDatum.wire] ++
      ([RecordDatum.wireDual, RecordDatum.wire] ++ [RecordDatum.wireDual, RecordDatum.wire]))) (z : (F.code s).H) :
    RecordDatum.rightCutMat ((X.bendWireDatum E false).wordPassC lawsb hw)
        (((X.bendWireDatum E false).rightMul ((X.bendWireDatum E false).prod c (y z))).map X.L.complexEmbedding) =
      ∑ h, ((X.bendWireDatum E false).rightMul ((X.bendWireDatum E false).prod c (y h))).map X.L.complexEmbedding ⊗ₖ
        (X.hostPairMoves R E s h z).submatrix (Equiv.cast (congrArg (WordIdx (X.bendWireDatum E false).letterDim) hhw))
          (Equiv.cast (congrArg (WordIdx (X.bendWireDatum E false).letterDim) hhw)) := by
  exact RecordDatum.rightCutMat_moves_of_word_eq lawsb hhw
    (fun h => ((X.bendWireDatum E false).rightMul ((X.bendWireDatum E false).prod c (y h))).map X.L.complexEmbedding)
    (X.hostPairMoves R E s) (fun x => X.rightCutMat_bendHost_image R E lawsb s j
      (RecordDatum.slotComm_rightMul_of_letterCentralOn lawsb hc _ fun b hb => ⟨_, (List.mem_singleton.1 hb).symm⟩)
      y hy x) z

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
