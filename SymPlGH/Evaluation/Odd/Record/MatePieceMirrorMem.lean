module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceMatesAll
public import SymPlGH.Evaluation.Odd.Record.Piece.Notation

/-!
# The genuine dual piece of a reader slot at a member is the mirror of the piece of the slot at the transported
member (Lemmas 15.17 and 15.18)

Lemma 15.18 (the genuine dual piece of a slot is the mate of its piece), Lemma 15.17 (members carried member to member
by the readers), Lemma 15.17.

A member `c₀` need not pass the letters. When the mate of the reader of the slot piece carries `c₀` to a member `c₁`
(`ocut c₀ Θ^∨ = rcut c₁ Θ^∨`), the cut genuine dual piece at `c₀` is the adjoint of the mate of the cut piece of the
slot at `c₁`, read on the same side (`RecordVacua.FusedLetters.mateAdjoint_slotPiece_mate_of_transport`). At an atom
passing the letters `c₁ = c₀`, and this is `RecordVacua.FusedLetters.mateAdjoint_slotPiece_mate`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {W : R.WireLetters}

namespace RecordVacua.FusedLetters

variable {laws : R.Laws} {hW : W.Laws} {X : RecordVacua (adjoinWire_laws laws hW)} (F : X.FusedLetters)
  (d : Fin (R.adjoinWire W).letters)

open scoped Notation.baseW_lawsW Notation.Zs

/-- **The adjoint of the mate of a cut piece at a transported member is the cut piece of its mate**
(Section 15): for central `c₀`, `c₁` with `c₀` self-adjoint and the mate of the reader of the first piece carrying
`c₀` to `c₁`, the adjoint of the mate of the first piece cut at `c₁` is the second piece cut at `c₀`. -/
theorem mateAdjoint_pieceCutAt_of_transport (snake : R.Snake) (hsb : R.StandardBends) {c₀ c₁ : R.Reg → L.K}
    (hc₀ : (R.adjoinWire W).IsCentral c₀) (hs₀ : (R.adjoinWire W).star c₀ = c₀)
    (hc₁ : (R.adjoinWire W).IsCentral c₁)
    (aS aM : Fin R.slotMatePieces) (he : (R.adjoinWire W).dual (baseW aS) = baseW aM)
    (hrdm : HEq (mateLetter lawsW (baseW aS) (wireSmReader W laws aS)) (wireSmReader W laws aM))
    (htr : ocut (R.adjoinWire W) c₀ (mateLetter lawsW (baseW aS) (wireSmReader W laws aS)) =
      rcut lawsW c₁ (mateLetter lawsW (baseW aS) (wireSmReader W laws aS))) (s : Bool)
    (hS : F.fl (baseW aS) = [fusedX (R.adjoinWire W) d s, fusedY (R.adjoinWire W) d s])
    (hM : F.fl (baseW aM) = [fusedX (R.adjoinWire W) d s, fusedY (R.adjoinWire W) d s])
    (PZ : ExactPairing (Zs s) (Zs s))
    (hη : PZ.coevaluation' = wordRd lawsW (ocast (R.adjoinWire W) rfl (congrArg (fun x => [baseW aS, x]) he)
        (ocup lawsW (baseW aS))) ≫
      (wordRd lawsW (ocast (R.adjoinWire W) rfl hS (F.φ (baseW aS))) ⊗ₘ
        wordRd lawsW (ocast (R.adjoinWire W) rfl hM (F.φ (baseW aM)))))
    (hε : PZ.evaluation' = (wordRd lawsW (oadj lawsW (ocast (R.adjoinWire W) rfl hM (F.φ (baseW aM)))) ⊗ₘ
        wordRd lawsW (oadj lawsW (ocast (R.adjoinWire W) rfl hS (F.φ (baseW aS))))) ≫
      wordRd lawsW (ocast (R.adjoinWire W) (congrArg (fun x => [x, baseW aS]) he) rfl (ocap lawsW (baseW aS)))) :
    mateAdjoint (wordDagger lawsW) PZ PZ (F.pieceCutAt (laws := laws) (hW := hW) d c₁ s aS hS) =
      F.pieceCutAt (laws := laws) (hW := hW) d c₀ s aM hM := by
  have hrd := obimod_wireSmReader laws hW aS
  have h := wordRd_mate_conj lawsW he (obimod_ocast _ _ (F.obimod_φ _))
    (obimod_ocast _ _ (F.obimod_φ _)) (F.ocast_φ_iso (laws := laws) (hW := hW) _ hS)
    (F.ocast_φ_iso (laws := laws) (hW := hW) _ hM) PZ hη hε (obimod_ocut hc₁ hrd)
  have e : ocast (R.adjoinWire W) (congrArg (fun x => [x]) he) (congrArg (fun x => [x]) he)
      (mateLetter lawsW (baseW aS) (ocut (R.adjoinWire W) c₁ (wireSmReader W laws aS))) =
      ocut (R.adjoinWire W) c₀ (wireSmReader W laws aM) := by
    rw [mateLetter_ocut hc₁ hrd, ← htr, ocast_ocut_comm]
    rw [eq_of_heq ((heq_ocast _ _ _).trans hrdm)]
  unfold mateAdjoint pieceCutAt
  rw [h, e]
  exact adjoint_wordRd_piece lawsW (obimod_ocast _ _ (F.obimod_φ _)) hc₀ hs₀
    (obimod_wireSmReader laws hW aM) (wireSmReader_adj laws hW snake hsb aM)

/-- **The adjoint of the mate of a cut piece at a transported member, for a pairing given by its coevaluation**
(Section 15). -/
theorem mateAdjoint_pieceCutAt_of_coev_transport (snake : R.Snake) (hsb : R.StandardBends)
    (snakeW : (R.adjoinWire W).Snake) {c₀ c₁ : R.Reg → L.K} (hc₀ : (R.adjoinWire W).IsCentral c₀)
    (hs₀ : (R.adjoinWire W).star c₀ = c₀) (hc₁ : (R.adjoinWire W).IsCentral c₁) (aS aM : Fin R.slotMatePieces)
    (he : (R.adjoinWire W).dual (baseW aS) = baseW aM)
    (hrdm : HEq (mateLetter lawsW (baseW aS) (wireSmReader W laws aS)) (wireSmReader W laws aM))
    (htr : ocut (R.adjoinWire W) c₀ (mateLetter lawsW (baseW aS) (wireSmReader W laws aS)) =
      rcut lawsW c₁ (mateLetter lawsW (baseW aS) (wireSmReader W laws aS))) (s : Bool)
    (hS : F.fl (baseW aS) = [fusedX (R.adjoinWire W) d s, fusedY (R.adjoinWire W) d s])
    (hM : F.fl (baseW aM) = [fusedX (R.adjoinWire W) d s, fusedY (R.adjoinWire W) d s])
    (PZ : ExactPairing (Zs s) (Zs s))
    (hη : PZ.coevaluation' = wordRd lawsW (ocast (R.adjoinWire W) rfl (congrArg (fun x => [baseW aS, x]) he)
        (ocup lawsW (baseW aS))) ≫
      (wordRd lawsW (ocast (R.adjoinWire W) rfl hS (F.φ (baseW aS))) ⊗ₘ
        wordRd lawsW (ocast (R.adjoinWire W) rfl hM (F.φ (baseW aM))))) :
    mateAdjoint (wordDagger lawsW) PZ PZ (F.pieceCutAt (laws := laws) (hW := hW) d c₁ s aS hS) =
      F.pieceCutAt (laws := laws) (hW := hW) d c₀ s aM hM := by
  obtain ⟨P, hηP, hεP⟩ := exists_letterConjPairing lawsW snakeW he (obimod_ocast _ _ (F.obimod_φ _))
    (obimod_ocast _ _ (F.obimod_φ _)) (F.ocast_φ_iso (laws := laws) (hW := hW) _ hS)
    (F.ocast_φ_coiso (laws := laws) (hW := hW) _ hS) (F.ocast_φ_iso (laws := laws) (hW := hW) _ hM)
    (F.ocast_φ_coiso (laws := laws) (hW := hW) _ hM)
  have e : PZ = P := exactPairing_ext_of_coevaluation (hη.trans hηP.symm)
  subst e
  exact F.mateAdjoint_pieceCutAt_of_transport d snake hsb hc₀ hs₀ hc₁ aS aM he hrdm htr s hS hM _ hηP hεP

/-- **The cut genuine dual piece of a reader slot at a member is the mirror of the cut piece of the slot at the
transported member** (Lemmas 15.17 and 15.18). -/
theorem mateAdjoint_slotPiece_mate_of_transport (snake : R.Snake) (hsb : R.StandardBends)
    (snakeW : (R.adjoinWire W).Snake)
    (hfl : ∀ a, F.fl (baseW a) = [(R.adjoinWire W).dual d, d] ∨ F.fl (baseW a) = [d, (R.adjoinWire W).dual d])
    {c₀ c₁ : R.Reg → L.K} (hc₀ : (R.adjoinWire W).IsCentral c₀) (hs₀ : (R.adjoinWire W).star c₀ = c₀)
    (hc₁ : (R.adjoinWire W).IsCentral c₁) (hdual : ∀ a, (R.adjoinWire W).dual (baseW a) = baseW a)
    (P₁ : ExactPairing (⟨[d]⟩ : WordCat lawsW) ⟨[(R.adjoinWire W).dual d]⟩)
    (P₂ : ExactPairing (⟨[(R.adjoinWire W).dual d]⟩ : WordCat lawsW) ⟨[d]⟩)
    (hpair : ∀ (s : Bool) (c c' : Fin (R.adjoinWire W).letters) (he : (R.adjoinWire W).dual c = c')
      (h : F.fl c = [fusedX (R.adjoinWire W) d s, fusedY (R.adjoinWire W) d s])
      (h' : F.fl c' = [fusedX (R.adjoinWire W) d s, fusedY (R.adjoinWire W) d s]),
      (fusedSelfPairing d P₁ P₂ s).coevaluation' = wordRd lawsW (ocast (R.adjoinWire W) rfl
          (congrArg (fun x => [c, x]) he) (ocup lawsW c)) ≫
        (wordRd lawsW (ocast (R.adjoinWire W) rfl h (F.φ c)) ⊗ₘ wordRd lawsW (ocast (R.adjoinWire W) rfl h' (F.φ c'))))
    (b : Fin R.letters) (j : Fin (R.readerCount b))
    (htr : ocut (R.adjoinWire W) c₀ (mateLetter lawsW _ (wireSmReader W laws (R.smPieceAt b (some j)))) =
      rcut lawsW c₁ (mateLetter lawsW _ (wireSmReader W laws (R.smPieceAt b (some j))))) :
    ∃ hs : F.side d (base := baseW) (R.smPieceAt b (some j)) = F.side d (base := baseW) (R.smMateAt b j),
      mateAdjoint (wordDagger lawsW) (fusedSelfPairing d P₁ P₂ (F.side d (base := baseW) (R.smMateAt b j)))
          (fusedSelfPairing d P₁ P₂ (F.side d (base := baseW) (R.smMateAt b j)))
          (eqToHom (congrArg (fun s => Zs s) hs).symm ≫
            (wordRd lawsW (oadj lawsW (F.pieceφ d hfl (R.smPieceAt b (some j)))) ≫
              wordRd lawsW (ocut (R.adjoinWire W) c₁ (wireSmReader W laws (R.smPieceAt b (some j)))) ≫
                wordRd lawsW (F.pieceφ d hfl (R.smPieceAt b (some j)))) ≫
            eqToHom (congrArg (fun s => Zs s) hs)) =
        wordRd lawsW (oadj lawsW (F.pieceφ d hfl (R.smMateAt b j))) ≫
          wordRd lawsW (ocut (R.adjoinWire W) c₀ (wireSmReader W laws (R.smMateAt b j))) ≫
            wordRd lawsW (F.pieceφ d hfl (R.smMateAt b j)) := by
  have hb : baseW (R.smMateAt b j) = baseW (R.smPieceAt b (some j)) :=
    (adjoinWire_dual_smBase_pieceAt b j).symm.trans (hdual _)
  have hs : F.side d (base := baseW) (R.smPieceAt b (some j)) = F.side d (base := baseW) (R.smMateAt b j) := by
    unfold FusedLetters.side
    rw [hb]
  have h' : F.fl (baseW (R.smPieceAt b (some j))) = [fusedX (R.adjoinWire W) d (F.side d (base := baseW)
      (R.smMateAt b j)), fusedY (R.adjoinWire W) d (F.side d (base := baseW) (R.smMateAt b j))] := by
    rw [← hs]
    exact fl_side hfl _
  refine ⟨hs, ?_⟩
  have hc := F.pieceCutAt_side (laws := laws) (hW := hW) d c₁ (R.smPieceAt b (some j)) _ _ hs (fl_side hfl _) h'
  have hm := F.mateAdjoint_pieceCutAt_of_coev_transport (laws := laws) (hW := hW) d snake hsb snakeW hc₀ hs₀ hc₁
    (R.smPieceAt b (some j)) (R.smMateAt b j) (adjoinWire_dual_smBase_pieceAt b j)
    (heq_mateLetter_wireSmReader laws hW b j) htr _ h' (fl_side hfl _) _
    (hpair _ _ _ (adjoinWire_dual_smBase_pieceAt b j) h' (fl_side hfl _))
  exact (congrArg (mateAdjoint (wordDagger lawsW) _ _) hc).trans hm

end RecordVacua.FusedLetters

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
