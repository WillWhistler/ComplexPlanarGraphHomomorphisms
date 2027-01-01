module

public import SymPlGH.Evaluation.Odd.Record.RefinedPieceChart
public import SymPlGH.Evaluation.Odd.Fine.ActionReaderProd
public import SymPlGH.Evaluation.Odd.Record.LegsX.LegReaderAction
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The reader of a refined slot piece as one sum over the points of its cuts and its legs (Lemmas 15.16 and 15.17)

Lemma 15.17 (the refined pieces `E_c Θ_i`), Lemma 15.16 (the centre cut), Lemma 15.17.

When the head cut of a refined slot piece is the product `D^L D^R D^Z` of three action readers and the last commutes
with `D^L D^R` and with the old piece `D^L D^R Θ` of the slot, the reader of the piece at the bend wire datum is
the sum over the tuples `(((h_L, h_R), λ), z)` of `(r_L r_R r_λ r_Z) ⊗ ((α_(h_L) β_(h_R) act_λ) ρ^Z_z)`, with
`act_λ` the action of the tuple of coordinates of the legs of the reader, reindexed along the matching `slotWordEquiv`
(`HeadCuts.unitValC_refinedReader_slot_expand`): the input `hrd` of
`RecordDatum.wordMatChart_piece_placeCut_rows_centre`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {G W : Type} [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq W]

/-- **The refined piece as one sum over tuples of coordinates, from the commutation on the old piece**
(Lemma 15.17): with `D^Z` commuting with `D^L D^R` and with the old piece `D^L D^R Θ`,
`D^L D^R D^Z Θ = ∑_(((h_L, h_R), h), z) (r_L r_R r_J r_Z) ⊗ ((α_(h_L) β_(h_R) ρ_h) ρ^Z_z)`. -/
theorem refinedPiece_expand_range {HL HR HJ HZ : Type} [Fintype HL] [Fintype HR] {_ : Fintype HJ} [Fintype HZ]
    (rL : HL → Matrix G G ℂ) (αL : HL → Matrix W W ℂ) (rR : HR → Matrix G G ℂ) (αR : HR → Matrix W W ℂ)
    (rJ : HJ → Matrix G G ℂ) (ρJ : HJ → Matrix W W ℂ) (rZ : HZ → Matrix G G ℂ) (ρZ : HZ → Matrix W W ℂ)
    (hcross : (∑ x, rL x ⊗ₖ αL x) * (∑ y, rR y ⊗ₖ αR y) * (∑ z, rZ z ⊗ₖ ρZ z) =
      (∑ z, rZ z ⊗ₖ ρZ z) * ((∑ x, rL x ⊗ₖ αL x) * (∑ y, rR y ⊗ₖ αR y)))
    (hcomm : (∑ z, rZ z ⊗ₖ ρZ z) * ((∑ x, rL x ⊗ₖ αL x) * (∑ y, rR y ⊗ₖ αR y) * (∑ h, rJ h ⊗ₖ ρJ h)) =
      (∑ x, rL x ⊗ₖ αL x) * (∑ y, rR y ⊗ₖ αR y) * (∑ h, rJ h ⊗ₖ ρJ h) * (∑ z, rZ z ⊗ₖ ρZ z)) :
    (∑ x, rL x ⊗ₖ αL x) * (∑ y, rR y ⊗ₖ αR y) * (∑ z, rZ z ⊗ₖ ρZ z) * (∑ h, rJ h ⊗ₖ ρJ h) =
      ∑ t : ((HL × HR) × HJ) × HZ, (rL t.1.1.1 * rR t.1.1.2 * rJ t.1.2 * rZ t.2) ⊗ₖ
        (αL t.1.1.1 * αR t.1.1.2 * ρJ t.1.2 * ρZ t.2) := by
  rw [hcross, Matrix.mul_assoc, hcomm, sum_kron_mul_sum_kron, sum_kron_mul_sum_kron, sum_kron_mul_sum_kron]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period Fr Lt letterSort lrd} {E : X.ExtendedReaders}

namespace ResolvedChargedData.ExtendedReaders.HeadCuts

open scoped Notation.Er Notation.Ib_Wb_etc RNatCell.Notation.i₀

set_option hygiene false in
local notation "Yp" => WordIdx X.base.letterDim (X.pairOf s.1)

/-- **The reader of a refined slot piece as one sum over the points of its cuts and its legs**
(Lemmas 15.16 and 15.17): with the head cut of the piece `D^L D^R D^Z` (action readers), `D^Z`
commuting with `D^L D^R` and with the old
piece `D^L D^R Θ_(i₀)`, the reader of the piece is `∑_(((h_L, h_R), λ), z) (r_L r_R r_λ r_Z) ⊗ ((α_(h_L) β_(h_R) act_λ)
ρ^Z_z)` along `slotWordEquiv`. -/
theorem unitValC_refinedReader_slot_expand (H : E.HeadCuts) (HL : H.Legs) (LR : H.LegReads HL)
    (p : Fin (Ib).datum.slotMatePieces) (s : (Ib).datum.SlotPiece)
    (hp : (Ib).datum.slotMateEquiv.symm p = Sum.inl s) (hs : s.2.val < (Ib).datum.readerCount s.1)
    {Λ' : Type} [Fintype Λ'] (eq : Λ' ≃ E.legΛ s.1) {QL QR QZ : Type} [Fintype QL] [Fintype QR] [Fintype QZ]
    (gL : QL → Fin X.base.rdim → ℂ) (αL : QL → Matrix (Yp) (Yp) ℂ)
    (gR : QR → Fin X.base.rdim → ℂ) (αR : QR → Matrix (Yp) (Yp) ℂ)
    (gZ : QZ → Fin X.base.rdim → ℂ) (ρZ : QZ → Matrix (Yp) (Yp) ℂ)
    (hcut : H.cut s.1 (H.pieceEquiv s.1 ⟨s.2.val, hs⟩).2 =
      actionReader X.mB gL αL * actionReader X.mB gR αR * actionReader X.mB gZ ρZ)
    (hcross : actionReader X.mB gL αL * actionReader X.mB gR αR * actionReader X.mB gZ ρZ =
      actionReader X.mB gZ ρZ * (actionReader X.mB gL αL * actionReader X.mB gR αR))
    (hcomm : actionReader X.mB gZ ρZ *
        (actionReader X.mB gL αL * actionReader X.mB gR αR * X.legPairReader E.srt E.rs E.img E.act s.1 (i₀)) =
      actionReader X.mB gL αL * actionReader X.mB gR αR * X.legPairReader E.srt E.rs E.img E.act s.1 (i₀) *
        actionReader X.mB gZ ρZ) :
    (Rb).unitValC (lawsb) (RecordDatum.wireSmReader (Wb) (Ib).laws p) =
      (∑ t : ((QL × QR) × Λ') × QZ, (rightMulM X.mB (gL t.1.1.1) * rightMulM X.mB (gR t.1.1.2) *
          rightMulM X.mB (E.legImg s.1 (i₀) (eq t.1.2)) * rightMulM X.mB (gZ t.2)) ⊗ₖ
        (αL t.1.1.1 * αR t.1.1.2 * E.legAct s.1 (eq t.1.2) * ρZ t.2)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (RecordDatum.slotWordEquiv (Wb) hp (ExtendedReaders.cd (X := X) s.1)))
        (Equiv.prodCongr (Equiv.refl _) (RecordDatum.slotWordEquiv (Wb) hp (ExtendedReaders.cd (X := X) s.1))) := by
  have e := E.legPairReader_eq_action s.1 (i₀)
  rw [e] at hcomm
  rw [unitValC_refinedReader_slot H HL LR p s hp hs, hcut, e]
  unfold actionReader at hcross hcomm ⊢
  rw [Fine.refinedPiece_expand_range _ _ _ _ _ _ _ _ hcross hcomm]
  congr 1
  letI : Fintype (E.legΛ s.1) := @finProdT.instFintype _ _ (fun t => E.fintypeΛ s.1 t)
  exact (Fintype.sum_equiv (((Equiv.refl (QL × QR)).prodCongr eq).prodCongr (Equiv.refl QZ)) _ _
    fun _ => rfl).symm

end ResolvedChargedData.ExtendedReaders.HeadCuts

end SymPlGH.Evaluation.Odd.Record
