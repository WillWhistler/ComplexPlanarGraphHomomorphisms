module

public import SymPlGH.Evaluation.Odd.Record.RefinedPieceChart
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimHom
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The comparison reader of a slot fixes the refined piece at a member (Lemma 15.17)

See Lemma 15.17.

The single comparison reader of the slot of a refined piece fixes its cut reader at a member
(`ResolvedChargedData.ExtendedReaders.HeadCuts.slot_comparison_fix_member`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)

/-- If the unit value of a bimodule map `T` is `K D` reindexed, with `D` idempotent and commuting
    with `K`, then the reindexed `D` fixes left multiplication by `x` applied to the reindexed unit
    value of `T`, for every `x`. -/
theorem fix_member_of_split_reader {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
    {u : List (Fin R.letters)} (T : R.OMap u u) (hT : R.OBimod laws T)
    {W Z : Type} [Fintype W] [DecidableEq W] [Fintype Z]
    (e : W ≃ WordIdx R.letterDim u) (f : WordIdx R.letterDim u ≃ Z)
    (K D : Matrix (R.Reg × Z) (R.Reg × Z) ℂ) (hKD : K * D = D * K) (hd : D * D = D)
    (ht : R.unitValC laws T = (K * D).submatrix (Equiv.prodCongr (Equiv.refl _) f)
      (Equiv.prodCongr (Equiv.refl _) f)) (x : R.Reg → L.K) :
    let d := Equiv.prodCongr (Equiv.refl R.Reg) (e.trans f)
    let p := Equiv.prodCongr (Equiv.refl R.Reg) e
    let A := R.leftMulC x ⊗ₖ (1 : Matrix W W ℂ)
    D.submatrix d d * (A * (R.unitValC laws T).submatrix p p) =
      A * (R.unitValC laws T).submatrix p p := by
  intro d p A
  have h : D * (K * D) = K * D := by rw [← Matrix.mul_assoc, ← hKD, Matrix.mul_assoc, hd]
  have hf : D.submatrix d d * (R.unitValC laws T).submatrix p p = (R.unitValC laws T).submatrix p p := by
    rw [ht]
    change D.submatrix d d * (K * D).submatrix d d = (K * D).submatrix d d
    rw [Matrix.submatrix_mul_equiv, h]
  have hm : R.leftMulC x ∈ R.refAlgebra laws :=
    Submodule.subset_span (s := Set.range R.leftMulC) ⟨x, rfl⟩
  have hA : (R.leftMulC x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)).submatrix p p = A := by
    dsimp only [p, A]
    rw [kronecker_submatrix_right, Matrix.submatrix_one_equiv]
  have hc : (R.unitValC laws T).submatrix p p * A = A * (R.unitValC laws T).submatrix p p := by
    rw [← hA, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, R.unitValC_left_comm laws hT hm]
  rw [← hc, ← Matrix.mul_assoc, hf]

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period Fr Lt letterSort lrd} {E : X.ExtendedReaders}

namespace ResolvedChargedData.ExtendedReaders.HeadCuts

open scoped Notation.Er Notation.Ib_Wb_etc

set_option maxHeartbeats 1500000 in
/-- The reindexed leg pair reader of the slot `s` fixes left multiplication by `x` applied to the
    reindexed unit value of the slot mate reader of `p`, for every `x`. -/
theorem slot_comparison_fix_member (H : E.HeadCuts) (HL : H.Legs) (LR : H.LegReads HL)
    (p : Fin (Ib).datum.slotMatePieces) (s : (Ib).datum.SlotPiece)
    (hp : (Ib).datum.slotMateEquiv.symm p = Sum.inl s) (hs : s.2.val < (Ib).datum.readerCount s.1)
    (x : (Rb).Reg → X.L.K) :
    let e := (ExtendedReaders.wireSplitG (Er) ((Ib).datum.smBase p)).symm
    let f := RecordDatum.slotWordEquiv (Wb) hp (ExtendedReaders.cd (X := X) s.1)
    let d := Equiv.prodCongr (Equiv.refl (Rb).Reg) (e.trans f)
    let a := Equiv.prodCongr (Equiv.refl (Rb).Reg) e
    let D := X.legPairReader E.srt E.rs E.img E.act s.1 (H.pieceEquiv s.1 ⟨s.2.val, hs⟩).1
    let Θ := ((Rb).unitValC (lawsb) (RecordDatum.wireSmReader (Wb) (Ib).laws p)).submatrix a a
    D.submatrix d d * (((Rb).leftMulC x ⊗ₖ 1) * Θ) = ((Rb).leftMulC x ⊗ₖ 1) * Θ := by
  intro e f d a D Θ
  let i := (H.pieceEquiv s.1 ⟨s.2.val, hs⟩).1
  let c := (H.pieceEquiv s.1 ⟨s.2.val, hs⟩).2
  have hd : D * D = D := (E.orth s.1 i i).trans (ite_eq_left rfl)
  kernel_exact fix_member_of_split_reader (lawsb) (RecordDatum.wireSmReader (Wb) (Ib).laws p)
    (RecordDatum.obimod_wireSmReader (W := Wb) (Ib).laws (hWb) p) e f (H.cut s.1 c) D
    (H.comm s.1 c i) hd (unitValC_refinedReader_slot H HL LR p s hp hs) x
end ResolvedChargedData.ExtendedReaders.HeadCuts
end SymPlGH.Evaluation.Odd.Record
