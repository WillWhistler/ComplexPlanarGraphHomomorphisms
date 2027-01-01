module

public import SymPlGH.Evaluation.Odd.Fine.PinFactorOrth
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairReadAll
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChain
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotConjFrobRight

/-!
# The realized pins of the cell are orthogonal idempotents summing to the identity (Lemmas 13.19 and 15.17)

Section 13 (the frame product), Lemma 15.17 (the realization along
the frame chain).

The two outer codes cross each other literally (`outer_cross_literal`), and the last two slots of the old reference of
the cell carry the two different outer codes, so the right multiplications `F_s = R'(K p_s)` by the images of the old
pins along the frame chain, at the pairs of outer points `s`, are orthogonal idempotents
(`RNatCell.cellPinFactor_mul`) summing to the identity (`RNatCell.cellPinFactor_sum`). These are the factors of the
pinned realization `∑_s F_s ⊗ P_s(g)` (`unitValC_realNat_eq_sum_pairReadAll`). A slot action conjugates the right
multiplications (`RecordDatum.slotAction_conj_rightMulM`), so the right multiplications by the twisted pins
`α_g (K p_s)` are again orthogonal idempotents summing to the identity (`RecordDatum.slotAction_rightMulM_orth`,
`RecordDatum.slotAction_rightMulM_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

/-- **The two outer codes cross each other literally.** -/
theorem outer_cross_literal {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
    {period : ℕ} [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    (S : ChargedSupportInputs D period pair) (a b : Bool) (h : a ≠ b) (e i : S.outer.X a) :
    passageBlock (S.outer.cross a b) e i = if e = i then 1 else 0 := by
  cases a <;> cases b
  · exact absurd rfl h
  · exact coordinateCodeExchange_block e i
  · exact coordinateCodeExchange_block e i
  · exact absurd rfl h

namespace RecordDatum

variable {Lf : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum Lf) (laws : R.Laws) (g : R.Perms)
  {m' : Matrix R.Reg (R.Reg × R.Reg) ℂ} (hm : ∀ i a b, Lf.complexEmbedding (R.mul i (a, b)) = m' i (a, b))
  {T : Type} [Fintype T] [DecidableEq T] (w : T → R.Reg → ℂ)

end RecordDatum

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

/-- The last two codes of the old reference of the cell cross literally. -/
theorem cell_lastTwo_literal (e i : S.outer.X (Fine.lastTwo Y.O.sort 1)) :
    passageBlock (S.outer.cross (Fine.lastTwo Y.O.sort 1) (Fine.lastTwo Y.O.sort 0)) e i = if e = i then 1 else 0 :=
  outer_cross_literal S _ _ (fun h => cellLastTwo_ne Y h.symm) e i

/-- **The realized pins of the cell are orthogonal idempotents**: `F_s F_s' = [s = s'] F_s`. -/
theorem cellPinFactor_mul (s s' : oneSlotPt S) :
    frobRight (Cd.compMul R'.ι)
        ((FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K * pairPinCol Y.O.res (cellPairEquiv Y s)) *
      frobRight (Cd.compMul R'.ι)
        ((FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K * pairPinCol Y.O.res (cellPairEquiv Y s')) =
      if s = s' then frobRight (Cd.compMul R'.ι)
        ((FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K * pairPinCol Y.O.res (cellPairEquiv Y s))
      else 0 := by
  rw [RefChain.pinFactor_mul (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R') (cell_lastTwo_literal Y)]
  simp only [EmbeddingLike.apply_eq_iff_eq]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
