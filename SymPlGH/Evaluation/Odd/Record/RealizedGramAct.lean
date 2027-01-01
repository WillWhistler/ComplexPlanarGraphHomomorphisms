module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootTerm

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Gram of a realized state is actual

Lemma 15.17 and Section 13.

At a placement of the member frame with an isometric opening `ι`, read in `ℂ`, the value at the unit of `W^* W` for a
state `W` of the datum whose complex reading is realized is zero or the compression of a frame state on the reference
with the empty block that is a member (`LinePlacement.gram_frameAct_of_realized`), when the unit of the datum is the
compression of a frame unit that is a member: the realized map `W W^*` applied to the frame unit is that state. This
is the argument of `LinePlacement.RootPieces.rootTerm_frameAct` for any realized state.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ## The realized pieces at a placement of the member frame -/


namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) {ι : Matrix T D.Reg ℂ} (laws : D.Laws)

include laws in
/-- **The Gram of a realized state is zero or actual** (Section 15). -/
theorem gram_frameAct_of_realized (hι : ιᴴ * ι = 1) (adj : Rp.AdjointClosed) (frameUnit : T → ℂ)
    (hunit : ∀ r, L.complexEmbedding (D.unit r) = (ιᴴ *ᵥ frameUnit) r)
    (unitF : (Matrix.of fun t (_ : Unit) => frameUnit t : Matrix T Unit ℂ) ∈ Rp.currentCodeMapBank
      (shores (.empty : Word (Letter Rp))) (shores Lp.frameWord) (currents (.empty : Word (Letter Rp)))
      (currents Lp.frameWord) (emptyChart qP) Lp.frameChart)
    {w : List (Fin D.letters)} (W : Matrix (D.Reg × WordIdx D.letterDim w) (D.Reg × WordIdx D.letterDim []) L.K)
    (hR : Lp.Realized ι (.prod .ref (.word [])) (.prod .ref (.word w)) (W.map L.complexEmbedding)) :
    (fun i => L.complexEmbedding (D.gramValue W i)) = 0 ∨
      lineFrameAct Lp.placement ι (fun i => L.complexEmbedding (D.gramValue W i)) := by
  obtain ⟨G, hG, fG, -⟩ := hR.comp Lp ι (hR.adjoint Lp hι adj)
  set W' := W.map L.complexEmbedding with hW'
  set v : Shape.Idx T D.letterDim (.prod .ref (.word [])) → ℂ := fun tu => frameUnit tu.1 with hv
  set wst : T → ℂ := fun t => (G *ᵥ v) (t, ()) with hwst
  have hgram : (fun i => L.complexEmbedding (D.gramValue W i)) = ιᴴ *ᵥ wst := by
    funext i
    have key := congrArg (fun M => (M *ᵥ v) (i, ())) fG
    have e1 : ((lineOpenR ι (.prod .ref (.word [])) * G) *ᵥ v) (i, ()) = (ιᴴ *ᵥ wst) i := by
      rw [← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hwst]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Fintype.univ_unit, Finset.sum_singleton]
      change ιᴴ i t * (1 : Matrix Unit Unit ℂ) () () * _ = _
      rw [Matrix.one_apply_eq, mul_one]
    have e2 : (((W'ᴴ * W') * lineOpenR ι (.prod .ref (.word []))) *ᵥ v) (i, ()) =
        L.complexEmbedding (D.gramValue W i) := by
      rw [← Matrix.mulVec_mulVec]
      simp only [RecordDatum.gramValue, map_sum, map_mul, hunit]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton]
      refine Finset.sum_congr rfl fun b _ => ?_
      first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | congr 1
      · rw [← Matrix.map_apply (f := L.complexEmbedding), Matrix.map_mul, laws.map_adj]
      · refine Finset.sum_congr rfl fun t _ => ?_
        change ιᴴ b t * (1 : Matrix Unit Unit ℂ) () () * frameUnit t = ιᴴ b t * frameUnit t
        rw [Matrix.one_apply_eq, mul_one]
    rw [← e2, ← key, e1]
  rcases hG with hG0 | ⟨c, hc, hmem⟩
  · left
    rw [hgram]
    funext i
    simp [hwst, hG0, Matrix.mulVec, dotProduct]
  · right
    refine ⟨wst, ?_, hgram⟩
    have ser := Rp.currentCodeMapBank_series (by convert Lp.shapeChart_iso (.prod .ref (.word [])))
      (Lp.frameUnitCol_mem frameUnit unitF) hmem
    have drop := bank_tensorEmpty_target ser
    have bm := Lp.bankMem_toEmptyBlock drop
    have bm' := lineBankMem_smul Lp.placement c⁻¹ (inv_ne_zero hc) bm
    refine (congrArg (lineBankMem D sortP T Lp.placement _ _) ?_).mp bm'
    ext i ⟨⟩
    refine (rfl : _ = c⁻¹ * ((c • G * (Matrix.of fun tu _ => frameUnit tu.1 :
      Matrix (Shape.Idx T D.letterDim (.prod .ref (.word []))) Unit ℂ) :
        Matrix (Shape.Idx T D.letterDim (.prod .ref (.word []))) Unit ℂ)
      ((Equiv.prodPUnit T).symm (Lp.emptyEquiv i)) ())).trans ?_
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    simp only [Matrix.mul_apply, Matrix.of_apply, slotStateCol, hwst, hv, Matrix.mulVec, dotProduct]
    rfl

end LinePlacement

end SymPlGH.Evaluation.Odd.Record
