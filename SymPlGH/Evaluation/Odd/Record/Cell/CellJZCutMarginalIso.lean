module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPushGram
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostDBPos
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopySupportSum
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJFineCutCard
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacStandard
public import SymPlGH.Evaluation.Odd.Record.JointRightOfLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The whole marginal is a scaled isometry with the eigenvalue of the end cut (Lemma 15.17)

Lemma 15.17 (the normalized first position map), Lemma 15.17 (the unit
`n^(1/2) ι ⊗ ι / d_B`), Lemma 15.17 (the scale of the centre code), Lemma 15.17.

* `jzCutPos_codeReadR_gram`, `cellJZCutPushD_gram`: on the sub-code of the whole range the push-forward `M` of the
  comparison code to the centre has `M Mᴴ = |S| |T|`;
* `marginalScale_normSq`: with `λ = b_J / b_Z`, `|λ|² |S| |T| = n |S| |T| / (d_B s_T s_F)`, from
  `|b_J|² = n / (d_B² (s_T s_F)²)` and `|b_Z|² = 1 / (d_B s_T s_F)`; the host carrier of the fine cut has `|S| |T|`
  coordinates (`jFineCut_card_cHost`);
* `marginal_gram_endScale`: the whole marginal `f = λ Mᴴ` has `fᴴ f = k` with `k = n |Y| / (d_B s_T s_F)`
  ;
* `rangeIso_of_gram`: from a reading `dᴴ E = V fᴴ` and `fᴴ f = k`, every `Eᴴ d v` is `f z` with `fᴴ f z = k z`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

/-- **A reading through a scaled isometry gives scaled-isometric preimages**: from `dᴴ E = V fᴴ` and `fᴴ f = k`, every
`Eᴴ d v` is `f z` with `fᴴ f z = k z` (`z = Vᴴ v`). -/
theorem rangeIso_of_gram {Pn A H Z : Type} [Fintype Pn] [Fintype A] [Fintype H] [Fintype Z] [DecidableEq Z]
    (E : Matrix Pn H ℂ) (d : Matrix Pn A ℂ) (V : Matrix A Z ℂ) (f : Matrix H Z ℂ) {k : ℂ}
    (h1 : dᴴ * E = V * fᴴ) (hff : fᴴ * f = k • 1) (v : A → ℂ) :
    ∃ z : Z → ℂ, fᴴ *ᵥ (f *ᵥ z) = k • z ∧ f *ᵥ z = Eᴴ *ᵥ (d *ᵥ v) := by
  have h2 : Eᴴ * d = f * Vᴴ := by
    have h' := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose] at h'
    exact h'
  refine ⟨Vᴴ *ᵥ v, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, hff, Matrix.smul_mulVec, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h2]

/-- The unit in the second position applied to a vector. -/
theorem mulVec_unitInSecond {Kt : Type} [Fintype Kt] [DecidableEq Kt] (η v : Kt → ℂ) :
    ComplexRecordData.unitInSecond η *ᵥ v = fun p => v p.1 * η p.2 := by
  funext p
  simp only [ComplexRecordData.unitInSecond, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- The scale identity of the whole marginal. -/
theorem marginalScale_identity (bJ bZ n T b s sN TS : ℂ) (hJ : star bJ * bJ = n / (b ^ 2 * s ^ 2))
    (hZ : star bZ * bZ = (b * s)⁻¹) (hT : T = TS) (hsN : sN = s) (hb : b ≠ 0) (hs : s ≠ 0) :
    star (bJ / bZ) * (bJ / bZ) * TS = n * T / (b * sN) := by
  rw [star_div₀, div_mul_div_comm, hJ, hZ, hT, hsN]
  field_simp

/-- The Gram of a push-forward read in a unitary: `(vᴴ R)ᴴ (vᴴ R)ᴴᴴ = Rᴴ R` when `v vᴴ = 1`. -/
theorem push_gram {A B K : Type} [Fintype A] [Fintype B] [Fintype K] [DecidableEq A] [DecidableEq B]
    (v : Matrix B K ℂ) (R : Matrix B A ℂ) {z : ℂ} (hv : v * vᴴ = 1) (hR : Rᴴ * R = z • 1) :
    (vᴴ * R)ᴴ * ((vᴴ * R)ᴴ)ᴴ = z • (1 : Matrix A A ℂ) := by
  rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc v, hv, Matrix.one_mul, hR]

/-- The Gram of a multiple of an adjoint: `(c Mᴴ)ᴴ (c Mᴴ) = |c|² z` when `M Mᴴ = z`. -/
theorem smul_adj_gram {A K : Type} [Fintype A] [Fintype K] [DecidableEq A] (M : Matrix A K ℂ) {z : ℂ}
    (hM : M * Mᴴ = z • 1) (c : ℂ) : (c • Mᴴ)ᴴ * (c • Mᴴ) = (star c * c * z) • (1 : Matrix A A ℂ) := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, hM,
    smul_smul, smul_smul]

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

set_option quotPrecheck false
open scoped Notation.ExtCY_2 Notation.LObjY Notation.EActY Notation.EDagY Notation.CRLY Notation.AWY Notation.VacY
  Notation.UGY Notation.etaY Notation.CoY Notation.ReadsY Notation.TSY SymPlGH.Evaluation.Odd.Record.Notation.dBY

/-- **The squared modulus of the scale of the unit of the code of the centre**: `|b_Z|² = 1 / (d_B s_T s_F)`. -/
theorem zWordCode_b_normSq :
    star (zWordCode Y).b * (zWordCode Y).b =
      ((Y.hostDB : ℂ) * ((cellVacScale Y.M Y.d true : ℂ) * (cellVacScale Y.M Y.d false : ℂ)))⁻¹ := by
  have hb : (zWordCode Y).b = (((Real.sqrt (Y.hostDB : ℝ))⁻¹ *
      (Real.sqrt ((cellVacScale Y.M Y.d true : ℝ))⁻¹ *
        Real.sqrt ((cellVacScale Y.M Y.d false : ℝ))⁻¹) : ℝ) : ℂ) := by
    rw [zWordCode_b]
    push_cast
    kernel_refl
  have h1 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) Y.hostDB)
  have h2 := Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (cellVacScale Y.M Y.d true)))
  have h3 := Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (cellVacScale Y.M Y.d false)))
  have hr2 : ((Real.sqrt (Y.hostDB : ℝ))⁻¹ *
      (Real.sqrt ((cellVacScale Y.M Y.d true : ℝ))⁻¹ * Real.sqrt ((cellVacScale Y.M Y.d false : ℝ))⁻¹)) *
      ((Real.sqrt (Y.hostDB : ℝ))⁻¹ *
      (Real.sqrt ((cellVacScale Y.M Y.d true : ℝ))⁻¹ * Real.sqrt ((cellVacScale Y.M Y.d false : ℝ))⁻¹)) =
      ((Y.hostDB : ℝ) * ((cellVacScale Y.M Y.d true : ℝ) * (cellVacScale Y.M Y.d false : ℝ)))⁻¹ := by
    calc _ = (Real.sqrt (Y.hostDB : ℝ) * Real.sqrt (Y.hostDB : ℝ))⁻¹ *
          ((Real.sqrt ((cellVacScale Y.M Y.d true : ℝ))⁻¹ * Real.sqrt ((cellVacScale Y.M Y.d true : ℝ))⁻¹) *
            (Real.sqrt ((cellVacScale Y.M Y.d false : ℝ))⁻¹ *
              Real.sqrt ((cellVacScale Y.M Y.d false : ℝ))⁻¹)) := by
          ring
      _ = _ := by rw [h1, h2, h3]; ring
  rw [hb, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hr2]
  push_cast
  rfl

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
  (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)

/-- **The scale of the whole marginal against the end cut**: `|b_J / b_Z|² |S| |T| = n |Y| / (d_B s_T s_F)`. -/
theorem marginalScale_normSq :
    star ((Y.jCutWordCode Dm n h hs).b / (zWordCode Y).b) * ((Y.jCutWordCode Dm n h hs).b / (zWordCode Y).b) *
        (TSY) =
      (n : ℂ) * (Fintype.card Y.jFineCut.cHost.Y : ℂ) /
        ((Y.hostDB : ℂ) * ((cellVacScale Y.M Y.d true * cellVacScale Y.M Y.d false : ℕ) : ℂ)) := by
  have hbJ : (Y.jCutWordCode Dm n h hs).b = (Y.jScale n)⁻¹ := rfl
  have hJ : star (Y.jCutWordCode Dm n h hs).b * (Y.jCutWordCode Dm n h hs).b =
      (n : ℂ) / ((Y.hostDB : ℂ) ^ 2 * ((cellVacScale Y.M Y.d true : ℂ) * (cellVacScale Y.M Y.d false : ℂ)) ^ 2) := by
    rw [hbJ]
    exact Y.jScale_inv_normSq h.n_pos
  have hb : (Y.hostDB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hostDB_pos Y).ne'
  have hst : (cellVacScale Y.M Y.d true : ℂ) * (cellVacScale Y.M Y.d false : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (cellVacScale_pos Y.M Y.d true).ne')
      (Nat.cast_ne_zero.mpr (cellVacScale_pos Y.M Y.d false).ne')
  have hT : (Fintype.card Y.jFineCut.cHost.Y : ℂ) = (TSY) := by
    rw [Y.jFineCut_card_cHost, Nat.cast_mul]
  have hs' : ((cellVacScale Y.M Y.d true * cellVacScale Y.M Y.d false : ℕ) : ℂ) =
      (cellVacScale Y.M Y.d true : ℂ) * (cellVacScale Y.M Y.d false : ℂ) := Nat.cast_mul _ _
  exact marginalScale_identity _ _ _ _ _ _ _ _ hJ Y.zWordCode_b_normSq hT hs' hb hst

variable (hE : Y.JCutWireNat Dm) {k : ℕ}
  (Dd : CellDiagData Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) k)

/-- **The compressed reading of the position map on the cut range is a scaled isometry**: `Rᴴ R = |S| |T|`. -/
theorem jzCutPos_codeReadR_gram {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj}
    {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost} (hr : ReadsY Dm Dw Dc) (hm : Y.jFineCut.vacuum.EndCutMaps Dw) :
    HMul.hMul (α := Matrix (zWordCode Y).codeR.H (Y.jCutWordCode Dm n h hs).codeR.H ℂ)
        (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h))ᴴ
        (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h)) =
      (TSY) • (1 : Matrix (zWordCode Y).codeR.H (zWordCode Y).codeR.H ℂ) := by
  have hg := Y.jzCutPos_gram Dm n h hr hm
  kernel_exact codeReadR_gram_of_cell (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosHom_actual Dm n h)
    (Y.jzCutPos_proj Dm n h) hg

/-- **The push-forward on the sub-code of the whole range is a scaled coisometry**: `M Mᴴ = |S| |T|`. -/
theorem cellJZCutPushD_gram (hk : k = (Y.jCutWordCode Dm n h hs).code.P.rank)
    {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj}
    {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost} (hr : ReadsY Dm Dw Dc) (hm : Y.jFineCut.vacuum.EndCutMaps Dw) :
    HMul.hMul (α := Matrix (zWordCode Y).codeR.H (Fin k) ℂ) (Y.cellJZCutPushD Dm n h hs hE Dd)
        (Y.cellJZCutPushD Dm n h hs hE Dd)ᴴ = (TSY) • (1 : Matrix (zWordCode Y).codeR.H (zWordCode Y).codeR.H ℂ) := by
  have hR := Y.jzCutPos_codeReadR_gram Dm n h hs hr hm
  have hv := Y.jCutDiag_v_coiso Dm n h hs hE Dd hk
  kernel_exact push_gram Dd.v (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h)) hv hR

/-- **The whole marginal is a scaled isometry with the eigenvalue of the end cut**: for
`f = λ Mᴴ` with `λ = b_J / b_Z`, `fᴴ f = k` with `k = n |Y| / (d_B s_T s_F)`. -/
theorem marginal_gram_endScale (hk : k = (Y.jCutWordCode Dm n h hs).code.P.rank)
    {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj}
    {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost} (hr : ReadsY Dm Dw Dc) (hm : Y.jFineCut.vacuum.EndCutMaps Dw) :
    HMul.hMul (α := Matrix (zWordCode Y).codeR.H (Fin k) ℂ)
        (((Y.jCutWordCode Dm n h hs).b / (zWordCode Y).b) • (Y.cellJZCutPushD Dm n h hs hE Dd)ᴴ)ᴴ
        (((Y.jCutWordCode Dm n h hs).b / (zWordCode Y).b) • (Y.cellJZCutPushD Dm n h hs hE Dd)ᴴ) =
      ((n : ℂ) * (Fintype.card Y.jFineCut.cHost.Y : ℂ) /
        ((Y.hostDB : ℂ) * ((cellVacScale Y.M Y.d true * cellVacScale Y.M Y.d false : ℕ) : ℂ))) •
        (1 : Matrix (zWordCode Y).codeR.H (zWordCode Y).codeR.H ℂ) := by
  have hG := Y.cellJZCutPushD_gram Dm n h hs hE Dd hk hr hm
  have e := smul_adj_gram (Y.cellJZCutPushD Dm n h hs hE Dd) hG ((Y.jCutWordCode Dm n h hs).b / (zWordCode Y).b)
  kernel_exact e.trans (congrArg (· • (1 : Matrix (zWordCode Y).codeR.H (zWordCode Y).codeR.H ℂ))
    (Y.marginalScale_normSq Dm n h hs))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
