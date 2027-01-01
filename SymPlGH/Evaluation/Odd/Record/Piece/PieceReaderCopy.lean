module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyOps
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceSideAtom

@[expose] public section

attribute [local simp] Function.swap

/-!
# The turned block actions on a piece from their action on the range of its cut reader (Lemma 15.17)

Lemma 15.17 (the selected pieces carry their own readers, refined by the head cut and the
copy of the centre), Lemmas 15.16 and 15.17.

The chart of a piece cut by a central `z` is `(L_z ⊗ 1) V Θ Vᴴ`, with `V` the strand reading of the range `A ⊗ B` of
the piece and `Θ` the coordinates of its reader. A block action that acts by `s` on the **range of the cut reader**,
the copy `(L_z ⊗ (A ⊗ B)) Θ`, acts on the chart by `s` (`mul_strand_conj_of_copy`). Unlike the copy `L_z ⊗ (A ⊗ B)` of
the whole range, the range of the cut reader of a refined piece lies under one block. This gives the left and right
block actions on a piece at the operator level (`RecordDatum.RecordVacua.wordMatChart_piece_turnedTL_true_copy_op`,
`RecordDatum.RecordVacua.wordMatChart_piece_turnedTR_true_copy_op` and their forms on the side of the piece), with the
left value `T` extended by the identity of `dᵛ` (`leftExtOp`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section CopyRange

variable {r W W₁ W₂ Y₁ Y₂ : Type} [Fintype r] [DecidableEq r] [Fintype W] [DecidableEq W] [Fintype W₁]
  [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- **A block action on the range of the cut reader acts on the cut chart by the same scalar**: from
`(∑_t B_t ⊗ (C_t ⊗ D_t)) ((L_z ⊗ (A ⊗ B)) Θ) = s ((L_z ⊗ (A ⊗ B)) Θ)`, the action on the coordinates `W ≃ W₁ × W₂`
takes `(L_z ⊗ 1) (V Θ Vᴴ)` to `s` times itself, `V` the strand reading of `A ⊗ B`. -/
theorem mul_strand_conj_of_copy (e : W ≃ W₁ × W₂) {τ : Type} [Fintype τ] (Bt : τ → Matrix r r ℂ)
    (C : τ → Matrix W₁ W₁ ℂ) (D : τ → Matrix W₂ W₂ ℂ) (Lz : Matrix r r ℂ) (A : Matrix W₁ Y₁ ℂ)
    (B : Matrix W₂ Y₂ ℂ) (Θ : Matrix (r × (Y₁ × Y₂)) (r × (Y₁ × Y₂)) ℂ) (s : ℂ)
    (hT : (∑ t, Bt t ⊗ₖ (C t ⊗ₖ D t)) * ((Lz ⊗ₖ (A ⊗ₖ B)) * Θ) = s • ((Lz ⊗ₖ (A ⊗ₖ B)) * Θ)) :
    (∑ t, Bt t ⊗ₖ ((C t ⊗ₖ D t).submatrix e e)) *
        ((Lz ⊗ₖ (1 : Matrix W W ℂ)) * (strandReading e (1 : Matrix r r ℂ) A B * Θ *
          (strandReading e (1 : Matrix r r ℂ) A B)ᴴ)) =
      s • ((Lz ⊗ₖ (1 : Matrix W W ℂ)) * (strandReading e (1 : Matrix r r ℂ) A B * Θ *
          (strandReading e (1 : Matrix r r ℂ) A B)ᴴ)) := by
  set σ : r × W ≃ r × (W₁ × W₂) := Equiv.prodCongr (Equiv.refl r) e with hσ
  have hTs : (∑ t, Bt t ⊗ₖ ((C t ⊗ₖ D t).submatrix e e)) =
      (∑ t, Bt t ⊗ₖ (C t ⊗ₖ D t)).submatrix σ σ := by
    ext p q
    simp only [hσ, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodCongr_apply,
      Equiv.coe_refl, Prod.map, id]
  have hL := kron_one_mul_strandReading_left e Lz (1 : Matrix r r ℂ) A B
  rw [Matrix.mul_one] at hL
  have hX : (Lz ⊗ₖ (1 : Matrix W W ℂ)) * (strandReading e (1 : Matrix r r ℂ) A B * Θ *
      (strandReading e (1 : Matrix r r ℂ) A B)ᴴ) =
      ((Lz ⊗ₖ (A ⊗ₖ B)) * Θ).submatrix σ id * (strandReading e (1 : Matrix r r ℂ) A B)ᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hL]
    first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | (refine congrArg (fun t => t * _) ?_; rfl) | congr 1
  rw [hX, hTs, ← Matrix.mul_assoc, show ((Lz ⊗ₖ (A ⊗ₖ B)) * Θ).submatrix σ id =
      ((Lz ⊗ₖ (A ⊗ₖ B)) * Θ).submatrix σ (Equiv.refl _) from rfl, Matrix.submatrix_mul_equiv, hT]
  have hsm : ∀ (M : Matrix (r × (W₁ × W₂)) (r × (Y₁ × Y₂)) ℂ),
      (s • M).submatrix σ (Equiv.refl (r × (Y₁ × Y₂))) = s • M.submatrix σ (Equiv.refl (r × (Y₁ × Y₂))) :=
    fun M => by ext p q; simp
  rw [hsm, Matrix.smul_mul]

end CopyRange

/-- **A value on `Λ × Y` extended by the identity of a second letter**: `T ⊗ 1` on `Λ × (Y × Z)`. -/
def leftExtOp {Λ Y : Type} (Z : Type) [DecidableEq Z] (T : Matrix (Λ × Y) (Λ × Y) ℂ) :
    Matrix (Λ × (Y × Z)) (Λ × (Y × Z)) ℂ :=
  Matrix.of fun p q => T (p.1, p.2.1) (q.1, q.2.1) * (if p.2.2 = q.2.2 then 1 else 0)

/-- The extension of a sum of Kronecker products is the sum of the extended products. -/
theorem leftExtOp_sum_kron {Λ Y Z ι : Type} [DecidableEq Z] [Fintype ι] (Bw : ι → Matrix Λ Λ ℂ)
    (Pw : ι → Matrix Y Y ℂ) :
    leftExtOp Z (∑ w, Bw w ⊗ₖ Pw w) = ∑ w, Bw w ⊗ₖ (Pw w ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  ext p q
  simp only [leftExtOp, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Finset.sum_mul, mul_assoc]

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

/-- **The left block action on a selected piece of side `true` from its action on the range of the cut reader**
(Lemma 15.17): if the value `∑_w B_w ⊗ P_w` of the left turned action of the cut unit, extended by the identity
of `dᵛ`, acts on the copy `(L_z ⊗ (A ⊗ B)) Θ` by `s`, the block action on the piece is `s` times its chart. -/
theorem wordMatChart_piece_turnedTL_true_copy_op (hB : B.Obimod) (ξ : L.K) (v : X.V) (k : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (hu : R.OBimod laws (X.unit v)) (hq : R.OBimod laws (X.Q v k)) {u : List (Fin R.letters)}
    {φ : R.OMap u ([d] ++ [R.dual d])} (hφ : R.OBimod laws φ) {z : R.Reg → L.K} (hz : R.IsCentral z)
    {Θ : R.OMap u u} (hΘ : R.OBimod laws Θ)
    {U : Matrix (WordIdx R.letterDim ([d] ++ [R.dual d])) (WordIdx R.letterDim u) ℂ}
    (hφU : R.unitValC laws φ = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U)
    {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (g : WordIdx R.letterDim u ≃ Y₁ × Y₂) (Θo : Matrix (R.Reg × (Y₁ × Y₂)) (R.Reg × (Y₁ × Y₂)) ℂ)
    (hΘv : R.unitValC laws Θ = Θo.submatrix (Equiv.prodCongr (Equiv.refl R.Reg) g)
      (Equiv.prodCongr (Equiv.refl R.Reg) g))
    (A : Matrix (WordIdx R.letterDim [d]) Y₁ ℂ) (Bm : Matrix (WordIdx R.letterDim [R.dual d]) Y₂ ℂ)
    (hV : U * coordMatchMat g = (A ⊗ₖ Bm).submatrix (appendEquiv R.letterDim [d] [R.dual d]) id)
    {ι : Type} [Fintype ι] (Bw : ι → Matrix R.Reg R.Reg ℂ)
    (Pw : ι → Matrix (WordIdx R.letterDim [d]) (WordIdx R.letterDim [d]) ℂ)
    (hU : R.unitValC laws (stateActO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideR B ξ v k hH)) =
      ∑ w, Bw w ⊗ₖ Pw w)
    (s : ℂ) (hcopy : leftExtOp (WordIdx R.letterDim [R.dual d]) (∑ w, Bw w ⊗ₖ Pw w) *
        ((R.leftMulC z ⊗ₖ (A ⊗ₖ Bm)) * Θo) = s • ((R.leftMulC z ⊗ₖ (A ⊗ₖ Bm)) * Θo)) :
    wordMatChart laws ((wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ) ≫
        (λ_ (⟨[d]⟩ ⊗ ⟨[R.dual d]⟩ : WordCat laws)).inv ≫
        ((X.rU v ≫ X.rQ v k) ▷ (⟨[d]⟩ ⊗ ⟨[R.dual d]⟩ : WordCat laws)) ≫
        wordRd laws (X.turnedFusedLact B ξ v k hH true)) =
      s • wordMatChart laws (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ) := by
  have h1 := wordMatChart_turnedTL_true hB v k hH hu hq Bw Pw hU
  have hs := wordMatChart_piece_strand laws hφ hz hΘ hφU (Equiv.prodCongr (Equiv.refl R.Reg) g) Θo hΘv
  have hVs := one_kron_coordMatch_eq_strandReading (R := R) U g (appendEquiv R.letterDim [d] [R.dual d]) A Bm hV
  rw [leftExtOp_sum_kron] at hcopy
  rw [wordMatChart_comp, h1, hs, hVs]
  exact mul_strand_conj_of_copy (appendEquiv R.letterDim [d] [R.dual d]) Bw Pw
    (fun _ => (1 : Matrix (WordIdx R.letterDim [R.dual d]) (WordIdx R.letterDim [R.dual d]) ℂ)) (R.leftMulC z) A Bm
    Θo s hcopy

/-- **The right block action on a selected piece of side `true` from its action on the range of the cut reader, at
the operator level** (Lemma 15.17, the checking rule): if the value `D` of the right turned action of the cut unit on
`dᵛ`, carried through `d`, acts on the copy `(L_z ⊗ (A ⊗ B)) Θ` by `s`, the block action on the piece is `s` times
its chart. -/
theorem wordMatChart_piece_turnedTR_true_copy_op (hB : B.Obimod) (ξ : L.K) (v : X.V) (k : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (hu : R.OBimod laws (X.unit v)) (hq : R.OBimod laws (X.Q v k)) {u : List (Fin R.letters)}
    {φ : R.OMap u ([d] ++ [R.dual d])} (hφ : R.OBimod laws φ) {z : R.Reg → L.K} (hz : R.IsCentral z)
    {Θ : R.OMap u u} (hΘ : R.OBimod laws Θ)
    {U : Matrix (WordIdx R.letterDim ([d] ++ [R.dual d])) (WordIdx R.letterDim u) ℂ}
    (hφU : R.unitValC laws φ = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U)
    {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (g : WordIdx R.letterDim u ≃ Y₁ × Y₂) (Θo : Matrix (R.Reg × (Y₁ × Y₂)) (R.Reg × (Y₁ × Y₂)) ℂ)
    (hΘv : R.unitValC laws Θ = Θo.submatrix (Equiv.prodCongr (Equiv.refl R.Reg) g)
      (Equiv.prodCongr (Equiv.refl R.Reg) g))
    (A : Matrix (WordIdx R.letterDim [d]) Y₁ ℂ) (Bm : Matrix (WordIdx R.letterDim [R.dual d]) Y₂ ℂ)
    (hV : U * coordMatchMat g = (A ⊗ₖ Bm).submatrix (appendEquiv R.letterDim [d] [R.dual d]) id)
    (D : Matrix (R.Reg × WordIdx R.letterDim [R.dual d]) (R.Reg × WordIdx R.letterDim [R.dual d]) ℂ)
    (hUL : R.unitValC laws (stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH)) = D)
    (s : ℂ)
    (hcopy : rightCutOp (R.wordPassC laws [d]) D * ((R.leftMulC z ⊗ₖ (A ⊗ₖ Bm)) * Θo) =
      s • ((R.leftMulC z ⊗ₖ (A ⊗ₖ Bm)) * Θo)) :
    wordMatChart laws ((wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ) ≫
        (ρ_ (⟨[d]⟩ ⊗ ⟨[R.dual d]⟩ : WordCat laws)).inv ≫
        ((⟨[d]⟩ ⊗ ⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v k)) ≫
        wordRd laws (X.turnedFusedRact B ξ v k hH true)) =
      s • wordMatChart laws (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ) := by
  have hU := hUL.trans (sum_kron_matrixUnit D)
  have hBl : ∀ w : WordIdx R.letterDim [R.dual d] × WordIdx R.letterDim [R.dual d],
      rightCutMat (R.wordPassC laws [d]) ((fun p : WordIdx R.letterDim [R.dual d] × WordIdx R.letterDim [R.dual d] =>
        (Matrix.of fun l l' => D (l, p.1) (l', p.2) : Matrix R.Reg R.Reg ℂ)) w) =
      ∑ j : WordIdx R.letterDim [d] × WordIdx R.letterDim [d],
        (Matrix.of fun l l' => rightCutMat (R.wordPassC laws [d]) (Matrix.of fun l l' => D (l, w.1) (l', w.2))
          (l, j.1) (l', j.2)) ⊗ₖ (Matrix.of fun y y' => if y = j.1 ∧ y' = j.2 then (1 : ℂ) else 0) :=
    fun w => sum_kron_matrixUnit _
  have h1 := wordMatChart_turnedTR_true hB v k hH hu hq
    (fun (p : WordIdx R.letterDim [R.dual d] × WordIdx R.letterDim [R.dual d]) =>
      (Matrix.of fun l l' => D (l, p.1) (l', p.2) : Matrix R.Reg R.Reg ℂ))
    (fun (p : WordIdx R.letterDim [R.dual d] × WordIdx R.letterDim [R.dual d]) =>
      (Matrix.of fun y y' => if y = p.1 ∧ y' = p.2 then (1 : ℂ) else 0 :
        Matrix (WordIdx R.letterDim [R.dual d]) (WordIdx R.letterDim [R.dual d]) ℂ)) hU
    (κ := fun _ => WordIdx R.letterDim [d] × WordIdx R.letterDim [d]) _ _ hBl
  have hs := wordMatChart_piece_strand laws hφ hz hΘ hφU (Equiv.prodCongr (Equiv.refl R.Reg) g) Θo hΘv
  have hVs := one_kron_coordMatch_eq_strandReading (R := R) U g (appendEquiv R.letterDim [d] [R.dual d]) A Bm hV
  rw [rightCutOp_eq_sum] at hcopy
  rw [wordMatChart_comp, h1, hs, hVs]
  exact mul_strand_conj_of_copy (appendEquiv R.letterDim [d] [R.dual d]) _ _ _ (R.leftMulC z) A Bm Θo s hcopy

namespace FusedLetters

variable (F : X.FusedLetters) {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The left block action on a piece read on `[d, dᵛ]` from its action on the range of the cut reader.** -/
theorem wordMatChart_pieceφ_turnedL_copy
    (hfl : ∀ a, F.fl (base a) = [R.dual d, d] ∨ F.fl (base a) = [d, R.dual d]) (a : Fin p)
    (h : F.fl (base a) = [d, R.dual d]) (hB : B.Obimod) (ξ : L.K) (v : X.V) (k : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (hu : R.OBimod laws (X.unit v)) (hq : R.OBimod laws (X.Q v k)) {z : R.Reg → L.K} (hz : R.IsCentral z)
    {Θ : R.OMap [base a] [base a]} (hΘ : R.OBimod laws Θ)
    {U : Matrix (WordIdx R.letterDim ([d] ++ [R.dual d])) (WordIdx R.letterDim [base a]) ℂ}
    (hφU : R.unitValC laws (ocast R rfl h (F.φ (base a))) = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U)
    {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (g : WordIdx R.letterDim [base a] ≃ Y₁ × Y₂) (Θo : Matrix (R.Reg × (Y₁ × Y₂)) (R.Reg × (Y₁ × Y₂)) ℂ)
    (hΘv : R.unitValC laws Θ = Θo.submatrix (Equiv.prodCongr (Equiv.refl R.Reg) g)
      (Equiv.prodCongr (Equiv.refl R.Reg) g))
    (A : Matrix (WordIdx R.letterDim [d]) Y₁ ℂ) (Bm : Matrix (WordIdx R.letterDim [R.dual d]) Y₂ ℂ)
    (hV : U * coordMatchMat g = (A ⊗ₖ Bm).submatrix (appendEquiv R.letterDim [d] [R.dual d]) id)
    {ι : Type} [Fintype ι] (Bw : ι → Matrix R.Reg R.Reg ℂ)
    (Pw : ι → Matrix (WordIdx R.letterDim [d]) (WordIdx R.letterDim [d]) ℂ)
    (hU : R.unitValC laws (stateActO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideR B ξ v k hH)) =
      ∑ w, Bw w ⊗ₖ Pw w)
    (s : ℂ) (hcopy : leftExtOp (WordIdx R.letterDim [R.dual d]) (∑ w, Bw w ⊗ₖ Pw w) *
        ((R.leftMulC z ⊗ₖ (A ⊗ₖ Bm)) * Θo) = s • ((R.leftMulC z ⊗ₖ (A ⊗ₖ Bm)) * Θo)) :
    wordMatChart laws ((wordRd laws (oadj laws (F.pieceφ d hfl a)) ≫ wordRd laws (ocut R z Θ) ≫
        wordRd laws (F.pieceφ d hfl a)) ≫ ((λ_ _).inv ≫ ((X.rU v ≫ X.rQ v k) ▷ _) ≫
          wordRd laws (X.turnedFusedLact B ξ v k hH (F.side d (base := base) a)))) =
      s • wordMatChart laws (wordRd laws (oadj laws (F.pieceφ d hfl a)) ≫ wordRd laws (ocut R z Θ) ≫
        wordRd laws (F.pieceφ d hfl a)) := by
  have H := wordMatChart_piece_turnedTL_true_copy_op hB ξ v k hH hu hq (φ := ocast R rfl h (F.φ (base a)))
    (obimod_ocast _ _ (F.obimod_φ (base a))) hz hΘ hφU g Θo hΘv A Bm hV Bw Pw hU s hcopy
  exact F.wordMatChart_pieceφ_of_fl hfl a h Θ
    (fun b => (λ_ _).inv ≫ ((X.rU v ≫ X.rQ v k) ▷ _) ≫ wordRd laws (X.turnedFusedLact B ξ v k hH b)) s H

/-- **The right block action on a piece read on `[d, dᵛ]` from its action on the range of the cut reader, at the
operator level.** -/
theorem wordMatChart_pieceφ_turnedR_copy_op
    (hfl : ∀ a, F.fl (base a) = [R.dual d, d] ∨ F.fl (base a) = [d, R.dual d]) (a : Fin p)
    (h : F.fl (base a) = [d, R.dual d]) (hB : B.Obimod) (ξ : L.K) (v : X.V) (k : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (hu : R.OBimod laws (X.unit v)) (hq : R.OBimod laws (X.Q v k)) {z : R.Reg → L.K} (hz : R.IsCentral z)
    {Θ : R.OMap [base a] [base a]} (hΘ : R.OBimod laws Θ)
    {U : Matrix (WordIdx R.letterDim ([d] ++ [R.dual d])) (WordIdx R.letterDim [base a]) ℂ}
    (hφU : R.unitValC laws (ocast R rfl h (F.φ (base a))) = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U)
    {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (g : WordIdx R.letterDim [base a] ≃ Y₁ × Y₂) (Θo : Matrix (R.Reg × (Y₁ × Y₂)) (R.Reg × (Y₁ × Y₂)) ℂ)
    (hΘv : R.unitValC laws Θ = Θo.submatrix (Equiv.prodCongr (Equiv.refl R.Reg) g)
      (Equiv.prodCongr (Equiv.refl R.Reg) g))
    (A : Matrix (WordIdx R.letterDim [d]) Y₁ ℂ) (Bm : Matrix (WordIdx R.letterDim [R.dual d]) Y₂ ℂ)
    (hV : U * coordMatchMat g = (A ⊗ₖ Bm).submatrix (appendEquiv R.letterDim [d] [R.dual d]) id)
    (D : Matrix (R.Reg × WordIdx R.letterDim [R.dual d]) (R.Reg × WordIdx R.letterDim [R.dual d]) ℂ)
    (hUL : R.unitValC laws (stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH)) = D)
    (s : ℂ)
    (hcopy : rightCutOp (R.wordPassC laws [d]) D * ((R.leftMulC z ⊗ₖ (A ⊗ₖ Bm)) * Θo) =
      s • ((R.leftMulC z ⊗ₖ (A ⊗ₖ Bm)) * Θo)) :
    wordMatChart laws ((wordRd laws (oadj laws (F.pieceφ d hfl a)) ≫ wordRd laws (ocut R z Θ) ≫
        wordRd laws (F.pieceφ d hfl a)) ≫ ((ρ_ _).inv ≫ (_ ◁ (X.rU v ≫ X.rQ v k)) ≫
          wordRd laws (X.turnedFusedRact B ξ v k hH (F.side d (base := base) a)))) =
      s • wordMatChart laws (wordRd laws (oadj laws (F.pieceφ d hfl a)) ≫ wordRd laws (ocut R z Θ) ≫
          wordRd laws (F.pieceφ d hfl a)) := by
  have H := wordMatChart_piece_turnedTR_true_copy_op hB ξ v k hH hu hq
    (φ := ocast R rfl h (F.φ (base a))) (obimod_ocast _ _ (F.obimod_φ (base a))) hz hΘ hφU g Θo hΘv A Bm hV D hUL
    s hcopy
  exact F.wordMatChart_pieceφ_of_fl hfl a h Θ
    (fun b => (ρ_ _).inv ≫ (_ ◁ (X.rU v ≫ X.rQ v k)) ≫ wordRd laws (X.turnedFusedRact B ξ v k hH b)) _ H

end FusedLetters

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
