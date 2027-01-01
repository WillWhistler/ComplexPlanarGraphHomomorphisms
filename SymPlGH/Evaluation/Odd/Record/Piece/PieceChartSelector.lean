module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartTwo
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceRangeReading

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reader laws of a cut reader from a selector on the left of its first factor (Lemma 15.17)

Lemma 15.17.

When the reading of a cut reader is a product `X₁ X₂` whose second factor acts on the first as a left multiplier,
`X₁ X₂ = (A ⊗ 1) X₁`, the conjugate by the piece is `(A ⊗ 1)` times the conjugate of `X₁` on the ambient word
(`pieceConj_leftMul_kron`): the multiplier slides past `1 ⊗ U`, so no projection `U U†` appears. A left multiplier
commutes with the chart of a whole action when the action is left linear for it and the passage of the host carries it
through unchanged (`chartCommL_of_pass`); on the right the chart only inserts an identity (`chartCommR_of_kronComm`).
Left linearity holds for the complex span of the left multiplications of the reference (`wordMatChart_comm_leftSpan`).
With the commutation of the chart of `X₁`, the cut reader satisfies its reader law (`pieceLeft_comm_of_selector`,
`pieceRight_comm_of_selector`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A left multiplier slides past the conjugation by a piece**: `(1 ⊗ U) ((A ⊗ 1) X) (1 ⊗ U)† = (A ⊗ 1) (1 ⊗ U) X
(1 ⊗ U)†`, with the identity on the ambient word on the right. -/
theorem pieceConj_leftMul_kron {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (U : Matrix V W ℂ) (A : Matrix R.Reg R.Reg ℂ) (X : Matrix (R.Reg × W) (R.Reg × W) ℂ) :
    pieceConj (R := R) U ((A ⊗ₖ (1 : Matrix W W ℂ)) * X) = (A ⊗ₖ (1 : Matrix V V ℂ)) * pieceConj U X := by
  unfold pieceConj
  have h : ((1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) * (A ⊗ₖ (1 : Matrix W W ℂ)) =
      (A ⊗ₖ (1 : Matrix V V ℂ)) * ((1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul]
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

variable {Y V HV : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype HV] [DecidableEq HV]

/-- **The loop of a left multiplier carried through the passage unchanged**: if `c (A) = A ⊗ 1`, then the chart of
`1_h ⊗ (A ⊗ 1)` is `A ⊗ 1`. -/
theorem chartLoopW_leftMul_of_pass (P : RefPassage R.Reg Y ℂ) (e : HV ≃ Y × V) (A : Matrix R.Reg R.Reg ℂ)
    (hpass : rightCutMat P A = A ⊗ₖ (1 : Matrix Y Y ℂ)) :
    chartLoopW P e (A ⊗ₖ (1 : Matrix V V ℂ)) = A ⊗ₖ (1 : Matrix HV HV ℂ) := by
  have hs : A ⊗ₖ (1 : Matrix V V ℂ) = ∑ _x : Unit, A ⊗ₖ (1 : Matrix V V ℂ) := by
    rw [Fintype.sum_unique]
  rw [hs, chartLoopW_sum_kron P e (fun _ => A) (fun _ _ => (1 : Matrix Y Y ℂ)) (fun _ => (1 : Matrix V V ℂ))
    (fun _ => by rw [hpass, Fintype.sum_unique])]
  rw [Fintype.sum_unique, Fintype.sum_unique, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- **A left multiplier commutes with the chart of a whole action** when the action is left linear for it and the
passage of the host carries it through unchanged. -/
theorem chartCommL_of_pass (Wc : Matrix (R.Reg × V) (R.Reg × HV) ℂ) (P : RefPassage R.Reg Y ℂ) (e : HV ≃ Y × V)
    (A : Matrix R.Reg R.Reg ℂ) (hpass : rightCutMat P A = A ⊗ₖ (1 : Matrix Y Y ℂ))
    (hW : Wc * (A ⊗ₖ (1 : Matrix HV HV ℂ)) = (A ⊗ₖ (1 : Matrix V V ℂ)) * Wc) :
    ChartCommL Wc P e (A ⊗ₖ (1 : Matrix V V ℂ)) := by
  unfold ChartCommL
  rw [chartLoopW_leftMul_of_pass P e A hpass, hW]

/-- **A left multiplier commutes with the chart of a whole right action** when the action is left linear for it: the
chart of `(A ⊗ 1) ⊗ 1_h` is `A ⊗ 1`. -/
theorem chartCommR_of_kronComm (Wc : Matrix (R.Reg × V) (R.Reg × HV) ℂ) (e : HV ≃ V × Y) (A : Matrix R.Reg R.Reg ℂ)
    (hW : Wc * (A ⊗ₖ (1 : Matrix HV HV ℂ)) = (A ⊗ₖ (1 : Matrix V V ℂ)) * Wc) :
    ChartCommR Wc e (A ⊗ₖ (1 : Matrix V V ℂ)) := by
  unfold ChartCommR chartRightW
  have h : ((A ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix
      ((Equiv.prodCongr (Equiv.refl R.Reg) e).trans (Equiv.prodAssoc _ _ _).symm)
      ((Equiv.prodCongr (Equiv.refl R.Reg) e).trans (Equiv.prodAssoc _ _ _).symm) = A ⊗ₖ (1 : Matrix HV HV ℂ) := by
    ext ⟨r, a⟩ ⟨r', b⟩
    simp only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply,
      id_eq, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rcases ha : e a with ⟨v, y⟩
    rcases hb : e b with ⟨v', y'⟩
    by_cases hab : a = b
    · subst hab
      rw [ha] at hb
      cases hb
      simp
    · have hne : (v, y) ≠ (v', y') := fun hvy => hab (e.injective (by rw [ha, hb, hvy]))
      by_cases hv : v = v'
      · subst hv
        have hy : y ≠ y' := fun hy => hne (by rw [hy])
        simp [hab, hy]
      · simp [hab, hv]
  rw [h, hW]

variable (laws : R.Laws)

/-- **The chart of a map of opened words commutes with the complex span of the left multiplications of the
reference.** -/
theorem wordMatChart_comm_leftSpan {u v : WordCat laws} (f : u ⟶ v) (A : Matrix R.Reg R.Reg ℂ)
    (hA : A ∈ Submodule.span ℂ (Set.range R.leftMulC)) :
    wordMatChart laws f * (A ⊗ₖ (1 : Matrix (WordIdx R.letterDim u.word) (WordIdx R.letterDim u.word) ℂ)) =
      (A ⊗ₖ (1 : Matrix (WordIdx R.letterDim v.word) (WordIdx R.letterDim v.word) ℂ)) * wordMatChart laws f := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    exact wordMatChart_comm_leftMulC laws f z
  | zero => simp only [Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
  | add x y _ _ hx hy =>
    rw [Matrix.add_kronecker, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, hx, hy]
  | smul c x _ hx =>
    rw [Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, hx]

/-- **The left reader law of a cut reader from a selector on the left of its first factor** (Lemma 15.17): if
`(L_z ⊗ 1) U(Θ) = X₁ X₂ = (A ⊗ 1) X₁`, the conjugate of `X₁` by `1 ⊗ U` commutes with the chart of `W`, and so does
`A ⊗ 1` on the ambient word, then `(1_h ⊗ φ† (z Θ) φ) W = W φ† (z Θ) φ`. -/
theorem pieceLeft_comm_of_selector {h u v : List (Fin R.letters)} {φ : R.OMap u v} (hφ : R.OBimod laws φ)
    {z : R.Reg → L.K} (hz : R.IsCentral z) {Θ : R.OMap u u} (hΘ : R.OBimod laws Θ)
    {U : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) ℂ}
    (hU : R.unitValC laws φ = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U)
    (W : (⟨h⟩ : WordCat laws) ⊗ (⟨v⟩ : WordCat laws) ⟶ ⟨v⟩)
    (X₁ X₂ : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) ℂ) (A : Matrix R.Reg R.Reg ℂ)
    (hfac : (R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) * R.unitValC laws Θ =
      X₁ * X₂)
    (hsel : X₁ * X₂ = (A ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) * X₁)
    (h₁ : ChartCommL (wordMatChart laws W) (R.wordPassC laws h) (appendEquiv R.letterDim h v) (pieceConj U X₁))
    (hA : ChartCommL (wordMatChart laws W) (R.wordPassC laws h) (appendEquiv R.letterDim h v)
      (A ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) ℂ))) :
    ((⟨h⟩ : WordCat laws) ◁ (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ)) ≫ W =
      W ≫ (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ) := by
  refine pieceLeft_comm_of_chartComm laws hφ hz hΘ W _ (wordMatChart_piece_conj laws hφ hz hΘ hU) ?_
  rw [hfac, hsel, pieceConj_leftMul_kron]
  exact chartCommL_mul hA h₁

/-- **The right reader law of a cut reader from a selector on the left of its first factor** (Lemma 15.17). -/
theorem pieceRight_comm_of_selector {h u v : List (Fin R.letters)} {φ : R.OMap u v} (hφ : R.OBimod laws φ)
    {z : R.Reg → L.K} (hz : R.IsCentral z) {Θ : R.OMap u u} (hΘ : R.OBimod laws Θ)
    {U : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) ℂ}
    (hU : R.unitValC laws φ = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U)
    (W : (⟨v⟩ : WordCat laws) ⊗ (⟨h⟩ : WordCat laws) ⟶ ⟨v⟩)
    (X₁ X₂ : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) ℂ) (A : Matrix R.Reg R.Reg ℂ)
    (hfac : (R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) * R.unitValC laws Θ =
      X₁ * X₂)
    (hsel : X₁ * X₂ = (A ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) * X₁)
    (h₁ : ChartCommR (wordMatChart laws W) (appendEquiv R.letterDim v h) (pieceConj U X₁))
    (hA : ChartCommR (wordMatChart laws W) (appendEquiv R.letterDim v h)
      (A ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) ℂ))) :
    ((wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ) ▷ (⟨h⟩ : WordCat laws)) ≫ W =
      W ≫ (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ) := by
  refine pieceRight_comm_of_chartComm laws hφ hz hΘ W _ (wordMatChart_piece_conj laws hφ hz hΘ hU) ?_
  rw [hfac, hsel, pieceConj_leftMul_kron]
  exact chartCommR_mul hA h₁

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
