module

public import SymPlGH.Paper.Section15PiecesPassages1572
public import SymPlGH.Paper.Section15BundlesPairLegsSuccessive

/-!
# Passing a word after moving the numbering across the strand

Use the successive passage to put the numbering back before the word
and strand. In those coordinates the required equality is the passage
law of the lifted word.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {k : ℕ} {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

/-- Pass the word through the strand and then through the numbering in reverse. -/
def chartTurnPass (q : Matrix (W × Fin k) (Fin k × W) ℂ) (P : Matrix (Y × W) (W × Y) ℂ) :
    Matrix ((Y × Fin k) × W) ((W × Y) × Fin k) ℂ :=
  ((1 : Matrix Y Y ℂ) ⊗ₖ qᴴ).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
    (P ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))

private theorem chart_turn_reindex
    (c : Matrix (Y × Fin k) (Fin k × Y) ℂ) (q : Matrix (W × Fin k) (Fin k × W) ℂ) :
    (successiveCarrierPassage c q).submatrix id (Equiv.prodAssoc _ _ _) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ q).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (c ⊗ₖ (1 : Matrix W W ℂ)) := by
  rw [successiveCarrierPassage_eq_kron]
  exact (Matrix.submatrix_mul_equiv ((1 : Matrix Y Y ℂ) ⊗ₖ q)
    ((c ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc Y (Fin k) W).symm id)
    (Equiv.prodAssoc Y W (Fin k)) (Equiv.prodAssoc Y (Fin k) W) id).symm

/-- After the successive passage the turned passage is the lifted passage
followed by the passage of the numbering through the strand. -/
theorem chart_turn_pass_successive
    (c : Matrix (Y × Fin k) (Fin k × Y) ℂ) (q : Matrix (W × Fin k) (Fin k × W) ℂ)
    (P : Matrix (Y × W) (W × Y) ℂ) (hq : qᴴ * q = 1)
    (hhom : successiveCarrierPassage c q * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ P) =
      (P ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * successiveCarrierPassage q c) :
    chartTurnPass q P * (successiveCarrierPassage q c).submatrix id (Equiv.prodAssoc _ _ _) =
      (c ⊗ₖ (1 : Matrix W W ℂ)) * liftStrandPass P := by
  have h : (successiveCarrierPassage c q).submatrix id (Equiv.prodAssoc _ _ _) * liftStrandPass P =
      (P ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
        (successiveCarrierPassage q c).submatrix id (Equiv.prodAssoc _ _ _) := by
    rw [liftStrandPass, Matrix.submatrix_mul_equiv, hhom]
    rfl
  rw [chartTurnPass, Matrix.mul_assoc, ← h, chart_turn_reindex,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, hq, Matrix.one_mul, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv, Matrix.one_mul]

private theorem chart_turn_after
    (c : Matrix (Y × Fin k) (Fin k × Y) ℂ) (q : Matrix (W × Fin k) (Fin k × W) ℂ)
    (G : Matrix (Fin k × Y) (Fin k × Y) ℂ)
    (hc : cᴴ * c = 1) (hq : q * qᴴ = 1) :
    (successiveCarrierPassage q c).submatrix id (Equiv.prodAssoc _ _ _) * afterCarrier q G =
      ((1 : Matrix W W ℂ) ⊗ₖ (c * G * cᴴ)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (successiveCarrierPassage q c).submatrix id (Equiv.prodAssoc _ _ _) := by
  have hq' : (q ⊗ₖ (1 : Matrix Y Y ℂ)) * afterCarrier q G =
      ((1 : Matrix W W ℂ) ⊗ₖ G).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (q ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [afterCarrier, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      hq, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]
  have hc' : ((1 : Matrix W W ℂ) ⊗ₖ c).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        ((1 : Matrix W W ℂ) ⊗ₖ G).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      ((1 : Matrix W W ℂ) ⊗ₖ (c * G * cᴴ)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        ((1 : Matrix W W ℂ) ⊗ₖ c).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_assoc (c * G), hc, Matrix.mul_one (c * G)]
  rw [chart_turn_reindex, Matrix.mul_assoc, hq', ← Matrix.mul_assoc, hc', Matrix.mul_assoc]

/-- The turned passage intertwines the piece conjugated by the numbering passage. -/
theorem chart_turn_pass
    (c : Matrix (Y × Fin k) (Fin k × Y) ℂ) (q : Matrix (W × Fin k) (Fin k × W) ℂ)
    (P : Matrix (Y × W) (W × Y) ℂ) (G : Matrix (Fin k × Y) (Fin k × Y) ℂ)
    (hc : cᴴ * c = 1 ∧ c * cᴴ = 1) (hq : qᴴ * q = 1 ∧ q * qᴴ = 1)
    (hhom : successiveCarrierPassage c q * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ P) =
      (P ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * successiveCarrierPassage q c)
    (hpass : liftStrandPass (k := k) P * afterCarrier q G =
      (G ⊗ₖ (1 : Matrix W W ℂ)) * liftStrandPass P) :
    ((c * G * cᴴ) ⊗ₖ (1 : Matrix W W ℂ)) * chartTurnPass q P =
      chartTurnPass q P *
        ((1 : Matrix W W ℂ) ⊗ₖ (c * G * cᴴ)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  let τ := (successiveCarrierPassage q c).submatrix id (Equiv.prodAssoc _ _ _)
  have hτ : τ * τᴴ = 1 := by
    unfold τ
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      (successiveCarrierPassage_unitary q c hq.1 hq.2 hc.1 hc.2).2]
    rfl
  have hleft : ((c * G * cᴴ) ⊗ₖ (1 : Matrix W W ℂ)) * (c ⊗ₖ (1 : Matrix W W ℂ)) =
      (c ⊗ₖ (1 : Matrix W W ℂ)) * (G ⊗ₖ (1 : Matrix W W ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc (c * G), hc.1, Matrix.mul_one]
  have ht := chart_turn_pass_successive c q P hq.1 hhom
  have ha := chart_turn_after c q G hc.1 hq.2
  have e : ((c * G * cᴴ) ⊗ₖ (1 : Matrix W W ℂ)) * chartTurnPass q P * τ =
      chartTurnPass q P *
        ((1 : Matrix W W ℂ) ⊗ₖ (c * G * cᴴ)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) * τ := by
    unfold τ
    rw [Matrix.mul_assoc, ht, ← Matrix.mul_assoc, hleft, Matrix.mul_assoc, ← hpass,
      ← Matrix.mul_assoc, ← ht, Matrix.mul_assoc, ha, ← Matrix.mul_assoc]
  have e' := congrArg (fun Z => Z * τᴴ) e
  simpa only [Matrix.mul_assoc, hτ, Matrix.mul_one] using e'

end SymPlGH.Paper.Section15Steps
