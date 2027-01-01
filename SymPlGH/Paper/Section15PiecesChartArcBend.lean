module

public import SymPlGH.Paper.Section15PiecesT3_1572ProjVector

/-!
# Lemma 15.76. Closing the action with a cup and its adjoint
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

open SymPlGH.Even.Record (PassReaderNatural)

set_option linter.unusedSectionVars false

section Bend

variable {Y T W N : Type} [Fintype Y] [Fintype T] [Fintype W] [Fintype N]
  [DecidableEq Y] [DecidableEq T] [DecidableEq W] [DecidableEq N]

/-- Bend the input of the action around a cup, leaving the word as input. -/
def chartArcBend (B : Matrix Y (W × Y) ℂ) (C : Matrix (Y × T) Unit ℂ) :
    Matrix (Y × T) W ℂ :=
  (B ⊗ₖ (1 : Matrix T T ℂ)) * (((1 : Matrix W W ℂ) ⊗ₖ C).submatrix
    (Equiv.prodAssoc W Y T) (Equiv.prodPUnit W).symm)

/-- The entry of the bent action is one slice of the original action. -/
theorem chart_arc_bend_apply (B : Matrix Y (W × Y) ℂ) (C : Matrix (Y × T) Unit ℂ)
    (e : T ≃ Y) (hC : ∀ y t, C (y, t) () = if y = e t then 1 else 0)
    (y : Y) (t : T) (w : W) :
    chartArcBend B C (y,t) w = B y (w, e t) := by
  simp only [chartArcBend, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, Equiv.prodPUnit_symm_apply, Matrix.one_apply,
    mul_ite, ite_mul, mul_one, one_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp [hC]

theorem chart_arc_thread_apply (F : Matrix (N × Y) (N × Y) ℂ) (C : Matrix (Y × T) Unit ℂ)
    (e : T ≃ Y) (hC : ∀ y t, C (y, t) () = if y = e t then 1 else 0)
    (i j : N) (y : Y) (t : T) :
    (((F ⊗ₖ (1 : Matrix T T ℂ)).submatrix (Equiv.prodAssoc N Y T).symm
      (Equiv.prodAssoc N Y T).symm) * ((1 : Matrix N N ℂ) ⊗ₖ C))
        (i, (y, t)) (j, ()) = F (i, y) (j, e t) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply,
    mul_ite, ite_mul, mul_one, one_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp [hC]

/-- Contracting the two cups closes the right-hand wire without an extra
dimension factor. The two labels are related by any fixed duality bijection. -/
theorem chart_arc_bend_contract (F : Matrix (N × Y) (N × Y) ℂ) (B : Matrix Y (W × Y) ℂ)
    (C : Matrix (Y × T) Unit ℂ)
    (e : T ≃ Y) (hC : ∀ y t, C (y, t) () = if y = e t then 1 else 0)
    (i j : N) (w : W) :
    (((1 : Matrix N N ℂ) ⊗ₖ chartArcBend B C)ᴴ *
      (((F ⊗ₖ (1 : Matrix T T ℂ)).submatrix (Equiv.prodAssoc N Y T).symm
        (Equiv.prodAssoc N Y T).symm) * ((1 : Matrix N N ℂ) ⊗ₖ C))) (i, w) (j, ()) =
      ∑ b, ∑ a, star (B a (w, b)) * F (i,a) (j,b) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, chart_arc_bend_apply B C e hC, chart_arc_thread_apply F C e hC,
    ite_mul, one_mul, zero_mul, apply_ite star, star_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end Bend

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
 
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun n => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Act" => stringActArray M xfer roots conj keep positive d hpc

/-- The A2 half-Gram in the coordinates of the lifted cup. -/
theorem chart_arc_half_gram {k n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (F : Matrix (Fin k × (Tn) n) (Fin k × (Tn) n) ℂ)
    (c : Matrix ((Tn) n × T) Unit ℂ)
    (e : T ≃ (Tn) n) (hc : ∀ y t, c (y,t) () = if y = e t then 1 else 0) :
    stringHalfGram M xfer roots conj keep positive d hpc n F =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ chartArcBend (Act n) c)ᴴ *
      (((F ⊗ₖ (1 : Matrix T T ℂ)).submatrix (Equiv.prodAssoc (Fin k) ((Tn) n) T).symm
        (Equiv.prodAssoc (Fin k) ((Tn) n) T).symm) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ c)) := by
  ext ⟨i, w⟩ ⟨j, u⟩
  rw [stringHalfGram_apply]
  exact (chart_arc_bend_contract F (Act n) c e hc i j w).symm

end SymPlGH.Paper.Section15Steps

