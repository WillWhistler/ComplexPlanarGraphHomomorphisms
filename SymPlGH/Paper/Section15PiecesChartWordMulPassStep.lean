module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartWord
public import SymPlGH.Core.Matrix.MatrixCablePassage
public import SymPlGH.Core.ProbeHalfBraidRestriction

/-!
# Passage of the product of a letter and a word

The product is a crossing of the two middle factors followed by the
products on the first letters and on the two tails separately.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {H W Y : Type} [Fintype H] [Fintype W] [Fintype Y] [DecidableEq Y]

/-- The block form of naturality of the multiplication. -/
theorem chartWord_mul_natural_iff (P : Matrix (Y × H) (H × Y) ℂ) (μ : Matrix H (H × H) ℂ) :
    MatrixPassNatural (successiveCablePassage P P) P μ ↔
      ∀ t b u, (∑ w, ∑ v, μ t (w,v) • (passageBlock P w b * passageBlock P v u)) =
        ∑ s, μ s (b,u) • passageBlock P t s := by
  rw [matrixPassNatural_iff_block]
  constructor
  · intro h t b u
    simpa only [Fintype.sum_prod_type, passageBlock_successiveCablePassage] using (h t (b,u)).symm
  · rintro h t ⟨b,u⟩
    simpa only [Fintype.sum_prod_type, passageBlock_successiveCablePassage] using (h t b u).symm

variable [DecidableEq H] [DecidableEq W]

private def chartWord_middle (X : Matrix (H × W) (W × H) ℂ) :
    Matrix ((H × H) × (W × W)) ((H × W) × (H × W)) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1.1 then
    if p.2.2 = q.2.2 then X (p.1.2,p.2.1) (q.1.2,q.2.1) else 0
    else 0

private theorem chartWord_mul_factor (X : Matrix (H × W) (W × H) ℂ)
    (μ : Matrix H (H × H) ℂ) (ν : Matrix W (W × W) ℂ) :
    wordMul X μ ν = (μ ⊗ₖ ν) * chartWord_middle X := by
  ext ⟨j,t⟩ ⟨⟨a,b⟩,c,u⟩
  simp only [wordMul, chartWord_middle, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem chartWord_middle_natural (P : Matrix (Y × H) (H × Y) ℂ)
    (Q : Matrix (Y × W) (W × Y) ℂ) (X : Matrix (H × W) (W × H) ℂ)
    (hx : ProbeHalfBraid X Q P) :
    MatrixPassNatural
      (successiveCablePassage (successiveCablePassage P Q) (successiveCablePassage P Q))
      (successiveCablePassage (successiveCablePassage P P) (successiveCablePassage Q Q))
      (chartWord_middle X) := by
  rw [matrixPassNatural_iff_block]
  rintro ⟨⟨i,j⟩,t,r⟩ ⟨⟨h,b⟩,a,u⟩
  have hmid := congrArg (fun M => passageBlock P i h * M * passageBlock Q r u) (hx b t a j).symm
  simpa only [Fintype.sum_prod_type, chartWord_middle, Matrix.of_apply, ite_smul, zero_smul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, passageBlock_successiveCablePassage, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] using hmid

/-- Passing a product through the wire commutes with forming the product on the extended word. -/
theorem chartWord_mul_pass_step (P : Matrix (Y × H) (H × Y) ℂ)
    (Q : Matrix (Y × W) (W × Y) ℂ) (X : Matrix (H × W) (W × H) ℂ)
    (μ : Matrix H (H × H) ℂ) (ν : Matrix W (W × W) ℂ)
    (hx : ProbeHalfBraid X Q P)
    (hp : ∀ t b u, (∑ w, ∑ v, μ t (w,v) • (passageBlock P w b * passageBlock P v u)) =
        ∑ s, μ s (b,u) • passageBlock P t s)
    (hq : ∀ t b u, (∑ w, ∑ v, ν t (w,v) • (passageBlock Q w b * passageBlock Q v u)) =
        ∑ s, ν s (b,u) • passageBlock Q t s) :
    let R := successiveCablePassage P Q
    ∀ t b u, (∑ w, ∑ v, wordMul X μ ν t (w,v) • (passageBlock R w b * passageBlock R v u)) =
        ∑ s, wordMul X μ ν s (b,u) • passageBlock R t s := by
  apply (chartWord_mul_natural_iff _ _).mp
  rw [chartWord_mul_factor]
  exact (((chartWord_mul_natural_iff P μ).mpr hp).kronecker
    ((chartWord_mul_natural_iff Q ν).mpr hq)).mul (chartWord_middle_natural P Q X hx)

end SymPlGH.Paper.Section15Steps
