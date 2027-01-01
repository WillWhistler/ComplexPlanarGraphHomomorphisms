module

public import SymPlGH.Paper.Section15BundlesLabelsActPairMul

/-!
# Multiplication of pair actions on a chart

The coordinate computation for `pairHatAct_pairsMul₀` uses only the
restriction of the pair product and the factorization of the crossing through
the chosen coordinates. These two identities suffice for a general chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]

/-- Pair actions respect the restricted product whenever both the product
and the crossing factor through the given coordinates. -/
theorem chartHat_pairsMul (F : MaskedDoubleHadamardForm CR) (G : MaskedDoubleHadamardForm CL) (b : Bool)
    {ι : Matrix (stringWire d (pairWord b)) Xo ℂ}
    (hm : pairsMul d b * (ι ⊗ₖ ι) = ι * pairsMul₀ d b ι)
    (hx :
      ((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ (ι * ιᴴ)) *
          stringCross d (pairWord b) (loopWord b) *
          (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) =
        stringCross d (pairWord b) (loopWord b) *
          (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)))
    (k x' : Xo) :
    ∑ x, pairsMul₀ d b ι x (k, x') • pairHatAct d b ι x =
      ∑ x, ∑ z, ∑ w', (ι z x' * (((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ ιᴴ) *
          stringCross d (pairWord b) (loopWord b) *
          (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)))
          (w', x) (k, (pairSplit d b z).1)) •
        (pairHatAct d b ι x * ((loopHat d b w')ᵀ ⊗ₖ loopHat d b (pairSplit d b z).2)) := by
  set M := ((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ ιᴴ) *
    stringCross d (pairWord b) (loopWord b) *
    (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) with hM
  set N := stringCross d (pairWord b) (loopWord b) *
    (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) with hN
  set A : stringWire d (pairWord b) → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
    fun t => (loopHat d b (pairSplit d b t).1)ᵀ ⊗ₖ loopHat d b (pairSplit d b t).2 with hA
  have cross (w' : stringWire d (loopWord b)) (t : stringWire d (pairWord b))
      (c : Xo × stringWire d (loopWord b)) :
      ∑ x, ι t x * M (w', x) c = N (w', t) c := by
    have he : ((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ ι) * M = N := by
      rw [hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      exact hx
    rw [← he, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  symm
  calc ∑ x, ∑ z, ∑ w', (ι z x' * M (w', x) (k, (pairSplit d b z).1)) •
          (pairHatAct d b ι x * ((loopHat d b w')ᵀ ⊗ₖ loopHat d b (pairSplit d b z).2))
      = ∑ x, ∑ z, ∑ w', ∑ t, (ι z x' * M (w', x) (k, (pairSplit d b z).1) * ι t x) •
          (A t * ((loopHat d b w')ᵀ ⊗ₖ loopHat d b (pairSplit d b z).2)) := by
        simp only [pairHatAct_eq_coord_sum, Finset.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul, hA]
    _ = ∑ z, ∑ w', ∑ t, (ι z x' * N (w', t) (k, (pairSplit d b z).1)) •
          (A t * ((loopHat d b w')ᵀ ⊗ₖ loopHat d b (pairSplit d b z).2)) := by
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_smul, ← cross w' t, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ z, ∑ w', ∑ t, ∑ y, (ι z x' * N (w', t) (k, (pairSplit d b z).1) *
          (loopMul d b (pairSplit d b y).1 (w', (pairSplit d b t).1) *
            loopMul d b (pairSplit d b y).2 ((pairSplit d b t).2, (pairSplit d b z).2))) • A y := by
        simp only [hA, hat_kron_mul d F G, Finset.smul_sum, smul_smul]
    _ = ∑ y, (∑ z, ∑ w', ∑ t, ι z x' * N (w', t) (k, (pairSplit d b z).1) *
          (loopMul d b (pairSplit d b y).1 (w', (pairSplit d b t).1) *
            loopMul d b (pairSplit d b y).2 ((pairSplit d b t).2, (pairSplit d b z).2))) • A y := by
        simp only [Finset.sum_smul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ => ?_
        conv_rhs => rw [Finset.sum_comm]
    _ = ∑ y, (pairsMul d b * (ι ⊗ₖ ι)) y (k, x') • A y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp only [hN, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, pairsMul_apply,
          Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
    _ = ∑ x, pairsMul₀ d b ι x (k, x') • pairHatAct d b ι x := by
        simp only [pairHatAct_eq_coord_sum, Finset.smul_sum, smul_smul, hA]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_smul, hm, Matrix.mul_apply]
        congr 1
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _

end SymPlGH.Paper.Section15Steps
