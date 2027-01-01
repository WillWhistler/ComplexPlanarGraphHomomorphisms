module

public import SymPlGH.Paper.Section15BundlesLabelsActHatMul
public import SymPlGH.Paper.Section15PairsOfLoopsProductRange

/-!
# Lemma 15.68: the action of the pairs on the doubled wire is multiplicative

The action `x ↦ â(x)` of a vector of `J` (`b = true`) or `J′` (`b = false`) on the doubled wire `Vᵛ V`
(`pairHatAct`) is the sum of the actions `ŵ₁ᵀ ⊗ ŵ₂` of its coordinates `w₁ ⊗ w₂`
(`pairHatAct_eq_coord_sum`). The product
`m₀` of `J`, read through an isometry `ι` onto `J`, is carried to the product of the actions, the second factor
passing the letter `𝖢` of the first (`pairHatAct_pairsMul₀`): both sides are `Σ_t (v (ι ⊗ ι))(t; k, x') â(t)`, by
Lemma 15.65 (the product of pairs maps `J ⊗ J` into `J`, and the passage of `𝖢 𝖢` through `𝖢` keeps `J`) and the
multiplicativity of the matrices of the coordinates of the doubled wire (Lemma 15.61).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Hat

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]

/-- **The action of a pair is the sum of the actions of its coordinates**: `â(x) = Σ_t ι(t, x) ŵ₁(t)ᵀ ⊗ ŵ₂(t)`. -/
theorem pairHatAct_eq_coord_sum (b : Bool) (ι : Matrix (stringWire d (pairWord b)) Xo ℂ) (x : Xo) :
    pairHatAct d b ι x =
      ∑ t, ι t x • ((loopHat d b (pairSplit d b t).1)ᵀ ⊗ₖ loopHat d b (pairSplit d b t).2) := by
  unfold pairHatAct
  ext o i
  rw [Matrix.of_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply, smul_eq_mul, mul_assoc]

theorem pairHatAct_pairsMul₀_left (b : Bool) {ι : Matrix (stringWire d (pairWord b)) Xo ℂ} (hι : ιᴴ * ι = 1)
    (hp : ι * ιᴴ = pairLoopsProj d b) (k x' : Xo) :
    ∑ x, pairsMul₀ d b ι x (k, x') • pairHatAct d b ι x =
      ∑ t, (pairsMul d b * (ι ⊗ₖ ι)) t (k, x') •
        ((loopHat d b (pairSplit d b t).1)ᵀ ⊗ₖ loopHat d b (pairSplit d b t).2) := by
  simp only [pairHatAct_eq_coord_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_smul, pairsMul_iota b hι hp, Matrix.mul_apply]
  congr 1
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem iota_stringCross_sum (b : Bool) {ι : Matrix (stringWire d (pairWord b)) Xo ℂ} (hι : ιᴴ * ι = 1)
    (hp : ι * ιᴴ = pairLoopsProj d b) (w' : stringWire d (loopWord b)) (t : stringWire d (pairWord b))
    (c : Xo × stringWire d (loopWord b)) :
    ∑ x, ι t x * (((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ ιᴴ) *
        stringCross d (pairWord b) (loopWord b) *
        (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ))) (w', x) c =
      (stringCross d (pairWord b) (loopWord b) *
        (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ))) (w', t) c := by
  have e : ((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ (ι * ιᴴ)) =
      ((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ ι) *
        ((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ ιᴴ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have h := stringCross_loop_iota b hι hp
  rw [e, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (stringCross d (pairWord b) (loopWord b))] at h
  rw [← h, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem sum_kronecker_hat {κ m n p r : Type} [Fintype κ] (A : κ → Matrix m n ℂ) (B : Matrix p r ℂ) :
    (∑ i, A i) ⊗ₖ B = ∑ i, A i ⊗ₖ B := by
  ext a c
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem kronecker_sum_hat {κ m n p r : Type} [Fintype κ] (A : Matrix m n ℂ) (B : κ → Matrix p r ℂ) :
    A ⊗ₖ (∑ i, B i) = ∑ i, A ⊗ₖ B i := by
  ext a c
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

theorem hat_kron_mul (F : MaskedDoubleHadamardForm CR) (G : MaskedDoubleHadamardForm CL) (b : Bool)
    (t : stringWire d (pairWord b)) (w' e : stringWire d (loopWord b)) :
    ((loopHat d b (pairSplit d b t).1)ᵀ ⊗ₖ loopHat d b (pairSplit d b t).2) * ((loopHat d b w')ᵀ ⊗ₖ loopHat d b e) =
      ∑ y, (loopMul d b (pairSplit d b y).1 (w', (pairSplit d b t).1) *
          loopMul d b (pairSplit d b y).2 ((pairSplit d b t).2, e)) •
        ((loopHat d b (pairSplit d b y).1)ᵀ ⊗ₖ loopHat d b (pairSplit d b y).2) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, loopHat_mul d F G, loopHat_mul d F G,
    Matrix.transpose_sum, sum_kronecker_hat]
  conv_rhs => rw [← (pairSplit d b).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [kronecker_sum_hat]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Equiv.apply_symm_apply, Matrix.transpose_smul, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_smul]
  congr 1
  exact mul_comm _ _

/-- **The action of the pairs carries the product of `J` to the product of the actions** (Lemma 15.68): for the
product `m₀ = ι^* v (ι ⊗ ι)` of `J` (`b = true`) or `J′` (`b = false`), `Σ_x m₀(x; k, x') â(x)` is the product of
`â` with the actions `ŵ'ᵀ ⊗ ŵ₂(z)` of the coordinates, weighted by the passage of `𝖢 𝖢` through `𝖢` read on `J`. -/
theorem pairHatAct_pairsMul₀ (F : MaskedDoubleHadamardForm CR) (G : MaskedDoubleHadamardForm CL) (b : Bool)
    {ι : Matrix (stringWire d (pairWord b)) Xo ℂ} (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d b) (k x' : Xo) :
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
  rw [pairHatAct_pairsMul₀_left d b hι hp k x']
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
        rw [← Finset.sum_smul, hN, ← iota_stringCross_sum d b hι hp w' t, Finset.mul_sum, ← hM]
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
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, pairsMul_apply,
          Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        refine Finset.sum_congr rfl fun s _ => ?_
        ring

end Hat

end SymPlGH.Paper.Section15Steps
