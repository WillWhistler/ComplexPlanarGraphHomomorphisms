module

public import SymPlGH.Paper.Section15LoopsSwapProj

@[expose] public section

/-!
# Section 15.12, Lemma 15.67: the product of the pairs of loops in the two orders of the doubled wire

The product of pairs `v((x₁ ⊗ y₁) ⊗ (x₂ ⊗ y₂)) = x₂ x₁ ⊗ y₁ y₂` of `𝖢 𝖢` is built from the passage `C(𝖢𝖢, 𝖢)` and two
products of `𝖢`. Along `U = c_{R,L}` both are carried from `T = F_R F_L` to `F = F_L F_R`
(`loopSwap_mul`, `loopSwap_cross_right`, `loopPairSwap_cross_left`), and so is the product of pairs:
`v_F = (U ⊗ U) v_T ((U ⊗ U) ⊗ (U ⊗ U))*` (`loopPairSwap_pairsMul`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Abstract

variable {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

/-- The product of pairs of a passage `C` of the pairs through the wire and a product `m` of the wire:
`v(z, p) = Σ C((x, r), (p₁, p₂₁)) m(z₁, (x, r₁)) m(z₂, (r₂, p₂₂))`. -/
def loopPairCompose (C : Matrix (W × (W × W)) ((W × W) × W) ℂ) (m : Matrix W (W × W) ℂ) :
    Matrix (W × W) ((W × W) × (W × W)) ℂ :=
  Matrix.of fun z p => ∑ x, ∑ r : W × W, C (x, r) (p.1, p.2.1) * m z.1 (x, r.1) * m z.2 (r.2, p.2.2)

/-- `((x, a), (b, w)) ↦ ((x, (a, b)), w)`. -/
def pairRegroupOut (W : Type) : (W × W) × (W × W) ≃ (W × (W × W)) × W where
  toFun p := ((p.1.1, (p.1.2, p.2.1)), p.2.2)
  invFun q := ((q.1.1, q.1.2.1), (q.1.2.2, q.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- `(p, (q, w)) ↦ ((p, q), w)`. -/
def pairRegroupIn (W : Type) : (W × W) × (W × W) ≃ ((W × W) × W) × W where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun q := (q.1.1, (q.1.2, q.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem loopPairCompose_eq (C : Matrix (W × (W × W)) ((W × W) × W) ℂ) (m : Matrix W (W × W) ℂ) :
    loopPairCompose C m = (m ⊗ₖ m) * (C ⊗ₖ (1 : Matrix W W ℂ)).submatrix (pairRegroupOut W) (pairRegroupIn W) := by
  ext z p
  simp only [loopPairCompose, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.submatrix_apply, pairRegroupOut, pairRegroupIn, Equiv.coe_fn_mk, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem kron4_regroupOut (U : Matrix W' W ℂ) :
    ((U ⊗ₖ (U ⊗ₖ U)) ⊗ₖ U).submatrix (pairRegroupOut W') (pairRegroupOut W) = (U ⊗ₖ U) ⊗ₖ (U ⊗ₖ U) := by
  ext ⟨⟨x, a⟩, ⟨b, w⟩⟩ ⟨⟨x', a'⟩, ⟨b', w'⟩⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, pairRegroupOut, Equiv.coe_fn_mk]
  ring

theorem kron4_regroupIn (U : Matrix W' W ℂ) :
    (((U ⊗ₖ U) ⊗ₖ U) ⊗ₖ U).submatrix (pairRegroupIn W') (pairRegroupIn W) = (U ⊗ₖ U) ⊗ₖ (U ⊗ₖ U) := by
  ext ⟨⟨x, a⟩, ⟨b, w⟩⟩ ⟨⟨x', a'⟩, ⟨b', w'⟩⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, pairRegroupIn, Equiv.coe_fn_mk]
  ring

/-- **The product of pairs is carried along a unitary.** -/
theorem loopPairCompose_conj (U : Matrix W' W ℂ) (h1 : Uᴴ * U = 1) (h2 : U * Uᴴ = 1)
    (C : Matrix (W × (W × W)) ((W × W) × W) ℂ) (m : Matrix W (W × W) ℂ) :
    loopPairCompose ((U ⊗ₖ (U ⊗ₖ U)) * C * ((U ⊗ₖ U) ⊗ₖ U)ᴴ) (U * m * (U ⊗ₖ U)ᴴ) =
      (U ⊗ₖ U) * loopPairCompose C m * ((U ⊗ₖ U) ⊗ₖ (U ⊗ₖ U))ᴴ := by
  set K := (U ⊗ₖ U) ⊗ₖ (U ⊗ₖ U) with hKd
  have hK : Kᴴ * K = 1 := by
    simp only [K, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h1, Matrix.one_kronecker_one]
  have hm : (U * m * (U ⊗ₖ U)ᴴ) ⊗ₖ (U * m * (U ⊗ₖ U)ᴴ) = (U ⊗ₖ U) * (m ⊗ₖ m) * Kᴴ := by
    simp only [K, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  have hC : ((U ⊗ₖ (U ⊗ₖ U)) * C * ((U ⊗ₖ U) ⊗ₖ U)ᴴ) ⊗ₖ (1 : Matrix W' W' ℂ) =
      ((U ⊗ₖ (U ⊗ₖ U)) ⊗ₖ U) * (C ⊗ₖ (1 : Matrix W W ℂ)) * (((U ⊗ₖ U) ⊗ₖ U) ⊗ₖ U)ᴴ := by
    rw [Matrix.conjTranspose_kronecker (((U ⊗ₖ U) ⊗ₖ U)), ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, h2]
  have hs : (((U ⊗ₖ (U ⊗ₖ U)) ⊗ₖ U) * (C ⊗ₖ (1 : Matrix W W ℂ)) * (((U ⊗ₖ U) ⊗ₖ U) ⊗ₖ U)ᴴ).submatrix
        (pairRegroupOut W') (pairRegroupIn W') =
      K * (C ⊗ₖ (1 : Matrix W W ℂ)).submatrix (pairRegroupOut W) (pairRegroupIn W) * Kᴴ := by
    have eIn : ((U ⊗ₖ U) ⊗ₖ (U ⊗ₖ U))ᴴ =
        ((((U ⊗ₖ U) ⊗ₖ U) ⊗ₖ U).submatrix (pairRegroupIn W') (pairRegroupIn W))ᴴ := by rw [kron4_regroupIn]
    rw [hKd, eIn, ← kron4_regroupOut U, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv]
  rw [loopPairCompose_eq, loopPairCompose_eq, hm, hC, hs]
  calc (U ⊗ₖ U) * (m ⊗ₖ m) * Kᴴ * (K * (C ⊗ₖ (1 : Matrix W W ℂ)).submatrix (pairRegroupOut W) (pairRegroupIn W) * Kᴴ)
      = (U ⊗ₖ U) * (m ⊗ₖ m) * (Kᴴ * K) * (C ⊗ₖ (1 : Matrix W W ℂ)).submatrix (pairRegroupOut W) (pairRegroupIn W) *
          Kᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hK, Matrix.mul_one]; simp only [Matrix.mul_assoc]

end Abstract


variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- The passage `C(𝖢𝖢, 𝖢)` read through the coordinates of `𝖢 𝖢` as pairs. -/
def pairCrossSplit (b : Bool) :
    Matrix (stringWire d (loopWord b) × (stringWire d (loopWord b) × stringWire d (loopWord b)))
      ((stringWire d (loopWord b) × stringWire d (loopWord b)) × stringWire d (loopWord b)) ℂ :=
  (stringCross d (pairWord b) (loopWord b)).submatrix (Equiv.prodCongr (Equiv.refl _) (pairSplit d b).symm)
    (Equiv.prodCongr (pairSplit d b).symm (Equiv.refl _))

/-- **The product of pairs** is the product of pairs of its passage and of the product of `𝖢`. -/
theorem pairsMul_eq_compose (b : Bool) :
    pairsMul d b = (loopPairCompose (pairCrossSplit d b) (loopMul d b)).submatrix (pairSplit d b)
      (Equiv.prodCongr (pairSplit d b) (pairSplit d b)) := by
  ext z p
  rw [pairsMul_apply]
  simp only [Matrix.submatrix_apply, loopPairCompose, Matrix.of_apply, pairCrossSplit, Equiv.prodCongr_apply,
    Prod.map, Equiv.coe_refl, id, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Fintype.sum_equiv (pairSplit d b) _ _ (fun r => by simp only [Equiv.symm_apply_apply])

/-- `C(F F, F) = (U ⊗ V) C(T T, T) (V ⊗ U)*`. -/
theorem pairCross_false_eq :
    stringCross d (pairWord false) (loopWord false) =
      (loopSwap d ⊗ₖ loopPairSwap d) * stringCross d (pairWord true) (loopWord true) *
        (loopPairSwap d ⊗ₖ loopSwap d)ᴴ := by
  have N1 := loopSwap_cross_right d (pairWord true)
  have N2 := loopPairSwap_cross_left d (loopWord false)
  have u1 : (loopPairSwap d ⊗ₖ (1 : Matrix (stringWire d (loopWord false)) (stringWire d (loopWord false)) ℂ)) *
      (loopPairSwap d ⊗ₖ (1 : Matrix (stringWire d (loopWord false)) (stringWire d (loopWord false)) ℂ))ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, loopPairSwap_coiso, Matrix.conjTranspose_one,
      Matrix.mul_one, Matrix.one_kronecker_one]
  have u2 : ((1 : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true)) ℂ) ⊗ₖ loopSwap d) *
      ((1 : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true)) ℂ) ⊗ₖ loopSwap d)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, loopSwap_coiso, Matrix.conjTranspose_one,
      Matrix.mul_one, Matrix.one_kronecker_one]
  have hF : stringCross d (pairWord false) (loopWord false) =
      ((1 : Matrix (stringWire d (loopWord false)) (stringWire d (loopWord false)) ℂ) ⊗ₖ loopPairSwap d) *
        stringCross d (pairWord true) (loopWord false) *
        (loopPairSwap d ⊗ₖ (1 : Matrix (stringWire d (loopWord false)) (stringWire d (loopWord false)) ℂ))ᴴ := by
    rw [N2, Matrix.mul_assoc, u1, Matrix.mul_one]
  have hT : stringCross d (pairWord true) (loopWord false) =
      (loopSwap d ⊗ₖ (1 : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true)) ℂ)) *
        stringCross d (pairWord true) (loopWord true) *
        ((1 : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true)) ℂ) ⊗ₖ loopSwap d)ᴴ := by
    rw [N1, Matrix.mul_assoc, u2, Matrix.mul_one]
  have k1 : ((1 : Matrix (stringWire d (loopWord false)) (stringWire d (loopWord false)) ℂ) ⊗ₖ loopPairSwap d) *
      (loopSwap d ⊗ₖ (1 : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true)) ℂ)) =
      loopSwap d ⊗ₖ loopPairSwap d := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have k2 : (loopPairSwap d ⊗ₖ (1 : Matrix (stringWire d (loopWord false)) (stringWire d (loopWord false)) ℂ)) *
      ((1 : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true)) ℂ) ⊗ₖ loopSwap d) =
      loopPairSwap d ⊗ₖ loopSwap d := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hF, hT, ← k1, ← k2, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem kron_loopPairSwap_out :
    (loopSwap d ⊗ₖ loopPairSwap d).submatrix (Equiv.prodCongr (Equiv.refl _) (pairSplit d false).symm)
        (Equiv.prodCongr (Equiv.refl _) (pairSplit d true).symm) =
      loopSwap d ⊗ₖ (loopSwap d ⊗ₖ loopSwap d) := by
  ext ⟨x, a⟩ ⟨y, c⟩
  simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, loopPairSwap, Equiv.apply_symm_apply]

theorem kron_loopPairSwap_in :
    (loopPairSwap d ⊗ₖ loopSwap d).submatrix (Equiv.prodCongr (pairSplit d false).symm (Equiv.refl _))
        (Equiv.prodCongr (pairSplit d true).symm (Equiv.refl _)) =
      (loopSwap d ⊗ₖ loopSwap d) ⊗ₖ loopSwap d := by
  ext ⟨a, x⟩ ⟨c, y⟩
  simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, loopPairSwap, Equiv.apply_symm_apply]

/-- The passage of the pairs through the wire, read on pairs, is carried along `U`. -/
theorem pairCrossSplit_false_eq :
    pairCrossSplit d false = (loopSwap d ⊗ₖ (loopSwap d ⊗ₖ loopSwap d)) * pairCrossSplit d true *
      ((loopSwap d ⊗ₖ loopSwap d) ⊗ₖ loopSwap d)ᴴ := by
  rw [pairCrossSplit, pairCross_false_eq, ← kron_loopPairSwap_out, ← kron_loopPairSwap_in,
    Matrix.conjTranspose_submatrix, pairCrossSplit, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem kron_loopPairSwap :
    loopPairSwap d ⊗ₖ loopPairSwap d =
      ((loopSwap d ⊗ₖ loopSwap d) ⊗ₖ (loopSwap d ⊗ₖ loopSwap d)).submatrix
        (Equiv.prodCongr (pairSplit d false) (pairSplit d false)) (Equiv.prodCongr (pairSplit d true) (pairSplit d true)) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  rfl

/-- **The product of pairs of `𝖢 𝖢` is carried along `U ⊗ U`**: `v_F = V v_T (V ⊗ V)*`, `V = U ⊗ U`. -/
theorem loopPairSwap_pairsMul :
    pairsMul d false = loopPairSwap d * pairsMul d true * (loopPairSwap d ⊗ₖ loopPairSwap d)ᴴ := by
  rw [pairsMul_eq_compose, pairsMul_eq_compose, pairCrossSplit_false_eq, loopMul_false_eq,
    loopPairCompose_conj (loopSwap d) (loopSwap_iso d) (loopSwap_coiso d), kron_loopPairSwap,
    Matrix.conjTranspose_submatrix, loopPairSwap, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

end SymPlGH.Paper.Section15Steps
