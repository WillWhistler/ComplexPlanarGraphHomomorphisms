module

public import SymPlGH.Paper.Section15PiecesChartSignedFibreJ
public import SymPlGH.Paper.Section15PiecesChartSignedPairSwap

/-!
# The signed image as the graded product with the first summand opposite (Lemma 15.72, Step 8)

With the fibre algebra `D.fibreAlgebra` of `X` at a cut (`SignedFrobData`), two even central self-adjoint idempotents
`p_i`, `p_j` with their summand fibres `B_i`, `B_j`, and `J = W^* (V_i ⊗ V_j)` (`signedImageJ`):

* `pairAlgOp`: the graded product `B_j ⊗ B_i^{sop}`, which is `B_i^{sop} ⊗ B_j` through the Koszul exchange;
* `signedImageJOp`: **`J′ = J Σ`**, `Σ` the Koszul exchange from `B_j ⊗ B_i` to `B_i ⊗ B_j`;
* `signedImageJOp_iso`, `signedImageJOp_range`, `signedImageJOp_parity`: `J′` is an isometry with the range projection of
  `J`, carrying the parity of `B_j ⊗ B_i^{sop}` to that of `Z₀`;
* `summandPairIso_fix`: `W W^*` fixes `V_i ⊗ V_j`;
* `fibre_par`, `summandIso_conjTranspose_u`, `summandPairIso_conjTranspose_mulVec`: the parities of the coordinates of a
  homogeneous vector, `V_p^*` on the unit, and `(V_i ⊗ V_j)^*` on tensors;
* `summandPairIso_ofP`, `summandIso_fibre_par`, `omega_mu_mulVec`: `V_i ⊗ V_j` on tensors, the parities of the
  coordinates of a homogeneous vector of a summand, and the product of the fibre algebra as the reading of `μ`.

Paper: Lemma 15.72, Step 8 (the domain `𝖠` is the product of the two summands, the first with the opposite product);
Lemma 15.72(ii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

universe u

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
open scoped Kronecker BigOperators

/-- The parity `0` or `1` of a boolean. -/
def boolZ (b : Bool) : ZMod 2 := if b then 1 else 0

variable {Fr : MatFrame.{u}} {K : CutCalc Fr} {ω : CutSignedCoords K}

namespace SignedFrobData

variable {X I : Fr.Obj} (D : SignedFrobData ω X I) {pi pj : Fin D.fibreAlgebra.N → ℂ}
  (hpi : D.fibreAlgebra.EvenCentral pi) (hppi : D.fibreAlgebra.mul pi pi = pi) (hpsi : D.fibreAlgebra.sstar pi = pi)
  (hpj : D.fibreAlgebra.EvenCentral pj) (hppj : D.fibreAlgebra.mul pj pj = pj) (hpsj : D.fibreAlgebra.sstar pj = pj)

/-- **The graded product `B_j ⊗ B_i^{sop}`** of the two summand fibres. -/
abbrev pairAlgOp : FinSuperStarAlgebra :=
  gTensorAlg (summandAlg D.fibreAlgebra pj hpj hppj hpsj) (summandAlg D.fibreAlgebra pi hpi hppi hpsi)

variable {Z₀ : Fr.Obj} (Uh : Matrix (Fr.L (Fr.prod X X)) (Fr.L Z₀) ℂ)

/-- **The signed image `J′ = W^* (V_i ⊗ V_j) Σ`** numbered by `B_j ⊗ B_i^{sop}`, `Σ` the Koszul exchange. -/
def signedImageJOp : Matrix (ω.S Z₀) (Fin (D.pairAlgOp hpi hppi hpsi hpj hppj hpsj).N) ℂ :=
  D.signedImageJ hpi hppi hpsi hpj hppj hpsj Uh *
    koszulSwapN (summandAlg D.fibreAlgebra pi hpi hppi hpsi) (summandAlg D.fibreAlgebra pj hpj hppj hpsj)

/-- **`J′` is an isometry** when the reading of `Û Û^*` fixes the reading of `P_i ⊗ P_j`. -/
theorem signedImageJOp_iso {Pi Pj : Matrix (Fr.L X) (Fr.L X) ℂ} (hPi : Pi ∈ K.maps X X) (hPj : Pj ∈ K.maps X X)
    (hri : (ω.ω X X Pi).submatrix D.fibreAlgebraE.symm D.fibreAlgebraE.symm = D.fibreAlgebra.leftMat pi)
    (hrj : (ω.ω X X Pj).submatrix D.fibreAlgebraE.symm D.fibreAlgebraE.symm = D.fibreAlgebra.leftMat pj)
    (hU : Uh ∈ K.maps Z₀ (Fr.prod X X)) (hUH : Uhᴴ ∈ K.maps (Fr.prod X X) Z₀)
    (hbal : ω.ω Z₀ (Fr.prod X X) Uh * (ω.ω Z₀ (Fr.prod X X) Uh)ᴴ * ω.ω _ _ (Fr.prodMap Pi Pj) =
      ω.ω _ _ (Fr.prodMap Pi Pj)) :
    (D.signedImageJOp hpi hppi hpsi hpj hppj hpsj Uh)ᴴ * D.signedImageJOp hpi hppi hpsi hpj hppj hpsj Uh = 1 := by
  rw [signedImageJOp, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (D.signedImageJ _ _ _ _ _ _ Uh)ᴴ,
    D.signedImageJ_iso hpi hppi hpsi hpj hppj hpsj Uh hPi hPj hri hrj hU hUH hbal, Matrix.one_mul,
    koszulSwapN_unitary]

/-- **The range projection of `J′` is that of `J`.** -/
theorem signedImageJOp_range :
    D.signedImageJOp hpi hppi hpsi hpj hppj hpsj Uh * (D.signedImageJOp hpi hppi hpsi hpj hppj hpsj Uh)ᴴ =
      D.signedImageJ hpi hppi hpsi hpj hppj hpsj Uh * (D.signedImageJ hpi hppi hpsi hpj hppj hpsj Uh)ᴴ := by
  rw [signedImageJOp, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (koszulSwapN _ _),
    koszulSwapN_unitary', Matrix.one_mul]

/-- **`J′` carries the parity of `B_j ⊗ B_i^{sop}` to the parity of `Z₀`**, for an even `Û`. -/
theorem signedImageJOp_parity (hU : Uh ∈ K.maps Z₀ (Fr.prod X X)) :
    parityOpS (ω.par Z₀) * D.signedImageJOp hpi hppi hpsi hpj hppj hpsj Uh =
      D.signedImageJOp hpi hppi hpsi hpj hppj hpsj Uh * (D.pairAlgOp hpi hppi hpsi hpj hppj hpsj).γ := by
  rw [signedImageJOp, ← Matrix.mul_assoc, D.signedImageJ_parity hpi hppi hpsi hpj hppj hpsj Uh hU, Matrix.mul_assoc,
    γ_koszulSwapN, Matrix.mul_assoc]

/-- **`W W^*` fixes `V_i ⊗ V_j`** when the reading of `Û Û^*` fixes the reading of `P_i ⊗ P_j`. -/
theorem summandPairIso_fix {Pi Pj : Matrix (Fr.L X) (Fr.L X) ℂ} (hPi : Pi ∈ K.maps X X) (hPj : Pj ∈ K.maps X X)
    (hri : (ω.ω X X Pi).submatrix D.fibreAlgebraE.symm D.fibreAlgebraE.symm = D.fibreAlgebra.leftMat pi)
    (hrj : (ω.ω X X Pj).submatrix D.fibreAlgebraE.symm D.fibreAlgebraE.symm = D.fibreAlgebra.leftMat pj)
    (hbal : ω.ω Z₀ (Fr.prod X X) Uh * (ω.ω Z₀ (Fr.prod X X) Uh)ᴴ * ω.ω _ _ (Fr.prodMap Pi Pj) =
      ω.ω _ _ (Fr.prodMap Pi Pj)) :
    ω.ω Z₀ (Fr.prod X X) Uh * (ω.ω Z₀ (Fr.prod X X) Uh)ᴴ * D.summandPairIso hpi hppi hpsi hpj hppj hpsj =
      D.summandPairIso hpi hppi hpsi hpj hppj hpsj := by
  have hfix := D.leftMat_pair_mul_summandPairIso hpi hppi hpsi hpj hppj hpsj
  rw [← D.omega_prodMap_numbered hPi hPj hri hrj] at hfix
  rw [← hfix, ← Matrix.mul_assoc, hbal]

/-- `V_i ⊗ V_j` on a tensor `x ⊗ y`, in the split coordinates of `X ⊗ X`. -/
theorem summandPairIso_ofP (x : Fin (summandAlg D.fibreAlgebra pi hpi hppi hpsi).N → ℂ)
    (y : Fin (summandAlg D.fibreAlgebra pj hpj hppj hpsj).N → ℂ) :
    D.summandPairIso hpi hppi hpsi hpj hppj hpsj *ᵥ ofP _ _ (vecTensor x y) =
      fun s => (summandIso D.fibreAlgebra pi hppi hpsi *ᵥ x) (D.fibreAlgebraE (ω.split X X s).1) *
        (summandIso D.fibreAlgebra pj hppj hpsj *ᵥ y) (D.fibreAlgebraE (ω.split X X s).2) := by
  rw [summandPairIso, Matrix.submatrix_mulVec_equiv]
  have h : ofP _ _ (vecTensor x y) ∘ (gTensorE (summandAlg D.fibreAlgebra pi hpi hppi hpsi)
      (summandAlg D.fibreAlgebra pj hpj hppj hpsj)).symm.symm = vecTensor x y := by
    funext q
    simp only [ofP, Function.comp_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  rw [h, kron_mulVec_vecTensor]
  rfl

/-- **The coordinates of a homogeneous vector of a summand have its parity**: a coordinate `s` of `X` at which
`V_p x` does not vanish, `x` of parity `b`, has the parity `b`. -/
theorem summandIso_fibre_par {p : Fin D.fibreAlgebra.N → ℂ} (hp : D.fibreAlgebra.EvenCentral p)
    (hpp : D.fibreAlgebra.mul p p = p) (hps : D.fibreAlgebra.sstar p = p) {b : Bool}
    {x : Fin (summandAlg D.fibreAlgebra p hp hpp hps).N → ℂ} (hx : IsHom _ b x) (s : ω.S X)
    (hs : (summandIso D.fibreAlgebra p hpp hps *ᵥ x) (D.fibreAlgebraE s) ≠ 0) : ω.par X s = boolZ b := by
  have hγ : D.fibreAlgebra.γ *ᵥ (summandIso D.fibreAlgebra p hpp hps *ᵥ x) =
      pSign b • (summandIso D.fibreAlgebra p hpp hps *ᵥ x) := by
    rw [mulVec_mulVec, summandIso_γ hp hpp hps, ← mulVec_mulVec, hx, mulVec_smul]
  have he := congrFun hγ (D.fibreAlgebraE s)
  rw [D.fibreAlgebra_γ, Matrix.submatrix_mulVec_equiv] at he
  simp only [Function.comp_apply, Equiv.symm_symm, Equiv.symm_apply_apply, parityOpS, mulVec_diagonal,
    Pi.smul_apply, smul_eq_mul] at he
  have hv := mul_right_cancel₀ hs he
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h01 (ω.par X s) with h | h <;> rw [h] at hv ⊢ <;> cases b <;>
    first | rfl | (exfalso; rw [show (1 : ZMod 2).val = 1 from rfl] at hv; norm_num [pSign] at hv) |
      (exfalso; rw [show (0 : ZMod 2).val = 0 from rfl] at hv; norm_num [pSign] at hv)

/-- **The product of the fibre algebra is the reading of `μ`**: `ω(μ) (x ⊗ x′) = c⁻¹ (x x′)` in the coordinates of
`X`. -/
theorem omega_mu_mulVec (x x' : Fin D.fibreAlgebra.N → ℂ) :
    (ω.ω _ _ D.μ *ᵥ fun u => x (D.fibreAlgebraE (ω.split X X u).1) * x' (D.fibreAlgebraE (ω.split X X u).2)) =
      fun s => D.c⁻¹ * D.fibreAlgebra.mul x x' (D.fibreAlgebraE s) := by
  funext s
  have hc := D.c_ne
  rw [FinSuperStarAlgebra.mul, D.fibreAlgebra_m, smul_mulVec, Matrix.submatrix_mulVec_equiv]
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Equiv.symm_apply_apply, ← mul_assoc, inv_mul_cancel₀ hc,
    one_mul]
  rfl

/-- **The coordinates of a homogeneous vector of the fibre algebra have its parity.** -/
theorem fibre_par {b : Bool} {x : Fin D.fibreAlgebra.N → ℂ} (hx : IsHom _ b x) (s : ω.S X)
    (hs : x (D.fibreAlgebraE s) ≠ 0) : ω.par X s = boolZ b := by
  have he := congrFun hx (D.fibreAlgebraE s)
  rw [D.fibreAlgebra_γ, Matrix.submatrix_mulVec_equiv] at he
  simp only [Function.comp_apply, Equiv.symm_symm, Equiv.symm_apply_apply, parityOpS, mulVec_diagonal,
    Pi.smul_apply, smul_eq_mul] at he
  have hv := mul_right_cancel₀ hs he
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h01 (ω.par X s) with h | h <;> rw [h] at hv ⊢ <;> cases b <;>
    first | rfl | (exfalso; rw [show (1 : ZMod 2).val = 1 from rfl] at hv; norm_num [pSign] at hv) |
      (exfalso; rw [show (0 : ZMod 2).val = 0 from rfl] at hv; norm_num [pSign] at hv)

/-- **`V_p^*` carries the unit of the fibre algebra to the unit of the summand fibre.** -/
theorem summandIso_conjTranspose_u {p : Fin D.fibreAlgebra.N → ℂ} (hp : D.fibreAlgebra.EvenCentral p)
    (hpp : D.fibreAlgebra.mul p p = p) (hps : D.fibreAlgebra.sstar p = p) :
    (summandIso D.fibreAlgebra p hpp hps)ᴴ *ᵥ D.fibreAlgebra.u = (summandAlg D.fibreAlgebra p hp hpp hps).u := by
  calc (summandIso D.fibreAlgebra p hpp hps)ᴴ *ᵥ D.fibreAlgebra.u =
        ((summandIso D.fibreAlgebra p hpp hps)ᴴ * summandIso D.fibreAlgebra p hpp hps *
          (summandIso D.fibreAlgebra p hpp hps)ᴴ) *ᵥ D.fibreAlgebra.u := by
        rw [summandIso_iso, Matrix.one_mul]
    _ = (summandIso D.fibreAlgebra p hpp hps)ᴴ *ᵥ (D.fibreAlgebra.leftMat p *ᵥ D.fibreAlgebra.u) := by
        rw [Matrix.mul_assoc, summandIso_range, mulVec_mulVec]
    _ = (summandIso D.fibreAlgebra p hpp hps)ᴴ *ᵥ p := by
        rw [leftMat_mulVec, FinSuperStarAlgebra.mul_one']
    _ = (summandIso D.fibreAlgebra p hpp hps)ᴴ *ᵥ
          (summandIso D.fibreAlgebra p hpp hps *ᵥ (summandAlg D.fibreAlgebra p hp hpp hps).u) := by
        rw [summandIso_u hp hpp hps]
    _ = _ := by
        rw [mulVec_mulVec, summandIso_iso, one_mulVec]

/-- `(V_i ⊗ V_j)^*` on a tensor in the split coordinates of `X ⊗ X`. -/
theorem summandPairIso_conjTranspose_mulVec (a b : Fin D.fibreAlgebra.N → ℂ) :
    (D.summandPairIso hpi hppi hpsi hpj hppj hpsj)ᴴ *ᵥ
        (fun s => a (D.fibreAlgebraE (ω.split X X s).1) * b (D.fibreAlgebraE (ω.split X X s).2)) =
      ofP _ _ (vecTensor ((summandIso D.fibreAlgebra pi hppi hpsi)ᴴ *ᵥ a)
        ((summandIso D.fibreAlgebra pj hppj hpsj)ᴴ *ᵥ b)) := by
  rw [summandPairIso, conjTranspose_submatrix, Matrix.submatrix_mulVec_equiv, conjTranspose_kronecker]
  have h : (fun s => a (D.fibreAlgebraE (ω.split X X s).1) * b (D.fibreAlgebraE (ω.split X X s).2)) ∘
      (pairNumbering ω D.fibreAlgebraE).symm = vecTensor a b := by
    funext q
    simp only [Function.comp_apply, pairNumbering, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Equiv.apply_symm_apply, Prod.map, vecTensor]
  rw [h, kron_mulVec_vecTensor]
  rfl

end SignedFrobData

end SymPlGH.Paper.Section15Steps
