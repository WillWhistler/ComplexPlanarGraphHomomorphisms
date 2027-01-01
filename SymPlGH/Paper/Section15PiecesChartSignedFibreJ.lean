module

public import SymPlGH.Paper.Section15PiecesChartSignedFibreAlgGeneric
public import SymPlGH.Paper.Section15PiecesChartSignedFibreGTensor

/-!
# The signed image of the domain of the chart as the graded product of two summand fibres (Lemma 15.72, Step 8)

Let `D.fibreAlgebra` be the fibre algebra of `X` at a cut (`SignedFrobData`), `p_i`, `p_j` even central self-adjoint idempotents
of it with their summand fibres `B_i`, `B_j` and isometries `V_i`, `V_j` (`summandAlg`, `summandIso`), and `Û` a map of
the calculus from an object `Z₀` to `X ⊗ X` (the identification `U` of rule (L2) beside `𝒩`, cut by `e`), read as
`W = ω(Û)`. Then

`J = W^* (V_i ⊗ V_j)`,

numbered by the graded product `Sg = B_i ⊗ B_j^{sop}` (`gTensorAlg`), is an isometry, `J^* J = 1`, as soon as the
reading of `Û Û^*` fixes the reading of `P_i ⊗ P_j` (`P` the maps of the calculus read as the multiplications by
`p`): the product of the two summand fibres lies in the balanced part. Its range projection is `W^* (P_i ⊗ P_j) W`,
and it carries the parity of `Sg` to the parity of `Z₀`.

* `summandPairIso`: the isometry `V_i ⊗ V_j`, numbered;
* `signedImageJ`: **`J = W^* (V_i ⊗ V_j)`**;
* `signedImageJ_iso`: `J^* J = 1`;
* `signedImageJ_range`: `J J^* = W^* ω(P_i ⊗ P_j) W`;
* `signedImageJ_parity`: `Γ_{Z₀} J = J γ_{Sg}`.

Paper: Lemma 15.72 (Step 8, the product of the two actions: the domain `𝖠` is the product of the two summands, cut by
`e`, and lies in the balanced part); Lemma 15.72(ii) (the algebra of a cut piece in the signed coordinates at `e`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

universe u

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
open scoped Kronecker BigOperators

variable {Fr : MatFrame.{u}} {K : CutCalc Fr} {ω : CutSignedCoords K}

namespace SignedFrobData

variable {X I : Fr.Obj} (D : SignedFrobData ω X I) {pi pj : Fin D.fibreAlgebra.N → ℂ}
  (hpi : D.fibreAlgebra.EvenCentral pi) (hppi : D.fibreAlgebra.mul pi pi = pi) (hpsi : D.fibreAlgebra.sstar pi = pi)
  (hpj : D.fibreAlgebra.EvenCentral pj) (hppj : D.fibreAlgebra.mul pj pj = pj) (hpsj : D.fibreAlgebra.sstar pj = pj)

/-- The graded product of the two summand fibres, `Sg = B_i ⊗ B_j^{sop}`. -/
abbrev pairAlg : FinSuperStarAlgebra :=
  gTensorAlg (summandAlg D.fibreAlgebra pi hpi hppi hpsi) (summandAlg D.fibreAlgebra pj hpj hppj hpsj)

/-- **The isometry `V_i ⊗ V_j`**, from the numbered coordinates of `Sg` to those of `X ⊗ X`. -/
def summandPairIso : Matrix (ω.S (Fr.prod X X)) (Fin (D.pairAlg hpi hppi hpsi hpj hppj hpsj).N) ℂ :=
  (summandIso D.fibreAlgebra pi hppi hpsi ⊗ₖ summandIso D.fibreAlgebra pj hppj hpsj).submatrix (pairNumbering ω D.fibreAlgebraE)
    (gTensorE (summandAlg D.fibreAlgebra pi hpi hppi hpsi) (summandAlg D.fibreAlgebra pj hpj hppj hpsj)).symm

variable {Z₀ : Fr.Obj} (Uh : Matrix (Fr.L (Fr.prod X X)) (Fr.L Z₀) ℂ)

/-- **The signed image `J = W^* (V_i ⊗ V_j)`** of the product of the two summand fibres in the coordinates of `Z₀`,
`W = ω(Û)`. -/
def signedImageJ : Matrix (ω.S Z₀) (Fin (D.pairAlg hpi hppi hpsi hpj hppj hpsj).N) ℂ :=
  (ω.ω Z₀ (Fr.prod X X) Uh)ᴴ * D.summandPairIso hpi hppi hpsi hpj hppj hpsj

theorem summandPairIso_iso :
    (D.summandPairIso hpi hppi hpsi hpj hppj hpsj)ᴴ * D.summandPairIso hpi hppi hpsi hpj hppj hpsj = 1 := by
  rw [summandPairIso, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, summandIso_iso, summandIso_iso, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- The multiplications by `p_i` and `p_j`, read on `X ⊗ X`, fix `V_i ⊗ V_j`. -/
theorem leftMat_pair_mul_summandPairIso :
    ((D.fibreAlgebra.leftMat pi ⊗ₖ D.fibreAlgebra.leftMat pj).submatrix (pairNumbering ω D.fibreAlgebraE) (pairNumbering ω D.fibreAlgebraE)) *
        D.summandPairIso hpi hppi hpsi hpj hppj hpsj = D.summandPairIso hpi hppi hpsi hpj hppj hpsj := by
  rw [summandPairIso, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← summandIso_range D.fibreAlgebra pi hppi hpsi,
    ← summandIso_range D.fibreAlgebra pj hppj hpsj, Matrix.mul_assoc, summandIso_iso, Matrix.mul_one, Matrix.mul_assoc,
    summandIso_iso, Matrix.mul_one]

/-- The reading of a product of two maps of the calculus, numbered by the fibre algebra. -/
theorem omega_prodMap_numbered {Pi Pj : Matrix (Fr.L X) (Fr.L X) ℂ} (hPi : Pi ∈ K.maps X X) (hPj : Pj ∈ K.maps X X)
    (hri : (ω.ω X X Pi).submatrix D.fibreAlgebraE.symm D.fibreAlgebraE.symm = D.fibreAlgebra.leftMat pi)
    (hrj : (ω.ω X X Pj).submatrix D.fibreAlgebraE.symm D.fibreAlgebraE.symm = D.fibreAlgebra.leftMat pj) :
    ω.ω _ _ (Fr.prodMap Pi Pj) =
      (D.fibreAlgebra.leftMat pi ⊗ₖ D.fibreAlgebra.leftMat pj).submatrix (pairNumbering ω D.fibreAlgebraE) (pairNumbering ω D.fibreAlgebraE) := by
  rw [ω.prod _ _ hPi hPj, ← hri, ← hrj]
  ext a b
  simp [pairNumbering, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

/-- **`J` is an isometry** when the reading of `Û Û^*` fixes the reading of `P_i ⊗ P_j`. -/
theorem signedImageJ_iso {Pi Pj : Matrix (Fr.L X) (Fr.L X) ℂ} (hPi : Pi ∈ K.maps X X) (hPj : Pj ∈ K.maps X X)
    (hri : (ω.ω X X Pi).submatrix D.fibreAlgebraE.symm D.fibreAlgebraE.symm = D.fibreAlgebra.leftMat pi)
    (hrj : (ω.ω X X Pj).submatrix D.fibreAlgebraE.symm D.fibreAlgebraE.symm = D.fibreAlgebra.leftMat pj)
    (hU : Uh ∈ K.maps Z₀ (Fr.prod X X)) (hUH : Uhᴴ ∈ K.maps (Fr.prod X X) Z₀)
    (hbal : ω.ω Z₀ (Fr.prod X X) Uh * (ω.ω Z₀ (Fr.prod X X) Uh)ᴴ * ω.ω _ _ (Fr.prodMap Pi Pj) =
      ω.ω _ _ (Fr.prodMap Pi Pj)) :
    (D.signedImageJ hpi hppi hpsi hpj hppj hpsj Uh)ᴴ * D.signedImageJ hpi hppi hpsi hpj hppj hpsj Uh = 1 := by
  have hfix := D.leftMat_pair_mul_summandPairIso hpi hppi hpsi hpj hppj hpsj
  rw [← D.omega_prodMap_numbered hPi hPj hri hrj] at hfix
  have hW : ω.ω Z₀ (Fr.prod X X) Uh * (ω.ω Z₀ (Fr.prod X X) Uh)ᴴ *
      D.summandPairIso hpi hppi hpsi hpj hppj hpsj = D.summandPairIso hpi hppi hpsi hpj hppj hpsj := by
    rw [← hfix, ← Matrix.mul_assoc, hbal]
  rw [signedImageJ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (ω.ω Z₀ (Fr.prod X X) Uh), hW, summandPairIso_iso]

/-- **The range projection of `J`**: `J J^* = W^* ω(P_i ⊗ P_j) W`. -/
theorem signedImageJ_range {Pi Pj : Matrix (Fr.L X) (Fr.L X) ℂ} (hPi : Pi ∈ K.maps X X) (hPj : Pj ∈ K.maps X X)
    (hri : (ω.ω X X Pi).submatrix D.fibreAlgebraE.symm D.fibreAlgebraE.symm = D.fibreAlgebra.leftMat pi)
    (hrj : (ω.ω X X Pj).submatrix D.fibreAlgebraE.symm D.fibreAlgebraE.symm = D.fibreAlgebra.leftMat pj) :
    D.signedImageJ hpi hppi hpsi hpj hppj hpsj Uh * (D.signedImageJ hpi hppi hpsi hpj hppj hpsj Uh)ᴴ =
      (ω.ω Z₀ (Fr.prod X X) Uh)ᴴ * ω.ω _ _ (Fr.prodMap Pi Pj) * ω.ω Z₀ (Fr.prod X X) Uh := by
  rw [D.omega_prodMap_numbered hPi hPj hri hrj, signedImageJ, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (D.summandPairIso _ _ _ _ _ _),
    summandPairIso, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, summandIso_range, summandIso_range]
  simp only [Matrix.mul_assoc]

omit D in
/-- The parity operator of a super space is self-adjoint. -/
theorem parityOpS_herm' {a : Type} [Fintype a] [DecidableEq a] (pa : a → ZMod 2) :
    (parityOpS pa)ᴴ = parityOpS pa := by
  rw [parityOpS, Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  simp

/-- The parity of `X ⊗ X` is the product of the parities, through the splitting. -/
theorem parityOpS_pairSplit :
    parityOpS (ω.par (Fr.prod X X)) =
      (D.fibreAlgebra.γ ⊗ₖ D.fibreAlgebra.γ).submatrix (pairNumbering ω D.fibreAlgebraE) (pairNumbering ω D.fibreAlgebraE) := by
  rw [D.fibreAlgebra_γ]
  ext a b
  simp only [parityOpS, Matrix.diagonal_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, pairNumbering,
    Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.symm_apply_apply]
  by_cases h : a = b
  · subst h
    simp only [ite_true, ω.par_split]
    exact negOnePow_add _ _
  · have h' : ¬ ((ω.split X X a).1 = (ω.split X X b).1 ∧ (ω.split X X a).2 = (ω.split X X b).2) := by
      rintro ⟨h1, h2⟩
      exact h ((ω.split X X).injective (Prod.ext h1 h2))
    by_cases h1 : (ω.split X X a).1 = (ω.split X X b).1
    · have h2 : ¬ (ω.split X X a).2 = (ω.split X X b).2 := fun h2 => h' ⟨h1, h2⟩
      simp [h, h2]
    · simp [h, h1]

/-- **`J` carries the parity of the graded product to the parity of `Z₀`**, for an even `Û`. -/
theorem signedImageJ_parity (hU : Uh ∈ K.maps Z₀ (Fr.prod X X)) :
    parityOpS (ω.par Z₀) * D.signedImageJ hpi hppi hpsi hpj hppj hpsj Uh =
      D.signedImageJ hpi hppi hpsi hpj hppj hpsj Uh * (D.pairAlg hpi hppi hpsi hpj hppj hpsj).γ := by
  have hev := ω.even _ hU
  have hev' : parityOpS (ω.par Z₀) * (ω.ω Z₀ (Fr.prod X X) Uh)ᴴ =
      (ω.ω Z₀ (Fr.prod X X) Uh)ᴴ * parityOpS (ω.par (Fr.prod X X)) := by
    have := congrArg Matrix.conjTranspose hev
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, parityOpS_herm', parityOpS_herm'] at this
    exact this
  have hV : parityOpS (ω.par (Fr.prod X X)) * D.summandPairIso hpi hppi hpsi hpj hppj hpsj =
      D.summandPairIso hpi hppi hpsi hpj hppj hpsj * (D.pairAlg hpi hppi hpsi hpj hppj hpsj).γ := by
    rw [D.parityOpS_pairSplit, summandPairIso, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      summandIso_γ hpi hppi hpsi, summandIso_γ hpj hppj hpsj, Matrix.mul_kronecker_mul]
    rw [show (D.pairAlg hpi hppi hpsi hpj hppj hpsj).γ =
        (gParity (summandAlg D.fibreAlgebra pi hpi hppi hpsi) (summandAlg D.fibreAlgebra pj hpj hppj hpsj)).submatrix
          (gTensorE (summandAlg D.fibreAlgebra pi hpi hppi hpsi) (summandAlg D.fibreAlgebra pj hpj hppj hpsj)).symm
          (gTensorE (summandAlg D.fibreAlgebra pi hpi hppi hpsi) (summandAlg D.fibreAlgebra pj hpj hppj hpsj)).symm from rfl,
      Matrix.submatrix_mul_equiv]
    rfl
  rw [signedImageJ, ← Matrix.mul_assoc, hev', Matrix.mul_assoc, hV, Matrix.mul_assoc]

omit D in
/-- **The balance hypothesis from the calculus**: `Û Û^* (P_i ⊗ P_j) = P_i ⊗ P_j` among maps of the calculus reads as
the hypothesis `hbal` of `signedImageJ_iso`. -/
theorem omega_hbal {Pi Pj : Matrix (Fr.L X) (Fr.L X) ℂ}
    (hU : Uh ∈ K.maps Z₀ (Fr.prod X X)) (hUH : Uhᴴ ∈ K.maps (Fr.prod X X) Z₀)
    (hP : Fr.prodMap Pi Pj ∈ K.maps (Fr.prod X X) (Fr.prod X X))
    (hUHP : Uhᴴ * Fr.prodMap Pi Pj ∈ K.maps (Fr.prod X X) Z₀)
    (h : Uh * Uhᴴ * Fr.prodMap Pi Pj = Fr.prodMap Pi Pj) :
    ω.ω Z₀ (Fr.prod X X) Uh * (ω.ω Z₀ (Fr.prod X X) Uh)ᴴ * ω.ω _ _ (Fr.prodMap Pi Pj) =
      ω.ω _ _ (Fr.prodMap Pi Pj) := by
  have e := congrArg (ω.ω (Fr.prod X X) (Fr.prod X X)) h
  rw [Matrix.mul_assoc, ω.comp _ _ hUHP hU, ω.comp _ _ hP hUH, ω.adj _ hU] at e
  rw [Matrix.mul_assoc]
  exact e

end SignedFrobData

end SymPlGH.Paper.Section15Steps
