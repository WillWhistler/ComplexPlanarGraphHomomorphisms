module

public import SymPlGH.Evaluation.Structural.AtomSelfDual
public import SymPlGH.Evaluation.Structural.OpenedFusionReadings

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fusion readings of the code of the atoms

Theorem 17.5, read as identities of maps of ranges for the code of
the atoms: the vacuum row `μ (P_a ⊗ P_0) μ* = P_a / s` (`atom_vacuumRowReading`), `P_0 = P_0^t`
(`atom_cupVacuumReading`), the Frobenius identity of COPY with the native cap
(`atom_frobeniusReading`), and the bent row `μ (I ⊗ P_a^t) μ* = I / s` (`atom_bentRowReading`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Structural

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames Matrix
open scoped Matrix Kronecker

variable {n : ℕ} (C : CodeAtoms (Fin n))

/-- The reader on a basis vector of the code: `ρ(e_a ⊗ w) = d^(-1/2) P_a w`. -/
theorem codeReader_basis_mulVec (a : C.A) (w : Fin n → ℂ) :
    codeReader C *ᵥ tensorVec (fun p => codeIso C p a) w =
      ((Real.sqrt C.d : ℝ) : ℂ)⁻¹ • (C.P a *ᵥ w) := by
  have hd := sqrt_d_ne_zero C
  rw [← readerHat_basis, readerHat, smul_mulVec, inv_smul_smul₀ hd]

/-- Two maps supported on the code agree when they agree on the basis columns. -/
theorem eq_of_code_columns {X : Type} (A B : Matrix X ((Fin n × Fin n) × Fin n) ℂ)
    (hA : A * (codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = A)
    (hB : B * (codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = B)
    (h : ∀ (a : C.A) (w : Fin n), A *ᵥ tensorVec (fun p => codeIso C p a) (Pi.single w 1) =
      B *ᵥ tensorVec (fun p => codeIso C p a) (Pi.single w 1)) : A = B := by
  have split : codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) =
      ((codeIso C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) : Matrix ((Fin n × Fin n) × Fin n) (C.A × Fin n) ℂ) *
        ((codeIso C)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]; rfl
  have cols : A * ((codeIso C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) :
      Matrix ((Fin n × Fin n) × Fin n) (C.A × Fin n) ℂ) =
      B * (codeIso C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    ext x ⟨a, w⟩
    rw [mul_apply_col, mul_apply_col, ← tensorVec_single, kron_mulVec_tensorVec', one_mulVec,
      ← codeIso_col_eq, h]
  rw [← hA, ← hB, split, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cols]

/-- The copy matrix sends the basis vector at `w` to its tensor square. -/
theorem copy_mulVec_single (w : Fin n) :
    copyMatrix (Fin n) *ᵥ Pi.single w (1 : ℂ) = tensorVec (Pi.single w 1) (Pi.single w 1) := by
  funext ⟨i, j⟩
  simp only [mulVec, dotProduct, copyMatrix, tensorVec, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single w (fun b _ hb => by simp [hb]) (by simp)]
  by_cases hi : i = w <;> by_cases hj : j = w <;> simp [hi, hj]

/-- The adjoint copy multiplies two vectors entrywise. -/
theorem copy_adjoint_mulVec_tensorVec (u v : Fin n → ℂ) :
    (copyMatrix (Fin n))ᴴ *ᵥ tensorVec u v = fun x => u x * v x := by
  funext x
  simp only [mulVec, dotProduct, conjTranspose_apply, copyMatrix, tensorVec, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x, Finset.sum_eq_single x]
  · simp
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; apply Finset.sum_eq_zero; intro c _; simp [hb]
  · simp

/-- The Frobenius identity of COPY with the native cap, in coordinates. -/
theorem copy_cap_matrix :
    ofEquiv (Equiv.prodUnique (Fin n) Unit) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ evM (Equiv.refl (Fin n))) *
        (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ
            (1 : Matrix (Fin n) (Fin n) ℂ))) *
        (copyMatrix (Fin n) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = (copyMatrix (Fin n))ᴴ := by
  rw [one_kronecker_one, one_kronecker_one, one_kronecker_one, Matrix.mul_one, Matrix.mul_one]
  ext i ⟨j, k⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, ofEquiv_apply, Matrix.conjTranspose_apply,
    copyMatrix, evM, Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodUnique_apply,
    Equiv.prodAssoc_apply, Equiv.refl_apply, Matrix.of_apply, Prod.mk.injEq]
  by_cases hij : i = j <;> by_cases hjk : j = k <;>
    simp [hij, hjk, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] <;> grind

/-- The vacuum reading of the strand is `P_0 / √d`. -/
theorem vacReader_matrix :
    codeReader C * (basisPoint (codeIso C) C.vac ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (ofEquiv (Equiv.uniqueProd (Fin n) Unit).symm * (1 : Matrix (Fin n) (Fin n) ℂ)) =
      ((Real.sqrt C.d : ℝ) : ℂ)⁻¹ • C.P C.vac := by
  ext x w
  rw [Matrix.mul_one, mul_apply_col, Matrix.smul_apply]
  have e1 : ofEquiv (Equiv.uniqueProd (Fin n) Unit).symm *ᵥ Pi.single w (1 : ℂ) =
      tensorVec (Pi.single () 1) (Pi.single w 1) := by
    rw [ofEquiv_mulVec']
    funext ⟨u, v⟩
    simp [tensorVec, Pi.single_apply]
  have e2 : basisPoint (codeIso C) C.vac *ᵥ Pi.single () (1 : ℂ) = fun p => codeIso C p C.vac := by
    funext p
    simp [mulVec, dotProduct, basisPoint_apply, vacVec]
  rw [← mulVec_mulVec, e1, kron_mulVec_tensorVec', e2, one_mulVec, codeReader_basis_mulVec,
    Pi.smul_apply, smul_eq_mul]
  simp [mulVec, dotProduct, Pi.single_apply]

/-- A transpose-symmetric map slides across the native cup. -/
theorem cup_slide_symm (M : Matrix (Fin n) (Fin n) ℂ) (hM : Mᵀ = M) :
    (M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * coevM (Equiv.refl (Fin n)) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ M) * coevM (Equiv.refl (Fin n)) := by
  ext ⟨i, j⟩ u
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, coevM, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.refl_apply]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite]
  have := congrFun (congrFun hM i) j
  rw [Matrix.transpose_apply] at this
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true, mul_one]
  exact this.symm

/-- **The vacuum projector is real symmetric** (for Lemma 17.16), for flat atoms. -/
theorem vac_transpose (h : C.FlatInput) : (C.P C.vac)ᵀ = C.P C.vac := by
  have hs : (C.s : ℂ) ≠ 0 := by exact_mod_cast C.s_pos.ne'
  have real : ∀ x y, star (C.P C.vac x y) = C.P C.vac x y := by
    intro x y
    have e := congrFun (congrFun (C.vacuum_schur h C.vac) x) y
    simp only [Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul] at e
    have : C.P C.vac x y * (C.P C.vac x y - 1 / C.s) = 0 := by rw [mul_sub, e]; ring
    rcases mul_eq_zero.mp this with h0 | h1
    · rw [h0, star_zero]
    · rw [sub_eq_zero.mp h1]
      simp
  ext x y
  rw [Matrix.transpose_apply]
  have := congrFun (congrFun (C.herm C.vac) x) y
  rw [Matrix.conjTranspose_apply] at this
  rw [← this, real]

/-- The code projection fixes the columns of the code isometry. -/
theorem codePK_col (a : C.A) : codePK C *ᵥ (fun p => codeIso C p a) = fun p => codeIso C p a := by
  rw [codeIso_col_eq, codePK, ← mulVec_mulVec, codeIso_adj_mulVec]

/-- The inverse associator reassociates tensors of vectors. -/
theorem assoc_inv_mulVec_tensorVec {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (x : α → ℂ) (y : β → ℂ) (w : γ → ℂ) :
    ofEquiv (Equiv.prodAssoc α β γ).symm *ᵥ tensorVec x (tensorVec y w) =
      tensorVec (tensorVec x y) w := by
  rw [ofEquiv_mulVec']
  funext ⟨⟨i, j⟩, k⟩
  simp [tensorVec, mul_assoc]

/-- The associator reassociates tensors of vectors. -/
theorem assoc_mulVec_tensorVec {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (x : α → ℂ) (y : β → ℂ) (w : γ → ℂ) :
    ofEquiv (Equiv.prodAssoc α β γ) *ᵥ tensorVec (tensorVec x y) w =
      tensorVec x (tensorVec y w) := by
  rw [ofEquiv_mulVec']
  funext ⟨i, ⟨j, k⟩⟩
  simp [tensorVec, mul_assoc]

/-- The code projection tensored with `B` is unchanged by composing with the code projection
    tensored with the identity on the right. -/
theorem kron_support_code {X Y : Type} [Fintype Y] [DecidableEq Y] (B : Matrix X Y ℂ) :
    (codePK C ⊗ₖ B) * (codePK C ⊗ₖ (1 : Matrix Y Y ℂ)) = codePK C ⊗ₖ B := by
  rw [← mul_kronecker_mul, (codePK_proj C).idempotent, Matrix.mul_one]

/-- **The vacuum row of the atoms** (for Lemma 17.16), in coordinates. -/
theorem vacRow_matrix (h : C.FlatInput) :
    (copyMatrix (Fin n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ C.P C.vac) *
        (codeReader C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)).symm *
          (codePK C ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))) *
        (codePK C ⊗ₖ copyMatrix (Fin n)) = ((C.s : ℂ))⁻¹ • codeReader C := by
  apply eq_of_code_columns C
  · rw [Matrix.mul_assoc, kron_support_code]
  · rw [Matrix.smul_mul, codeReader_support]
  · intro a w
    rw [Matrix.smul_mulVec, codeReader_basis_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, kron_mulVec_tensorVec', codePK_col,
      copy_mulVec_single, kron_mulVec_tensorVec', codePK_col, one_kronecker_one, one_mulVec,
      assoc_inv_mulVec_tensorVec, kron_mulVec_tensorVec', codeReader_basis_mulVec, one_mulVec,
      kron_mulVec_tensorVec', one_mulVec, copy_adjoint_mulVec_tensorVec]
    have schur := C.vacuum_schur h a
    funext x
    have e := congrFun (congrFun schur x) w
    simp only [Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul] at e
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    linear_combination ((Real.sqrt C.d : ℝ) : ℂ)⁻¹ * e

/-- Two maps supported on the code on the right agree when they agree on the basis columns. -/
theorem eq_of_code_columns_right {X : Type} (A B : Matrix X (Fin n × (Fin n × Fin n)) ℂ)
    (hA : A * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C) = A)
    (hB : B * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C) = B)
    (h : ∀ (a : C.A) (w : Fin n), A *ᵥ tensorVec (Pi.single w 1) (fun p => codeIso C p a) =
      B *ᵥ tensorVec (Pi.single w 1) (fun p => codeIso C p a)) : A = B := by
  have split : (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C =
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codeIso C) : Matrix (Fin n × (Fin n × Fin n)) (Fin n × C.A) ℂ) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (codeIso C)ᴴ) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]; rfl
  have cols : A * (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codeIso C) :
      Matrix (Fin n × (Fin n × Fin n)) (Fin n × C.A) ℂ) =
      B * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codeIso C) := by
    ext x ⟨w, a⟩
    rw [mul_apply_col, mul_apply_col, ← tensorVec_single, kron_mulVec_tensorVec', one_mulVec,
      ← codeIso_col_eq, h]
  rw [← hA, ← hB, split, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cols]

/-- The inverse right unitor tensors a vector with the unit. -/
theorem prodUnique_symm_mulVec {X : Type} [Fintype X] [DecidableEq X] (v : X → ℂ) :
    ofEquiv (Equiv.prodUnique X Unit).symm *ᵥ v = tensorVec v (Pi.single () 1) := by
  rw [ofEquiv_mulVec']
  funext ⟨x, u⟩
  simp [tensorVec, Pi.single_apply]

/-- The left unitor sends the tensor of a unit vector `u` with `v` to `u () • v`. -/
theorem uniqueProd_mulVec {X : Type} [Fintype X] [DecidableEq X] (u : Unit → ℂ) (v : X → ℂ) :
    ofEquiv (Equiv.uniqueProd X Unit) *ᵥ tensorVec u v = u () • v := by
  rw [ofEquiv_mulVec']
  funext x
  simp [tensorVec]

/-- The right unitor sends the tensor of `v` with a unit vector `u` to `u () • v`. -/
theorem prodUnique_mulVec {X : Type} [Fintype X] [DecidableEq X] (v : X → ℂ) (u : Unit → ℂ) :
    ofEquiv (Equiv.prodUnique X Unit) *ᵥ tensorVec v u = u () • v := by
  rw [ofEquiv_mulVec']
  funext x
  simp [tensorVec, mul_comm]

/-- The coevaluation column is the sum of the tensor squares of the basis vectors. -/
theorem coevM_refl_col :
    coevM (Equiv.refl (Fin n)) *ᵥ Pi.single () (1 : ℂ) =
      ∑ y, tensorVec (Pi.single y (1 : ℂ)) (Pi.single y 1) := by
  funext ⟨i, j⟩
  simp only [mulVec, dotProduct, coevM, Matrix.of_apply, Equiv.refl_apply, Finset.sum_apply,
    tensorVec, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.univ_unique,
    Finset.sum_singleton, ite_true]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  by_cases h : i = j
  · simp [h]
  · have h' : ¬ j = i := fun e => h e.symm
    simp [h, h']

/-- The evaluation pairs two vectors. -/
theorem evM_refl_mulVec (u v : Fin n → ℂ) :
    evM (Equiv.refl (Fin n)) *ᵥ tensorVec u v = fun _ => ∑ i, u i * v i := by
  funext t
  simp only [mulVec, dotProduct, evM, Matrix.of_apply, Equiv.refl_apply, tensorVec,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb, Ne.symm hb]) (by simp)]
  simp

/-- The tensor of vectors is additive over finite sums in its right factor. -/
theorem tensorVec_sum_right {X Y ι : Type} (s : Finset ι) (u : X → ℂ) (f : ι → Y → ℂ) :
    tensorVec u (∑ i ∈ s, f i) = ∑ i ∈ s, tensorVec u (f i) := by
  funext p; simp [tensorVec, Finset.sum_apply, Finset.mul_sum]

/-- The tensor of vectors is homogeneous in its right factor. -/
theorem tensorVec_smul_right' {X Y : Type} (c : ℂ) (u : X → ℂ) (v : Y → ℂ) :
    tensorVec u (c • v) = c • tensorVec u v := by
  funext p; simp [tensorVec, mul_left_comm]

/-- The matrix of the bent reader of the atoms. -/
def bentMat : Matrix (Fin n) (Fin n × (Fin n × Fin n)) ℂ :=
    (ofEquiv (Equiv.uniqueProd (Fin n) Unit) *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (evM (Equiv.refl (Fin n)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)).symm *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
          (1 : Matrix (Fin n) (Fin n) ℂ)))) *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (codeReader C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)).symm *
          (codePK C ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))))) *
      (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n × Fin n)) *
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C) ⊗ₖ
          ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))) *
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C) ⊗ₖ coevM (Equiv.refl (Fin n))) *
      (ofEquiv (Equiv.prodUnique (Fin n × (Fin n × Fin n)) Unit).symm *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C)))

/-- The bent reader of the atoms reads the transposed atom: `B(v ⊗ e_a) = d^(-1/2) P_a^t v`. -/
theorem bentReader_col (a : C.A) (w : Fin n) :
    bentMat C *ᵥ
      tensorVec (Pi.single w 1) (fun p => codeIso C p a) =
    ((Real.sqrt C.d : ℝ) : ℂ)⁻¹ • fun y => C.P a w y := by
  unfold bentMat
  simp only [one_kronecker_one, Matrix.mul_one, ← mulVec_mulVec, kron_mulVec_tensorVec', one_mulVec,
    codePK_col, prodUnique_symm_mulVec, coevM_refl_col, tensorVec_sum_right, mulVec_sum,
    assoc_mulVec_tensorVec, assoc_inv_mulVec_tensorVec, codeReader_basis_mulVec, evM_refl_mulVec,
    tensorVec_smul_left]
  simp only [tensorVec_smul_right', mulVec_smul, assoc_inv_mulVec_tensorVec, kron_mulVec_tensorVec',
    one_mulVec, evM_refl_mulVec, uniqueProd_mulVec, ← Finset.smul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  funext y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, one_mul,
    zero_mul]


/-- The adjoint basis unit absorbs the code projection. -/
theorem basisUnit_adj_codePK : (basisUnit (codeIso C))ᴴ * codePK C = (basisUnit (codeIso C))ᴴ := by
  rw [basisUnit, conjTranspose_mul, codePK, ← Matrix.mul_assoc, Matrix.mul_assoc _ (codeIso C)ᴴ,
    codeIso_isometry, Matrix.mul_one]

/-- **The bent row of the atoms** (Lemma 17.15, `μ (I ⊗ P_a^t) μ* = I / s`), in coordinates. -/
theorem bentRow_matrix (h : C.FlatInput) :
    (copyMatrix (Fin n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
      bentMat C) *
      (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)) *
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ codePK C)) *
      (copyMatrix (Fin n) ⊗ₖ codePK C) =
    (((Real.sqrt C.d : ℝ) : ℂ)⁻¹ * (C.s : ℂ)⁻¹) •
      (ofEquiv (Equiv.prodUnique (Fin n) Unit) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (basisUnit (codeIso C))ᴴ)) := by
  apply eq_of_code_columns_right C
  · rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, (codePK_proj C).idempotent]
  · rw [Matrix.smul_mul, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, basisUnit_adj_codePK]
  · intro a w
    simp only [Matrix.smul_mulVec, ← mulVec_mulVec, kron_mulVec_tensorVec', copy_mulVec_single,
      codePK_col, one_kronecker_one, one_mulVec, assoc_mulVec_tensorVec, bentReader_col C a w,
      copy_adjoint_mulVec_tensorVec, basisUnit_adj_basis, prodUnique_mulVec, one_smul]
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hx : x = w
    · subst hx
      rw [C.diag_eq h]
      simp
    · simp [hx]

end SymPlGH.Evaluation.Structural

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity
open scoped Matrix Kronecker

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))
    (braidRight : PassageNatural (structuralAlphabet D) n (fun ℓ' => structuralCross D () ℓ')
      ((structuralAlphabet D).read StructuralGen.four))
    (braidLeft : NaturalLeft (structuralAlphabet D) (structuralCross D)
      ((structuralAlphabet D).read StructuralGen.four) (.letter ()))
    (rays : CodeTransportRays D C) (coef : EndRailCoefficients D C)
    (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) (ft : Frames.DiagonalFiniteType (codeSelfR D C))
    (copy_mem : Frames.copyMatrix (Fin ((codeAlphabet D (codePK C)).dim ())) ∈
      (codeAlphabet D (codePK C)).homSpan (.letter ()) (.tensor (.letter ()) (.letter ())))

/-- The code of the atoms has the Frobenius reading. -/
theorem atom_frobeniusReading :
    FrobeniusReading (Φ := atomFamily D C braidRight braidLeft rays) copy_mem := by
  unfold FrobeniusReading
  apply TypedFamily.rread_injective
  simp only [TypedFamily.rread_comp, TypedFamily.rread_whiskerLeft, TypedFamily.rread_whiskerRight,
    TypedFamily.rread_associator_hom, rread_rightUnitor_hom, TypedFamily.rread_adjoint]
  simp only [TypedFamily.rread, Obj.read_comp, read_p_tensor, strand_read_one, unit_read_one,
    Obj.read_rightUnitor_hom, Obj.read_associator_hom]
  have h1 : Obj.read (strandCap (atomFamily D C braidRight braidLeft rays)).hom.f =
      evM (Equiv.refl (Fin n)) := rfl
  have h2 : Obj.read (strandCopy (atomFamily D C braidRight braidLeft rays) copy_mem).hom.f =
      Frames.copyMatrix (Fin n) := rfl
  rw [h1, h2]
  exact copy_cap_matrix

/-- For a flat input, the code of the atoms has the cup vacuum reading. -/
theorem atom_cupVacuumReading (h : C.FlatInput) :
    CupVacuumReading (Φ := atomFamily D C braidRight braidLeft rays)
      (Kin := atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) := by
  unfold CupVacuumReading vacuumReader
  apply TypedFamily.rread_injective
  simp only [TypedFamily.rread_comp, TypedFamily.rread_whiskerLeft, TypedFamily.rread_whiskerRight,
    TypedFamily.rread_leftUnitor_inv]
  simp only [TypedFamily.rread, Obj.read_comp, read_p_tensor, strand_read_one, unit_read_one,
    Obj.read_leftUnitor_inv, Obj.read_tensorHom]
  have h1 : Obj.read (readerRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f =
      codeReader C := rfl
  have h2 : Obj.read (pointRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f =
      basisPoint (Structural.codeIso C) C.vac := rfl
  have h3 : Obj.read (strandCup (atomFamily D C braidRight braidLeft rays)).hom.f =
      coevM (Equiv.refl (Fin n)) := rfl
  rw [h1, h2, h3]
  erw [vacReader_matrix]
  exact cup_slide_symm _ (by rw [Matrix.transpose_smul, vac_transpose C h])

/-- For a flat input, the code of the atoms has the vacuum row reading. -/
theorem atom_vacuumRowReading (h : C.FlatInput) :
    VacuumRowReading (Φ := atomFamily D C braidRight braidLeft rays)
      (Kin := atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) copy_mem C.d C.s := by
  unfold VacuumRowReading vacuumReader
  apply TypedFamily.rread_injective
  simp only [TypedFamily.rread_comp, TypedFamily.rread_whiskerLeft, TypedFamily.rread_whiskerRight,
    TypedFamily.rread_leftUnitor_inv, TypedFamily.rread_associator_inv, TypedFamily.rread_adjoint,
    TypedFamily.rread_smul]
  simp only [TypedFamily.rread, Obj.read_comp, read_p_tensor, strand_read_one, unit_read_one,
    Obj.read_leftUnitor_inv, Obj.read_associator_inv]
  have h1 : Obj.read (readerRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f =
      codeReader C := rfl
  have h2 : Obj.read (pointRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f =
      basisPoint (Structural.codeIso C) C.vac := rfl
  have h3 : Obj.read (strandCopy (atomFamily D C braidRight braidLeft rays) copy_mem).hom.f =
      Frames.copyMatrix (Fin n) := rfl
  have h4 : Obj.read (codeRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).obj.p = codePK C := rfl
  rw [h1, h2, h3, h4]
  erw [vacReader_matrix, smul_smul, mul_inv_cancel₀ (sqrt_d_ne_zero C), one_smul]
  exact vacRow_matrix C h

/-- For a flat input, the code of the atoms has the bent row reading. -/
theorem atom_bentRowReading (h : C.FlatInput) :
    BentRowReading (Φ := atomFamily D C braidRight braidLeft rays)
      (Kin := atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) copy_mem
      (((Real.sqrt C.d : ℝ) : ℂ)⁻¹ * (C.s : ℂ)⁻¹) := by
  unfold BentRowReading bentReaderOf
  apply TypedFamily.rread_injective
  simp only [TypedFamily.rread_comp, TypedFamily.rread_whiskerLeft, TypedFamily.rread_whiskerRight,
    TypedFamily.rread_leftUnitor_inv, TypedFamily.rread_leftUnitor_hom, TypedFamily.rread_associator_inv,
    TypedFamily.rread_associator_hom, TypedFamily.rread_adjoint, TypedFamily.rread_smul,
    rread_rightUnitor_hom, rread_rightUnitor_inv]
  simp only [TypedFamily.rread, Obj.read_comp, read_p_tensor, strand_read_one, unit_read_one,
    Obj.read_leftUnitor_inv, Obj.read_leftUnitor_hom, Obj.read_associator_inv, Obj.read_associator_hom,
    Obj.read_rightUnitor_hom, Obj.read_rightUnitor_inv]
  have h1 : Obj.read (readerRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f =
      codeReader C := rfl
  have h3 : Obj.read (strandCopy (atomFamily D C braidRight braidLeft rays) copy_mem).hom.f =
      Frames.copyMatrix (Fin n) := rfl
  have h4 : Obj.read (codeRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).obj.p = codePK C := rfl
  have h5 : Obj.read (unitRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f =
      basisUnit (Structural.codeIso C) := rfl
  have h6 : Obj.read (strandCup (atomFamily D C braidRight braidLeft rays)).hom.f =
      coevM (Equiv.refl (Fin n)) := rfl
  have h7 : Obj.read (strandCap (atomFamily D C braidRight braidLeft rays)).hom.f =
      evM (Equiv.refl (Fin n)) := rfl
  erw [h1, h3, h4, h5]
  exact bentRow_matrix C h

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
