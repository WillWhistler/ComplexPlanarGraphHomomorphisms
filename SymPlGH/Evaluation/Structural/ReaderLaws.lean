module

public import SymPlGH.Evaluation.Structural.CodeDiagonal
public import SymPlGH.Evaluation.Structural.FlatAtoms

/-!
# The reader is an action of the code

See Lemma 17.6 and Theorem 13.16. The normalized reader `ρ̂ = √d ρ` reads the basis vector
`e_a = vec P_a / √d` as the atom: `ρ̂(e_a ⊗ v) = P_a v` (`readerHat_basis`). Hence it is an action
of the code: `ρ̂(μ_K ⊗ 1) = ρ̂(1 ⊗ ρ̂)` and `ρ̂(η_K ⊗ v) = v`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Structural

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames Matrix
open scoped Matrix Kronecker

variable {n : ℕ} (C : CodeAtoms (Fin n))

/-- The normalized reader `ρ̂ = √d ρ`. -/
def readerHat : Matrix (Fin n) ((Fin n × Fin n) × Fin n) ℂ := (Real.sqrt C.d : ℂ) • codeReader C

/-- The full reader applied to `k ⊗ v` has entry `∑ y, k (x, y) * v y` at `x`. -/
theorem readerFull_mulVec (k : Fin n × Fin n → ℂ) (v : Fin n → ℂ) (x : Fin n) :
    (readerFull *ᵥ tensorVec k v) x = ∑ y, k (x, y) * v y := by
  simp only [mulVec, dotProduct, readerFull, Matrix.of_apply, tensorVec, Fintype.sum_prod_type,
    ite_mul, one_mul, zero_mul, ite_and]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb, Ne.symm hb]) (by simp)]
  simp

/-- **The reader on the basis** (Theorem 13.16): `ρ̂(e_a ⊗ v) = P_a v`. -/
theorem readerHat_basis (a : C.A) (v : Fin n → ℂ) :
    readerHat C *ᵥ tensorVec (fun p => codeIso C p a) v = C.P a *ᵥ v := by
  have hd := sqrt_d_ne_zero C
  have PK : codePK C *ᵥ (fun p => codeIso C p a) = fun p => codeIso C p a := by
    have : (fun p => codeIso C p a) = codeIso C *ᵥ Pi.single a 1 := by
      funext p; simp [mulVec, dotProduct, Pi.single_apply]
    rw [this, codePK, ← mulVec_mulVec, mulVec_mulVec (M := (codeIso C)ᴴ) (N := codeIso C),
      codeIso_isometry, one_mulVec]
  have expand : readerHat C *ᵥ tensorVec (fun p => codeIso C p a) v =
      (Real.sqrt C.d : ℂ) • (readerFull *ᵥ tensorVec (fun p => codeIso C p a) v) := by
    rw [readerHat, smul_mulVec, codeReader, ← mulVec_mulVec, kron_mulVec_tensorVec', PK,
      one_mulVec]
  rw [expand]
  funext x
  rw [Pi.smul_apply, readerFull_mulVec, smul_eq_mul, Finset.mul_sum]
  simp only [mulVec, dotProduct, codeIso]
  exact Finset.sum_congr rfl fun y _ => by field_simp

/-- The column of the code isometry at `a` is the code isometry applied to the basis vector at `a`. -/
theorem codeIso_col_eq (a : C.A) :
    (fun p => codeIso C p a) = codeIso C *ᵥ Pi.single a 1 := by
  funext p; simp [mulVec, dotProduct, Pi.single_apply]

/-- **The unit acts trivially**: `ρ̂(η_K ⊗ v) = v`, `η_K = ∑_a e_a`. -/
theorem readerHat_unit (v : Fin n → ℂ) :
    readerHat C *ᵥ tensorVec (codeIso C *ᵥ fun _ => (1 : ℂ)) v = v := by
  have e : (codeIso C *ᵥ fun _ => (1 : ℂ)) = ∑ a, (fun p => codeIso C p a) := by
    funext p; simp [mulVec, dotProduct, Finset.sum_apply]
  have lin : ∀ (s : Finset C.A) (f : C.A → Fin n × Fin n → ℂ),
      tensorVec (∑ a ∈ s, f a) v = ∑ a ∈ s, tensorVec (f a) v := by
    intro s f; funext p; simp [tensorVec, Finset.sum_apply, Finset.sum_mul]
  rw [e, lin, mulVec_sum]
  simp_rw [readerHat_basis, ← sum_mulVec, C.total, one_mulVec]

/-- The column `c` of `M * N` is `M` applied to `N` applied to the basis vector at `c`. -/
theorem mul_apply_col {α β γ : Type} [Fintype β] [Fintype γ] [DecidableEq γ]
    (M : Matrix α β ℂ) (N : Matrix β γ ℂ) (x : α) (c : γ) :
    (M * N) x c = (M *ᵥ (N *ᵥ Pi.single c 1)) x := by
  rw [mulVec_mulVec]; simp [mulVec, dotProduct, Pi.single_apply]

/-- **The reader is an action of the code** (Theorem 13.16): `ρ(μ_K ⊗ 1) = √d ρ(1 ⊗ ρ) α (P_K ⊗ P_K ⊗ 1)`. -/
theorem codeReader_action :
    codeReader C * (basisMul (codeIso C) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      ((Real.sqrt C.d : ℝ) : ℂ) • (codeReader C * (codePK C ⊗ₖ codeReader C) *
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n)) *
          ((codePK C ⊗ₖ codePK C) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))) := by
  have hd := sqrt_d_ne_zero C
  set U := codeIso C
  have splitL : basisMul U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) =
      ((U * (copyMatrix C.A)ᴴ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        ((Uᴴ ⊗ₖ Uᴴ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, basisMul]
  have splitR : (codePK C ⊗ₖ codePK C) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) =
      ((U ⊗ₖ U) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        ((Uᴴ ⊗ₖ Uᴴ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]; rfl
  rw [splitL, splitR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.smul_mul]
  congr 1
  have hR : ∀ (c : C.A) (w : Fin n → ℂ), codeReader C *ᵥ tensorVec (fun p => U p c) w =
      ((Real.sqrt C.d : ℝ) : ℂ)⁻¹ • (C.P c *ᵥ w) := by
    intro c w
    rw [← readerHat_basis, readerHat, smul_mulVec, inv_smul_smul₀ hd]
  have PK : ∀ c : C.A, codePK C *ᵥ (fun p => U p c) = fun p => U p c := by
    intro c
    rw [codeIso_col_eq, codePK, ← mulVec_mulVec, mulVec_mulVec (M := (codeIso C)ᴴ) (N := codeIso C),
      codeIso_isometry, one_mulVec]
  have copyadj : ∀ a b : C.A, (copyMatrix C.A)ᴴ *ᵥ Pi.single (a, b) (1 : ℂ) =
      if a = b then Pi.single a 1 else 0 := by
    intro a b
    split_ifs with h
    · subst h; exact copyMatrix_conjTranspose_mulVec_single a
    · funext x
      simp only [mulVec, dotProduct, conjTranspose_apply, copyMatrix, Pi.single_apply,
        Pi.zero_apply, apply_ite star, star_one, star_zero]
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hq : q = (a, b)
      · subst hq; simp only [ite_true, mul_one]
        exact ite_eq_right_iff.mpr fun h12 => absurd (h12.1.trans h12.2.symm) h
      · simp [hq]
  have assoc : ∀ (u v : Fin n × Fin n → ℂ) (w : Fin n → ℂ),
      ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n)) *ᵥ
        tensorVec (tensorVec u v) w = tensorVec u (tensorVec v w) := by
    intro u v w
    rw [ofEquiv_mulVec']
    funext ⟨x, y, z⟩
    simp [tensorVec, mul_assoc]
  have sc : ∀ (u : Fin n × Fin n → ℂ) (w : Fin n → ℂ) (t : ℂ),
      tensorVec u (t • w) = t • tensorVec u w := by
    intro u w t; funext p; simp [tensorVec]; ring
  have zero : ∀ w : Fin n → ℂ, tensorVec (0 : Fin n × Fin n → ℂ) w = 0 := by
    intro w; funext p; simp [tensorVec]
  have hcol : ∀ c : C.A, U *ᵥ Pi.single c 1 = fun p => U p c := fun c => (codeIso_col_eq C c).symm
  ext x ⟨⟨a, b⟩, v⟩
  rw [mul_apply_col, Matrix.smul_apply, mul_apply_col, ← tensorVec_single,
    kron_mulVec_tensorVec', kron_mulVec_tensorVec', ← tensorVec_single, kron_mulVec_tensorVec',
    one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, assoc, tensorVec_single, copyadj,
    ← mulVec_mulVec, kron_mulVec_tensorVec', hcol, hcol, PK, hR b, sc, mulVec_smul, hR a, smul_smul,
    mulVec_mulVec, C.atom_mul]
  split_ifs with h
  · subst h
    rw [hcol, hR]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  · simp [zero]

/-- **The adjoint reader** (Theorem 13.16): `ρ† v = Σ_b e_b ⊗ d^(-1/2) P_b v`. -/
theorem codeReader_adjoint_mulVec (v : Fin n → ℂ) :
    (codeReader C)ᴴ *ᵥ v =
      ∑ b, tensorVec (fun p => codeIso C p b) (((Real.sqrt C.d : ℝ) : ℂ)⁻¹ • (C.P b *ᵥ v)) := by
  have hd := sqrt_d_ne_zero C
  funext ⟨p, z⟩
  have entry : ∀ x, codeReader C x (p, z) = codePK C (x, z) p := by
    intro x
    simp only [codeReader, readerFull, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Matrix.one_apply, ite_and, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul]
    simp
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, entry, Finset.sum_apply,
    tensorVec, Pi.smul_apply, smul_eq_mul, codePK, Matrix.mul_apply, codeIso, star_sum, star_mul',
    star_div₀, Complex.star_def, Complex.conj_ofReal]
  have hP : ∀ b x, (starRingEnd ℂ) (C.P b x z) = C.P b z x := by
    intro b x
    have := congrFun (congrFun (C.herm b) z) x
    simpa [Matrix.conjTranspose_apply] using this
  simp only [Finset.sum_mul, hP, Complex.conj_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp

/-- The basis multiplication of the code vectors at `a` and `b` is the code vector at `a` when `a =
    b`, and `0` otherwise. -/
theorem basisMul_basis (a b : C.A) :
    basisMul (codeIso C) *ᵥ tensorVec (fun p => codeIso C p a) (fun p => codeIso C p b) =
      if a = b then (fun p => codeIso C p a) else 0 := by
  have copyadj : (copyMatrix C.A)ᴴ *ᵥ Pi.single (a, b) (1 : ℂ) =
      if a = b then Pi.single a 1 else 0 := by
    split_ifs with h
    · subst h; exact copyMatrix_conjTranspose_mulVec_single a
    · funext x
      simp only [mulVec, dotProduct, conjTranspose_apply, copyMatrix, Pi.single_apply,
        Pi.zero_apply, apply_ite star, star_one, star_zero]
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hq : q = (a, b)
      · subst hq; simp only [ite_true, mul_one]
        exact ite_eq_right_iff.mpr fun h12 => absurd (h12.1.trans h12.2.symm) h
      · simp [hq]
  rw [codeIso_col_eq, codeIso_col_eq, basisMul, ← mulVec_mulVec, ← mulVec_mulVec,
    kron_mulVec_tensorVec', codeIso_adj_mulVec, codeIso_adj_mulVec, tensorVec_single, copyadj]
  split_ifs <;> simp

/-- The adjoint basis unit sends each code vector to `1`. -/
theorem basisUnit_adj_basis (a : C.A) :
    (basisUnit (codeIso C))ᴴ *ᵥ (fun p => codeIso C p a) = fun _ => 1 := by
  rw [codeIso_col_eq, basisUnit, conjTranspose_mul, ← mulVec_mulVec, codeIso_adj_mulVec]
  funext u
  simp [mulVec, dotProduct, Pi.single_apply]

/-- The Frobenius form reads two basis vectors orthonormally. -/
theorem cap_chain (a b : C.A) (u : Fin n → ℂ) :
    OrderedCoordinateMatrix.ofEquiv (Equiv.uniqueProd (Fin n) Unit) *ᵥ
      ((((basisUnit (codeIso C))ᴴ * basisMul (codeIso C)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n)).symm *ᵥ
          ((codePK C ⊗ₖ (codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *ᵥ
            tensorVec (fun p => codeIso C p a) (tensorVec (fun p => codeIso C p b) u)))) =
      if a = b then u else 0 := by
  have PK : ∀ c : C.A, codePK C *ᵥ (fun p => codeIso C p c) = fun p => codeIso C p c := by
    intro c
    rw [codeIso_col_eq, codePK, ← mulVec_mulVec, mulVec_mulVec (M := (codeIso C)ᴴ) (N := codeIso C),
      codeIso_isometry, one_mulVec]
  have assoc : ∀ (x y : Fin n × Fin n → ℂ) (w : Fin n → ℂ),
      ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n)).symm *ᵥ
        tensorVec x (tensorVec y w) = tensorVec (tensorVec x y) w := by
    intro x y w
    rw [ofEquiv_mulVec']
    funext ⟨⟨i, j⟩, k⟩
    simp [tensorVec, mul_assoc]
  rw [kron_mulVec_tensorVec', kron_mulVec_tensorVec', PK, PK, one_mulVec, assoc,
    kron_mulVec_tensorVec', one_mulVec, ← mulVec_mulVec, basisMul_basis, ofEquiv_mulVec']
  split_ifs with h
  · subst h
    rw [basisUnit_adj_basis]
    funext x
    simp [tensorVec, Equiv.uniqueProd]
  · funext x
    simp [tensorVec, Equiv.uniqueProd]

/-- **The reader is the bend of its adjoint** by the Frobenius form `η_K† μ_K` of the code
Theorem 13.16. -/
theorem codeReader_cap :
    OrderedCoordinateMatrix.ofEquiv (Equiv.uniqueProd (Fin n) Unit) *
        (((basisUnit (codeIso C))ᴴ * basisMul (codeIso C)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n)).symm *
          (codePK C ⊗ₖ (codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))) *
        (codePK C ⊗ₖ (codeReader C)ᴴ) = codeReader C := by
  have hd := sqrt_d_ne_zero C
  set U := codeIso C
  have e1 : codePK C ⊗ₖ (codeReader C)ᴴ =
      ((U ⊗ₖ (codeReader C)ᴴ : Matrix ((Fin n × Fin n) × ((Fin n × Fin n) × Fin n)) (C.A × Fin n) ℂ)) *
        (Uᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]; rfl
  have e2 : codeReader C = codeReader C *
      (((U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) : Matrix ((Fin n × Fin n) × Fin n) (C.A × Fin n) ℂ) *
        (Uᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
    change _ = readerFull * (codePK C ⊗ₖ 1) * (codePK C ⊗ₖ 1)
    rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, (codePK_proj C).1]
    rfl
  have hR : ∀ (c : C.A) (w : Fin n → ℂ), codeReader C *ᵥ tensorVec (fun p => U p c) w =
      ((Real.sqrt C.d : ℝ) : ℂ)⁻¹ • (C.P c *ᵥ w) := by
    intro c w
    rw [← readerHat_basis, readerHat, smul_mulVec, inv_smul_smul₀ hd]
  have hcol : ∀ c : C.A, U *ᵥ Pi.single c 1 = fun p => U p c := fun c => (codeIso_col_eq C c).symm
  set L := OrderedCoordinateMatrix.ofEquiv (Equiv.uniqueProd (Fin n) Unit) *
        (((basisUnit U)ᴴ * basisMul U) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n)).symm *
          (codePK C ⊗ₖ (codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))) with hL
  have key : L * ((U ⊗ₖ (codeReader C)ᴴ :
        Matrix ((Fin n × Fin n) × ((Fin n × Fin n) × Fin n)) (C.A × Fin n) ℂ)) =
      codeReader C * ((U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) :
        Matrix ((Fin n × Fin n) × Fin n) (C.A × Fin n) ℂ) := by
    ext x ⟨a, w⟩
    rw [mul_apply_col, mul_apply_col, ← tensorVec_single, kron_mulVec_tensorVec',
      kron_mulVec_tensorVec', hcol, one_mulVec, hR, codeReader_adjoint_mulVec]
    have tsum : ∀ (y : Fin n × Fin n → ℂ) (f : C.A → (Fin n × Fin n) × Fin n → ℂ),
        tensorVec y (∑ b, f b) = ∑ b, tensorVec y (f b) := by
      intro y f; funext p; simp [tensorVec, Finset.sum_apply, Finset.mul_sum]
    have chain : ∀ (b : C.A) (u : Fin n → ℂ),
        L *ᵥ tensorVec (fun p => U p a) (tensorVec (fun p => codeIso C p b) u) = if a = b then u else 0 := by
      intro b u
      rw [hL, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      exact cap_chain C a b u
    rw [tsum, mulVec_sum]
    simp_rw [chain]
    rw [Finset.sum_ite_eq]
    simp
  calc L * (codePK C ⊗ₖ (codeReader C)ᴴ)
      = L * (((U ⊗ₖ (codeReader C)ᴴ :
          Matrix ((Fin n × Fin n) × ((Fin n × Fin n) × Fin n)) (C.A × Fin n) ℂ)) *
        (Uᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) := by rw [e1]
    _ = (codeReader C * ((U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) :
          Matrix ((Fin n × Fin n) × Fin n) (C.A × Fin n) ℂ)) *
        (Uᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by rw [← Matrix.mul_assoc, key]
    _ = codeReader C := by rw [Matrix.mul_assoc, ← e2]

/-- **The closure of the reader** (Lemma 17.15): `tr ρ(x ⊗ ·) = √d η_K†(x)` on the code. -/
theorem codeReader_closure :
    (coevM (Equiv.refl (Fin n)))ᴴ * (codeReader C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)).symm *
        (codePK C ⊗ₖ coevM (Equiv.refl (Fin n))) =
      ((Real.sqrt C.d : ℝ) : ℂ) • (ofEquiv (Equiv.uniqueProd Unit Unit) *
        ((basisUnit (codeIso C))ᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ))) := by
  have hd := sqrt_d_ne_zero C
  set cup := coevM (Equiv.refl (Fin n))
  have hR : ∀ (c : C.A) (w : Fin n → ℂ),
      codeReader C *ᵥ tensorVec ((codeIso C) *ᵥ Pi.single c 1) w =
      ((Real.sqrt C.d : ℝ) : ℂ)⁻¹ • (C.P c *ᵥ w) := by
    intro c w
    rw [← codeIso_col_eq, ← readerHat_basis, readerHat, smul_mulVec, inv_smul_smul₀ hd]
  have hcol : ∀ c : C.A, (codeIso C) *ᵥ Pi.single c 1 = fun p => (codeIso C) p c := fun c => (codeIso_col_eq C c).symm
  have e1 : codePK C ⊗ₖ cup =
      (((codeIso C) ⊗ₖ cup : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) (C.A × Unit) ℂ)) *
        ((codeIso C)ᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]; rfl
  have hU : (basisUnit (codeIso C))ᴴ * codePK C = (basisUnit (codeIso C))ᴴ := by
    rw [basisUnit, conjTranspose_mul, codePK, ← Matrix.mul_assoc, Matrix.mul_assoc _ (codeIso C)ᴴ (codeIso C),
      codeIso_isometry, Matrix.mul_one]
  have e2 : (basisUnit (codeIso C))ᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ) =
      (((basisUnit (codeIso C))ᴴ * (codeIso C)) ⊗ₖ (1 : Matrix Unit Unit ℂ) : Matrix (Unit × Unit) (C.A × Unit) ℂ) *
        ((codeIso C)ᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
    change _ = ((basisUnit (codeIso C))ᴴ * codePK C) ⊗ₖ _
    rw [hU]
  set L := (coevM (Equiv.refl (Fin n)))ᴴ * (codeReader C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)).symm with hL
  have key : L * (((codeIso C) ⊗ₖ cup : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) (C.A × Unit) ℂ)) =
      ((Real.sqrt C.d : ℝ) : ℂ) • (ofEquiv (Equiv.uniqueProd Unit Unit) *
        (((basisUnit (codeIso C))ᴴ * (codeIso C)) ⊗ₖ (1 : Matrix Unit Unit ℂ) : Matrix (Unit × Unit) (C.A × Unit) ℂ)) := by
    ext x ⟨a, u⟩
    have hη : ((basisUnit (codeIso C))ᴴ * (codeIso C)) *ᵥ Pi.single a 1 = fun _ => 1 := by
      rw [← mulVec_mulVec, hcol]; exact basisUnit_adj_basis C a
    rw [mul_apply_col, Matrix.smul_apply, mul_apply_col, ← tensorVec_single,
      kron_mulVec_tensorVec', kron_mulVec_tensorVec', hη, ofEquiv_mulVec', hL,
      ← mulVec_mulVec, ← mulVec_mulVec]
    have split : ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)).symm *ᵥ
        tensorVec ((codeIso C) *ᵥ Pi.single a 1) (cup *ᵥ Pi.single u 1) =
        ∑ y, tensorVec (tensorVec ((codeIso C) *ᵥ Pi.single a 1) (Pi.single y 1)) (Pi.single y 1) := by
      rw [ofEquiv_mulVec']
      funext ⟨⟨p, y⟩, z⟩
      simp [tensorVec, Finset.sum_apply, Pi.single_apply, cup, coevM, mulVec, dotProduct, Function.swap]
    have capv : ∀ (w : Fin n → ℂ) (y : Fin n),
        cupᴴ *ᵥ tensorVec w (Pi.single y 1) = fun _ => w y := by
      intro w y
      funext t
      simp [mulVec, dotProduct, cup, coevM, tensorVec, Pi.single_apply, Fintype.sum_prod_type,
        apply_ite (starRingEnd ℂ), ite_mul]
      rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
      simp
    have step : ∀ y : Fin n, (codeReader C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ
        tensorVec (tensorVec ((codeIso C) *ᵥ Pi.single a 1) (Pi.single y 1)) (Pi.single y 1) =
        tensorVec (((Real.sqrt C.d : ℝ) : ℂ)⁻¹ • (C.P a *ᵥ Pi.single y 1)) (Pi.single y 1) := by
      intro y; rw [kron_mulVec_tensorVec', hR, one_mulVec]
    rw [split, mulVec_sum, Finset.sum_congr rfl fun y _ => step y, mulVec_sum,
      Finset.sum_congr rfl fun y _ => capv _ y]
    have tr : ∑ y, (((Real.sqrt C.d : ℝ) : ℂ)⁻¹ • (C.P a *ᵥ Pi.single y 1)) y =
        ((Real.sqrt C.d : ℝ) : ℂ)⁻¹ * C.d := by
      rw [← C.rank a, Matrix.trace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [mulVec, dotProduct, Pi.single_apply]
    simp only [Finset.sum_apply, tr]
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, tensorVec, mul_one]
    have hdd : ((C.d : ℝ) : ℂ) = ((Real.sqrt C.d : ℝ) : ℂ) * ((Real.sqrt C.d : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [show ((C.d : ℂ)) = ((C.d : ℝ) : ℂ) by simp, hdd]
    field_simp
    rw [one_mulVec]
    simp [Pi.single_apply]
  calc _ = L * ((((codeIso C) ⊗ₖ cup : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) (C.A × Unit) ℂ)) *
        ((codeIso C)ᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ))) := by rw [e1]
    _ = _ := by rw [← Matrix.mul_assoc, key, e2, Matrix.smul_mul, Matrix.mul_assoc]

/-- `codeReader_closure` with the idempotents of the ranges in place. -/
theorem codeReader_closure' :
    (coevM (Equiv.refl (Fin n)))ᴴ * (codeReader C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)).symm *
          (codePK C ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))) *
        (codePK C ⊗ₖ coevM (Equiv.refl (Fin n))) =
      ((Real.sqrt C.d : ℝ) : ℂ) • (ofEquiv (Equiv.uniqueProd Unit Unit) *
        (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ) *
        ((basisUnit (codeIso C))ᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ))) := by
  have hP : (codePK C ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
      (codePK C ⊗ₖ coevM (Equiv.refl (Fin n)) :
        Matrix ((Fin n × Fin n) × (Fin n × Fin n)) ((Fin n × Fin n) × Unit) ℂ) =
      codePK C ⊗ₖ coevM (Equiv.refl (Fin n)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, (codePK_proj C).1]
  rw [Matrix.mul_one, Matrix.mul_assoc _ (ofEquiv _ * _), Matrix.mul_assoc (ofEquiv _), hP,
    ← Matrix.mul_assoc]
  exact codeReader_closure C

/-- **The exposed row of the reader** (for Lemma 17.16): `Δ† (ρ(x ⊗ ·) ⊗ 1) Δ = (√d s)⁻¹ η_K†(x) I` on the
code, for flat atoms (`P_a(x, x) = 1/s`). -/
theorem codeReader_exposed (h : C.FlatInput) :
    (copyMatrix (Fin n))ᴴ * (codeReader C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)).symm *
          (codePK C ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))) *
        (codePK C ⊗ₖ copyMatrix (Fin n)) =
      (((Real.sqrt C.d : ℝ) : ℂ)⁻¹ * (C.s : ℂ)⁻¹) • (ofEquiv (Equiv.uniqueProd (Fin n) Unit) *
        (1 : Matrix (Unit × Fin n) (Unit × Fin n) ℂ) *
        ((basisUnit (codeIso C))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) := by
  have hd := sqrt_d_ne_zero C
  have hR : ∀ (c : C.A) (w : Fin n → ℂ),
      codeReader C *ᵥ tensorVec ((codeIso C) *ᵥ Pi.single c 1) w =
      ((Real.sqrt C.d : ℝ) : ℂ)⁻¹ • (C.P c *ᵥ w) := by
    intro c w
    rw [← codeIso_col_eq, ← readerHat_basis, readerHat, smul_mulVec, inv_smul_smul₀ hd]
  have hP : (codePK C ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
      (codePK C ⊗ₖ copyMatrix (Fin n) :
        Matrix ((Fin n × Fin n) × (Fin n × Fin n)) ((Fin n × Fin n) × Fin n) ℂ) =
      codePK C ⊗ₖ copyMatrix (Fin n) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, (codePK_proj C).1]
  have e1 : codePK C ⊗ₖ copyMatrix (Fin n) =
      (((codeIso C) ⊗ₖ copyMatrix (Fin n) :
        Matrix ((Fin n × Fin n) × (Fin n × Fin n)) (C.A × Fin n) ℂ)) *
        ((codeIso C)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]; rfl
  have hU : (basisUnit (codeIso C))ᴴ * codePK C = (basisUnit (codeIso C))ᴴ := by
    rw [basisUnit, conjTranspose_mul, codePK, ← Matrix.mul_assoc, Matrix.mul_assoc _ (codeIso C)ᴴ,
      codeIso_isometry, Matrix.mul_one]
  have e2 : (basisUnit (codeIso C))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) =
      (((basisUnit (codeIso C))ᴴ * (codeIso C)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) :
        Matrix (Unit × Fin n) (C.A × Fin n) ℂ) *
        ((codeIso C)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
    change _ = ((basisUnit (codeIso C))ᴴ * codePK C) ⊗ₖ _
    rw [hU]
  set L := (copyMatrix (Fin n))ᴴ * (codeReader C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)).symm with hL
  have key : L * (((codeIso C) ⊗ₖ copyMatrix (Fin n) :
        Matrix ((Fin n × Fin n) × (Fin n × Fin n)) (C.A × Fin n) ℂ)) =
      (((Real.sqrt C.d : ℝ) : ℂ)⁻¹ * (C.s : ℂ)⁻¹) • (ofEquiv (Equiv.uniqueProd (Fin n) Unit) *
        (((basisUnit (codeIso C))ᴴ * (codeIso C)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) :
          Matrix (Unit × Fin n) (C.A × Fin n) ℂ)) := by
    ext t ⟨a, w⟩
    have hη : ((basisUnit (codeIso C))ᴴ * (codeIso C)) *ᵥ Pi.single a 1 = fun _ => 1 := by
      rw [← mulVec_mulVec, ← codeIso_col_eq]; exact basisUnit_adj_basis C a
    have assoc : ∀ (x : Fin n × Fin n → ℂ) (y w : Fin n → ℂ),
        ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)).symm *ᵥ
          tensorVec x (tensorVec y w) = tensorVec (tensorVec x y) w := by
      intro x y w
      rw [ofEquiv_mulVec']
      funext ⟨⟨i, j⟩, k⟩
      simp [tensorVec, mul_assoc]
    have cap : ∀ (x : Fin n → ℂ), (copyMatrix (Fin n))ᴴ *ᵥ tensorVec x (Pi.single w 1) =
        fun r => x r * (Pi.single w (1 : ℂ) : Fin n → ℂ) r := by
      intro x
      funext r
      simp only [mulVec, dotProduct, conjTranspose_apply, copyMatrix, tensorVec,
        Fintype.sum_prod_type, apply_ite star, star_one, star_zero, ite_and]
      rw [Finset.sum_eq_single r (fun b _ hb => by simp [hb]) (by simp)]
      rw [Finset.sum_eq_single r (fun b _ hb => by simp [hb]) (by simp)]
      simp
    rw [mul_apply_col, Matrix.smul_apply, mul_apply_col, ← tensorVec_single,
      kron_mulVec_tensorVec', kron_mulVec_tensorVec', hη, ofEquiv_mulVec', hL,
      ← mulVec_mulVec, ← mulVec_mulVec, copyMatrix_mulVec_single, ← tensorVec_single, assoc,
      kron_mulVec_tensorVec', hR, one_mulVec, cap]
    by_cases hw : t = w
    · subst hw
      have hdiag := C.diag_eq h a t
      simp [mulVec, dotProduct, Pi.single_apply, tensorVec, hdiag, Equiv.uniqueProd]
    · simp [Pi.single_apply, hw, tensorVec, Equiv.uniqueProd]
  rw [Matrix.mul_one, Matrix.mul_assoc _ (ofEquiv _ * _), Matrix.mul_assoc (ofEquiv _), hP,
    ← Matrix.mul_assoc]
  calc L * (codePK C ⊗ₖ copyMatrix (Fin n))
      = L * ((((codeIso C) ⊗ₖ copyMatrix (Fin n) :
          Matrix ((Fin n × Fin n) × (Fin n × Fin n)) (C.A × Fin n) ℂ)) *
        ((codeIso C)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) := by rw [e1]
    _ = _ := by rw [← Matrix.mul_assoc, key, e2, Matrix.smul_mul, Matrix.mul_assoc]

end SymPlGH.Evaluation.Structural
