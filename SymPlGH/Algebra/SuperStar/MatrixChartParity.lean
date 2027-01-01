module

public import SymPlGH.Algebra.SuperStar.MatrixChart

/-!
# The parities of a matrix chart are fixed by the trace of the parity

Section 15 (`H_Y = End(S_Y)`), Section 15.

For a matrix chart of `A` with parities `par` of `ℂ^s` (`MatrixChart`), the parity of `A` is the
conjugation by `Γ = diag((-1)^{par})`, so its trace is `(Σ_i (-1)^{par i})²` (`MatrixChart.trace_γ`), the
square of the superdimension of the spin space. Permuting the basis of `ℂ^s` (`MatrixChart.perm`) and
reversing the grading of the spin space (`MatrixChart.flip`, `Γ ↦ -Γ`) give charts for the permuted and
the reversed parities. The square of the superdimension determines the parities up to these two moves
(`exists_perm_of_sum_sgn_sq`), so a chart exists for every `par'` with
`tr γ = (Σ_i (-1)^{par' i})²` (`MatrixChart.ofTrace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix FinSuperStarAlgebra
open SymPlGH.Algebra.Super (gradingOp sgn sgn_add sgn_zero sgn_one zmod2_cases)

variable {A : FinSuperStarAlgebra} {s : ℕ} {par : Fin s → ZMod 2}

/-- The coordinates of the matrix unit `E_{ab}` are the standard basis vector at `(a, b)`. -/
theorem matCoords_single (a b : Fin s) : matCoords (single a b (1 : ℂ)) = Pi.single (a, b) 1 := by
  funext ⟨k, l⟩
  simp only [matCoords, single_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : k = a <;> by_cases h2 : l = b
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2, Ne.symm h1]
  · simp [h1, Ne.symm h1]

/-- The matrix coordinate map commutes with scalar multiplication. -/
theorem matCoords_smul (c : ℂ) (X : Matrix (Fin s) (Fin s) ℂ) : matCoords (c • X) = c • matCoords X := rfl

/-- Conjugating a matrix unit by the grading operator multiplies it by the sign of its parity. -/
theorem gradingOp_conj_single (a b : Fin s) :
    gradingOp par * single a b (1 : ℂ) * gradingOp par = (sgn (par a) * sgn (par b)) • single a b 1 := by
  ext p q
  simp only [gradingOp, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, single_apply,
    smul_eq_mul]
  by_cases h1 : a = p <;> by_cases h2 : b = q
  · subst h1 h2; simp
  · simp [h2]
  · simp [h1]
  · simp [h1]

namespace MatrixChart

/-- **The parity of `A` in the chart** is `E_{ab} ↦ (-1)^{par a + par b} E_{ab}`. -/
theorem conj_γ (ch : MatrixChart A s par) :
    ch.cᴴ * A.γ * ch.c = diagonal fun ab : Fin s × Fin s => sgn (par ab.1) * sgn (par ab.2) := by
  ext xy ab
  have hcol : (ch.cᴴ * A.γ * ch.c) *ᵥ Pi.single ab 1 =
      (diagonal fun ab : Fin s × Fin s => sgn (par ab.1) * sgn (par ab.2)) *ᵥ Pi.single ab 1 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← matCoords_single, ch.parity, mulVec_mulVec, ch.iso,
      one_mulVec, gradingOp_conj_single, matCoords_smul, matCoords_single, mulVec_single_one]
    funext k
    by_cases h : k = ab
    · subst h; simp
    · simp [h]
  have := congrFun hcol xy
  rw [mulVec_single_one, mulVec_single_one] at this
  exact this

/-- **The trace of the parity is the square of the superdimension of the spin space.** -/
theorem trace_γ (ch : MatrixChart A s par) : A.γ.trace = (∑ i, sgn (par i)) ^ 2 := by
  have h : A.γ.trace = (ch.cᴴ * A.γ * ch.c).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, ch.coiso, Matrix.mul_one]
  rw [h, conj_γ, trace_diagonal, Fintype.sum_prod_type, sq, Finset.sum_mul_sum]

/-- The chart with the basis of `ℂ^s` permuted by `σ`. -/
def perm (ch : MatrixChart A s par) (σ : Fin s ≃ Fin s) : MatrixChart A s (fun i => par (σ i)) where
  c := ch.c.submatrix id (σ.prodCongr σ)
  iso := by
    rw [conjTranspose_submatrix, ← submatrix_mul ch.cᴴ ch.c _ id _ Function.bijective_id, ch.iso,
      submatrix_one_equiv]
  coiso := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, ch.coiso, submatrix_id_id]
  mul X Z := by
    have hv : ∀ Y : Matrix (Fin s) (Fin s) ℂ, ch.c.submatrix id (σ.prodCongr σ) *ᵥ matCoords Y =
        ch.c *ᵥ matCoords (Y.submatrix σ.symm σ.symm) := fun Y => by
      rw [submatrix_mulVec_equiv]; rfl
    rw [hv, hv, hv, ch.mul, submatrix_mul_equiv]
  unit := by
    have h1 : matCoords (1 : Matrix (Fin s) (Fin s) ℂ) ∘ (σ.prodCongr σ).symm = matCoords 1 := by
      funext ⟨a, b⟩
      simp [matCoords, Matrix.one_apply]
    rw [submatrix_mulVec_equiv, h1, Function.comp_id]
    exact ch.unit
  parity M := by
    have hv : ∀ Y : Matrix (Fin s) (Fin s) ℂ, ch.c.submatrix id (σ.prodCongr σ) *ᵥ matCoords Y =
        ch.c *ᵥ matCoords (Y.submatrix σ.symm σ.symm) := fun Y => by
      rw [submatrix_mulVec_equiv]; rfl
    have hG : (gradingOp fun i => par (σ i)).submatrix σ.symm σ.symm = gradingOp par := by
      rw [gradingOp, submatrix_diagonal_equiv, gradingOp]
      congr 1
      funext i
      simp
    rw [hv, hv, ch.parity, ← submatrix_mul_equiv _ _ _ σ.symm, ← submatrix_mul_equiv _ _ _ σ.symm, hG]

/-- The chart with the grading of the spin space reversed (`Γ ↦ -Γ`). -/
def flip (ch : MatrixChart A s par) : MatrixChart A s (fun i => par i + 1) where
  c := ch.c
  iso := ch.iso
  coiso := ch.coiso
  mul := ch.mul
  unit := ch.unit
  parity M := by
    have hG : gradingOp (fun i => par i + 1) = -gradingOp par := by
      rw [gradingOp, gradingOp, diagonal_neg]
      congr 1
      funext i
      simp [sgn_add, sgn_one]
    rw [hG, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    exact ch.parity M

end MatrixChart

/-! ### The superdimension determines the parities up to order and reversal -/

/-- The sum of the parity signs `(-1)^{par i}` is twice the number of even indices minus `s`. -/
theorem sum_sgn_eq (par : Fin s → ZMod 2) :
    ∑ i, sgn (par i) = 2 * ((Finset.univ.filter fun i => par i = 0).card : ℂ) - s := by
  have h : ∀ i, sgn (par i) = 2 * (if par i = 0 then (1 : ℂ) else 0) - 1 := by
    intro i
    rcases zmod2_cases (par i) with h | h
    · rw [h, sgn_zero]; norm_num
    · rw [h, sgn_one]; norm_num
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Equal numbers of even basis vectors give a permutation carrying one parity to the other. -/
theorem exists_perm_of_card (par par' : Fin s → ZMod 2)
    (h : (Finset.univ.filter fun i => par i = 0).card = (Finset.univ.filter fun i => par' i = 0).card) :
    ∃ σ : Fin s ≃ Fin s, ∀ i, par (σ i) = par' i := by
  have h0 : Fintype.card {i // par' i = 0} = Fintype.card {i // par i = 0} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, h]
  have hone : ∀ f : Fin s → ZMod 2, Fintype.card {i // f i = 1} = s - Fintype.card {i // f i = 0} := by
    intro f
    have e : {i // f i = 1} ≃ {i // ¬ f i = 0} := Equiv.subtypeEquivRight fun i => by
      rcases zmod2_cases (f i) with h | h <;> simp [h]
    rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_fin]
  have hc : ∀ c : ZMod 2, Fintype.card {i // par' i = c} = Fintype.card {i // par i = c} := by
    intro c
    rcases zmod2_cases c with rfl | rfl
    · exact h0
    · rw [hone, hone, h0]
  let σ : Fin s ≃ Fin s := Equiv.ofFiberEquiv (f := par') (g := par) fun c => Fintype.equivOfCardEq (hc c)
  exact ⟨σ, fun i => Equiv.ofFiberEquiv_map _ i⟩

/-- **The square of the superdimension fixes the parities up to order and reversal.** -/
theorem exists_perm_of_sum_sgn_sq (par par' : Fin s → ZMod 2)
    (h : (∑ i, sgn (par i)) ^ 2 = (∑ i, sgn (par' i)) ^ 2) :
    ∃ σ : Fin s ≃ Fin s, (∀ i, par (σ i) = par' i) ∨ (∀ i, par (σ i) + 1 = par' i) := by
  set k := (Finset.univ.filter fun i => par i = 0).card with hk
  set k' := (Finset.univ.filter fun i => par' i = 0).card with hk'
  rw [sum_sgn_eq, sum_sgn_eq, ← hk, ← hk'] at h
  have hz : ((2 * k - s : ℤ)) ^ 2 = (2 * k' - s : ℤ) ^ 2 := by exact_mod_cast h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with h1 | h1
  · obtain ⟨σ, hσ⟩ := exists_perm_of_card par par' (by omega)
    exact ⟨σ, Or.inl hσ⟩
  · -- the reversed parity has `s - k'` even vectors
    have hrev : (Finset.univ.filter fun i => par i = 0).card =
        (Finset.univ.filter fun i => par' i + 1 = 0).card := by
      have e : (Finset.univ.filter fun i => par' i + 1 = 0) = (Finset.univ.filter fun i => par' i = 0)ᶜ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
        rcases zmod2_cases (par' i) with h | h <;> simp [h]; decide
      have hk's : k' ≤ s := by
        rw [hk']
        exact (Finset.card_filter_le _ _).trans (by simp)
      rw [e, Finset.card_compl, Fintype.card_fin, ← hk', ← hk]
      omega
    obtain ⟨σ, hσ⟩ := exists_perm_of_card par (fun i => par' i + 1) hrev
    refine ⟨σ, Or.inr fun i => ?_⟩
    have := hσ i
    rw [this, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]

/-- **A matrix chart for prescribed parities** `par'`, given that the trace of the parity of `A` is the
square of their superdimension. -/
theorem MatrixChart.ofTrace (ch : MatrixChart A s par) (par' : Fin s → ZMod 2)
    (h : A.γ.trace = (∑ i, sgn (par' i)) ^ 2) : Nonempty (MatrixChart A s par') := by
  rw [ch.trace_γ] at h
  obtain ⟨σ, hσ | hσ⟩ := exists_perm_of_sum_sgn_sq par par' h
  · have e : (fun i => par (σ i)) = par' := funext hσ
    exact ⟨e ▸ ch.perm σ⟩
  · have e : (fun i => par (σ i) + 1) = par' := funext hσ
    exact ⟨e ▸ (ch.perm σ).flip⟩

end SymPlGH.Algebra.SuperStar
