module

public import SymPlGH.Paper.Section15StandardFormStar
public import SymPlGH.Paper.Section15StandardFormBlocks

/-!
# Lemma 15.14: an algebra in standard form

Let `ℳ` be a finite-dimensional algebra with a unit `1` and an inner product (coordinates `X` with the standard
inner product), with product `m` and left and right multiplications `L_x`, `R_x`, such that (i) `m m^* = 1`,
(ii) the adjoint of every `L_x` is some `L_{x'}`, (iii) `‖1‖² = dim ℳ` (`IsStandardForm m u`). Then:

* **(SA1)** `ℳ` is a direct sum of full matrix algebras `ℳ_β` of sizes `n_β`, and
  `⟨x, y⟩ = ∑_β n_β tr(x_β^* y_β)` (`standardForm_SA1`);
* **(SA2)** `tr(m (T ⊗ 1) m^*) = tr T` for every linear map `T` of `ℳ` (`IsStandardForm.S2`);
* **(SA3)** if `z ∈ ℳ` and a number `c` satisfy `m (R_z ⊗ 1) m^* = c · 1`, then `tr(z_β) = c n_β` for every `β`.

`standardForm_lemma` states the three together, for one decomposition.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
open scoped Matrix Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

theorem trace_submatrix_equiv' {Y : Type} [Fintype Y] (M : Matrix X X ℂ) (e : Y ≃ X) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact e.sum_comp (fun a => M a a)

namespace IsStandardForm

variable {m : Matrix X (X × X) ℂ} {u : Matrix X Unit ℂ} (h : IsStandardForm m u)

local notation "L" => frobeniusLeftAction m

theorem toStar_leftMat (x : Matrix X Unit ℂ) :
    h.toStar.leftMat (toVec x) = (L x).submatrix (Fintype.equivFin X).symm (Fintype.equivFin X).symm := by
  apply mat_ext_mulVec
  intro w
  rw [leftMat_mulVec, ← toVec_ofVec w, h.toStar_mul, toVec_ofVec]
  funext i
  simp only [toVec, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.mul_apply, ofVec, Matrix.of_apply]
  exact ((Fintype.equivFin X).symm.sum_comp (fun a => L x ((Fintype.equivFin X).symm i) a *
    w (Fintype.equivFin X a))).symm.trans (by simp)

theorem toStar_τ (x : Fin h.toStar.N → ℂ) : h.toStar.τ x = (h.toStar.leftMat x).trace := by
  rw [← toVec_ofVec x, h.toStar_leftMat, trace_submatrix_equiv']
  show star (toVec u) ⬝ᵥ toVec (ofVec x) = _
  rw [dot_toVec, h.unitValue_eq_trace]

end IsStandardForm

theorem trace_conjTranspose_mul_eq_dot {s : ℕ} (P Q : Matrix (Fin s) (Fin s) ℂ) :
    (Pᴴ * Q).trace = star (matCoords P) ⬝ᵥ matCoords Q := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, matCoords,
    Pi.star_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem toVec_add (x y : Matrix X Unit ℂ) : IsStandardForm.toVec (x + y) = IsStandardForm.toVec x + IsStandardForm.toVec y := by
  funext i; simp [IsStandardForm.toVec]

theorem toVec_smul (c : ℂ) (x : Matrix X Unit ℂ) : IsStandardForm.toVec (c • x) = c • IsStandardForm.toVec x := by
  funext i; simp [IsStandardForm.toVec]

theorem ofVec_add (v w : Fin (Fintype.card X) → ℂ) :
    (IsStandardForm.ofVec (v + w) : Matrix X Unit ℂ) = IsStandardForm.ofVec v + IsStandardForm.ofVec w := by
  ext a b; simp [IsStandardForm.ofVec]

theorem ofVec_smul (c : ℂ) (v : Fin (Fintype.card X) → ℂ) :
    (IsStandardForm.ofVec (c • v) : Matrix X Unit ℂ) = c • IsStandardForm.ofVec v := by
  ext a b; simp [IsStandardForm.ofVec]

theorem toMat_add {s : ℕ} (v w : Fin s × Fin s → ℂ) : toMat (v + w) = toMat v + toMat w := by
  ext a b; rfl

theorem toMat_smul {s : ℕ} (c : ℂ) (v : Fin s × Fin s → ℂ) : toMat (c • v) = c • toMat v := by
  ext a b; rfl

theorem matCoords_add {s : ℕ} (P Q : Matrix (Fin s) (Fin s) ℂ) : matCoords (P + Q) = matCoords P + matCoords Q := by
  funext ⟨a, b⟩; rfl

theorem matCoords_smul {s : ℕ} (c : ℂ) (P : Matrix (Fin s) (Fin s) ℂ) : matCoords (c • P) = c • matCoords P := by
  funext ⟨a, b⟩; rfl

namespace IsStandardForm

variable {m : Matrix X (X × X) ℂ} {u : Matrix X Unit ℂ} (h : IsStandardForm m u)

local notation "L" => frobeniusLeftAction m

include h in
/-- **Lemma 15.14** (an algebra in standard form): (SA1) `ℳ` is a direct sum of full matrix algebras of sizes
`n_β` (`φ`, an isomorphism of algebras onto `∏_β M_{n_β}`), and `⟨x, y⟩ = ∑_β n_β tr(x_β^* y_β)`; (SA2)
`tr(m (T ⊗ 1) m^*) = tr T`; (SA3) if `m (R_z ⊗ 1) m^* = c · 1`, then `tr(z_β) = c n_β` for every `β`. -/
theorem standardForm_lemma :
    ∃ (r : ℕ) (n : Fin r → ℕ) (φ : Matrix X Unit ℂ ≃ₗ[ℂ] (∀ l, Matrix (Fin (n l)) (Fin (n l)) ℂ)),
      (∀ l, 0 < n l) ∧ (∀ x y, φ (L x * y) = φ x * φ y) ∧ φ u = 1 ∧
      (∀ x y : Matrix X Unit ℂ, (xᴴ * y) () () = ∑ l, (n l : ℂ) * ((φ x l)ᴴ * φ y l).trace) ∧
      (∀ T : Matrix X X ℂ, (m * (T ⊗ₖ (1 : Matrix X X ℂ)) * mᴴ).trace = T.trace) ∧
      (∀ (z : Matrix X Unit ℂ) (c : ℂ), m * (frobeniusRightAction m z ⊗ₖ (1 : Matrix X X ℂ)) * mᴴ = c • 1 →
        ∀ l, (φ z l).trace = c * n l) := by
  obtain ⟨r, s, W, σ, hs, hWW, hWW', hsum, hσ, hmul, hunit⟩ :=
    exists_blockCharts (A := h.toStar) rfl h.toStar_τ
  have hσ0 : ∀ l, ((σ l : ℂ)) ≠ 0 := fun l => Complex.ofReal_ne_zero.mpr (hσ l).1
  have hK1 : ∀ l l' (v : Fin (s l') × Fin (s l') → ℂ), (W l)ᴴ *ᵥ (W l' *ᵥ v) =
      if h' : l' = l then h' ▸ v else 0 := by
    intro l l' v
    by_cases hl : l' = l
    · subst hl; simp [Matrix.mulVec_mulVec, hWW]
    · rw [Matrix.mulVec_mulVec, hWW' l l' (Ne.symm hl), Matrix.zero_mulVec, dif_neg hl]
  have hK2 : ∀ v, ∑ l, W l *ᵥ ((W l)ᴴ *ᵥ v) = v := by
    intro v
    simp only [Matrix.mulVec_mulVec, ← Matrix.sum_mulVec, hsum, Matrix.one_mulVec]
  let F : Matrix X Unit ℂ →ₗ[ℂ] (∀ l, Matrix (Fin (s l)) (Fin (s l)) ℂ) :=
    { toFun := fun x l => toMat ((σ l : ℂ) • ((W l)ᴴ *ᵥ toVec x))
      map_add' := fun x y => by
        funext l; simp only [toVec_add, Matrix.mulVec_add, smul_add, toMat_add, Pi.add_apply]
      map_smul' := fun c x => by
        funext l; simp only [toVec_smul, Matrix.mulVec_smul, smul_comm (σ l : ℂ) c, toMat_smul, Pi.smul_apply,
          RingHom.id_apply] }
  let G : (∀ l, Matrix (Fin (s l)) (Fin (s l)) ℂ) →ₗ[ℂ] Matrix X Unit ℂ :=
    { toFun := fun M => ofVec (∑ l, W l *ᵥ (((σ l : ℂ))⁻¹ • matCoords (M l)))
      map_add' := fun M M' => by
        simp only [Pi.add_apply, matCoords_add, smul_add, Matrix.mulVec_add, Finset.sum_add_distrib, ofVec_add]
      map_smul' := fun c M => by
        simp only [Pi.smul_apply, matCoords_smul, smul_comm _ c, Matrix.mulVec_smul, ← Finset.smul_sum,
          ofVec_smul, RingHom.id_apply] }
  have hGF : ∀ x, G (F x) = x := by
    intro x
    show ofVec (∑ l, W l *ᵥ (((σ l : ℂ))⁻¹ • matCoords (toMat ((σ l : ℂ) • ((W l)ᴴ *ᵥ toVec x))))) = x
    simp only [matCoords_toMat, smul_smul, inv_mul_cancel₀ (hσ0 _), one_smul, hK2, ofVec_toVec]
  have hFG : ∀ M, F (G M) = M := by
    intro M
    funext l
    show toMat ((σ l : ℂ) • ((W l)ᴴ *ᵥ toVec (ofVec (∑ l', W l' *ᵥ (((σ l' : ℂ))⁻¹ • matCoords (M l')))))) = M l
    rw [toVec_ofVec, Matrix.mulVec_sum, Finset.sum_eq_single l]
    · rw [hK1, dif_pos rfl, smul_smul, mul_inv_cancel₀ (hσ0 l), one_smul, toMat_matCoords]
    · intro l' _ hl'
      rw [hK1, dif_neg hl']
    · intro h'; exact absurd (Finset.mem_univ l) h'
  let φ : Matrix X Unit ℂ ≃ₗ[ℂ] (∀ l, Matrix (Fin (s l)) (Fin (s l)) ℂ) :=
    LinearEquiv.ofLinear F G (LinearMap.ext hFG) (LinearMap.ext hGF)
  have hφ : ∀ x l, φ x l = toMat ((σ l : ℂ) • ((W l)ᴴ *ᵥ toVec x)) := fun _ _ => rfl
  refine ⟨r, s, φ, hs, fun x y => ?_, ?_, fun x y => ?_, h.S2, ?_⟩
  · funext l
    rw [hφ, Pi.mul_apply, hφ, hφ, ← h.toStar_mul]
    exact hmul l _ _
  · funext l
    rw [hφ, Pi.one_apply]
    exact hunit l
  · rw [← dot_toVec]
    conv_lhs => rw [← hK2 (toVec y)]
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hφ, hφ, trace_conjTranspose_mul_eq_dot, matCoords_toMat, matCoords_toMat, star_smul, smul_dotProduct,
      dotProduct_smul, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
    have hstar : star (σ l : ℂ) = (σ l : ℂ) := Complex.conj_ofReal _
    rw [hstar, smul_eq_mul, smul_eq_mul]
    have hn : (s l : ℂ) * ((σ l : ℂ) * (σ l : ℂ)) = 1 := by rw [← pow_two, mul_comm]; exact (hσ l).2
    linear_combination (-(star (toVec x) ᵥ* W l ⬝ᵥ (W l)ᴴ *ᵥ toVec y)) * hn
  · intro z c hz l0
    -- the block unit `f`
    let M0 : ∀ l, Matrix (Fin (s l)) (Fin (s l)) ℂ := fun l => if l = l0 then 1 else 0
    set f := G M0 with hf
    have hφf : φ f = M0 := hFG M0
    -- `tr(L_f R_z) = c tr(L_f)`
    have hint : L f * m = m * (L f ⊗ₖ (1 : Matrix X X ℂ)) := frobeniusLeftAction_intertwines m f h.assoc
    have hA : m * ((L f * frobeniusRightAction m z) ⊗ₖ (1 : Matrix X X ℂ)) * mᴴ = c • L f := by
      rw [show (L f * frobeniusRightAction m z) ⊗ₖ (1 : Matrix X X ℂ) =
          (L f ⊗ₖ (1 : Matrix X X ℂ)) * (frobeniusRightAction m z ⊗ₖ (1 : Matrix X X ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one], ← Matrix.mul_assoc m, ← hint, Matrix.mul_assoc,
        Matrix.mul_assoc, ← Matrix.mul_assoc _ _ mᴴ, hz, Matrix.mul_smul, Matrix.mul_one]
    have hS := h.S2 (L f * frobeniusRightAction m z)
    rw [hA, Matrix.trace_smul, smul_eq_mul] at hS
    -- the trace in the blocks
    let εv : ∀ l, Fin (s l) × Fin (s l) → Matrix X Unit ℂ := fun l p => ofVec (W l *ᵥ Pi.single p 1)
    have hφε : ∀ l p, φ (εv l p) l = (σ l : ℂ) • toMat (Pi.single p 1) := by
      intro l p
      rw [hφ, toVec_ofVec, Matrix.mulVec_mulVec, hWW, Matrix.one_mulVec, toMat_smul]
    have hT' : ∀ (T : Matrix X X ℂ) (y : Matrix X Unit ℂ),
        T.submatrix (Fintype.equivFin X).symm (Fintype.equivFin X).symm *ᵥ toVec y = toVec (T * y) := by
      intro T y
      funext i
      simp only [toVec, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.mul_apply]
      exact (Fintype.equivFin X).symm.sum_comp (fun a => T ((Fintype.equivFin X).symm i) a * y a ())
    have hread : ∀ (w : Matrix X Unit ℂ) l (p : Fin (s l) × Fin (s l)),
        ((W l)ᴴ *ᵥ toVec w) p = ((σ l : ℂ))⁻¹ * φ w l p.1 p.2 := by
      intro w l p
      rw [hφ]
      show _ = ((σ l : ℂ))⁻¹ * ((σ l : ℂ) * ((W l)ᴴ *ᵥ toVec w) (p.1, p.2))
      rw [← mul_assoc, inv_mul_cancel₀ (hσ0 l), one_mul]
    have htr : ∀ T : Matrix X X ℂ,
        T.trace = ∑ l, ∑ p, ((σ l : ℂ))⁻¹ * φ (T * εv l p) l p.1 p.2 := by
      intro T
      rw [← trace_submatrix_equiv' T (Fintype.equivFin X).symm]
      set T' := T.submatrix (Fintype.equivFin X).symm (Fintype.equivFin X).symm
      rw [← Matrix.mul_one T', ← hsum, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun p _ => ?_
      have e1 : ((W l)ᴴ * T' * W l) p p = ((W l)ᴴ *ᵥ (T' *ᵥ (W l *ᵥ Pi.single p 1))) p := by
        simp only [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
        rfl
      rw [e1]
      have e2 : W l *ᵥ Pi.single p 1 = toVec (εv l p) := by rw [toVec_ofVec]
      rw [e2, hT', hread]
    have hmulφ : ∀ x y, φ (L x * y) = φ x * φ y := fun x y => by
      funext l
      rw [hφ, Pi.mul_apply, hφ, hφ, ← h.toStar_mul]
      exact hmul l _ _
    have hsum2 : ∀ (l : Fin r) (g : Fin (s l) → ℂ), ∑ p : Fin (s l) × Fin (s l), g p.2 = (s l : ℂ) * ∑ b, g b := by
      intro l g
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (L f * frobeniusRightAction m z).trace = (s l0 : ℂ) * (φ z l0).trace := by
      rw [htr]
      have e : ∀ l p, φ ((L f * frobeniusRightAction m z) * εv l p) l p.1 p.2 =
          if l = l0 then (σ l : ℂ) * (φ z l : Matrix (Fin (s l)) (Fin (s l)) ℂ) p.2 p.2 else 0 := by
        intro l p
        rw [Matrix.mul_assoc, frobeniusRightAction_mul_eq, hmulφ, hmulφ, Pi.mul_apply, Pi.mul_apply, hφf, hφε]
        by_cases hl : l = l0
        · simp only [M0, if_pos hl, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
          congr 1
          simp [toMat, Matrix.mul_apply, Pi.single_apply, Prod.ext_iff]
        · simp [M0, if_neg hl]
      simp only [e, mul_ite, MulZeroClass.mul_zero]
      rw [Finset.sum_eq_single l0]
      · simp only [ite_true, ← mul_assoc, inv_mul_cancel₀ (hσ0 l0), one_mul]
        exact (hsum2 l0 (fun b => (φ z l0 : Matrix (Fin (s l0)) (Fin (s l0)) ℂ) b b))
      · intro l _ hl; simp [hl]
      · intro h'; exact absurd (Finset.mem_univ l0) h'
    have h2 : (L f).trace = (s l0 : ℂ) * (s l0 : ℂ) := by
      rw [htr]
      have e : ∀ l p, φ (L f * εv l p) l p.1 p.2 = if l = l0 then (σ l : ℂ) else 0 := by
        intro l p
        rw [hmulφ, Pi.mul_apply, hφf, hφε]
        by_cases hl : l = l0
        · simp [M0, if_pos hl, toMat]
        · simp [M0, if_neg hl]
      simp only [e, mul_ite, MulZeroClass.mul_zero]
      rw [Finset.sum_eq_single l0]
      · simp only [ite_true, inv_mul_cancel₀ (hσ0 l0), Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast; ring
      · intro l _ hl; simp [hl]
      · intro h'; exact absurd (Finset.mem_univ l0) h'
    rw [h1, h2] at hS
    have hs0 : (s l0 : ℂ) ≠ 0 := by exact_mod_cast (hs l0).ne'
    exact mul_left_cancel₀ hs0 (hS.symm.trans (by ring : c * ((s l0 : ℂ) * (s l0 : ℂ)) = (s l0 : ℂ) * (c * s l0)))

end IsStandardForm

end SymPlGH.Paper.Section15Steps
