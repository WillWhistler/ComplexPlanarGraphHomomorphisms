module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXStrandProbe
public import SymPlGH.Evaluation.Ordinary.Palette.StateXEdgePair

/-!
# The maps of the source relations preserve the vacuum

Lemma 17.20: the map `Φ a` lies in `N`, and the same holds for the map `Ψ`. On the range of the
vacuum atom `P_0`, `P_0 Ψ P_0 = Ψ P_0` (`psiRightH_vacuum`) and `P_0 Φ P_0 = Φ P_0`
(`phiLeftH_vacuum`).

Three facts on the blocks `M_yx` of the crossing of the strand past `X` give both:

* the range half of Lemma 17.7 on the vacuum, `p_yx M_yx P_0 = M_yx P_0` (`hblock_vacuum_atom`), so that
  `M_yx P_0 = v_yx λ_yx` (`pass_factor`);
* `M_yx` maps the vacuum into itself (`cross_vac_comm`), by the transparency `p_yx P_0 = P_0 p_yx` of the vacuum
  (`fourBlock_vac_comm`, restricted from the aggregate probe through `a ↦ a ⊗ η`);
* the crossing commutes with the edge `U = S / s` (Lemma 17.7),
  `Σ_k M_yk U(k, x) = Σ_k U(y, k) M_kx` (`crossClassX_source_comm`): the passage is natural for the edge tilde
  (`edgeTilde_mem`), and the chart intertwines the edge with the edge tilde.

Weighting the commutation by `S̄(y, e)` and summing over `y` gives `p_ex Ψ P_0 = S̄(e, x) M_ex P_0` (`fourBlock_psi`),
so `Ψ P_0 = Σ_x S̄(e, x) M_ex P_0` for every `e` (`psi_sum`), and `P_0` fixes it. On `X̄` the blocks past `X̄` are the
adjoints `M_yx*` (`crossClassX_false_eq`) and the crossing commutes with `U* = Ū` as well (`comm_conjTranspose`); then
`p_yx Φ P_0 = S(y, x) M_yx P_0` (`fourBlock_phi`) and `Φ P_0 = Σ_x S(y, x) M_yx P_0` (`phi_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary

open Matrix SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open scoped BigOperators Matrix Kronecker

section Embedding

/-- The embedding `a ↦ a ⊗ η` is injective. -/
theorem strandEmb_cancel {n : ℕ} (hn : 0 < n) {k : Type} [Fintype k] {A B : Matrix (Fin n) k ℂ}
    (h : strandEmb n * A = strandEmb n * B) : A = B := by
  have h' := congrArg (fun X => (strandEmb n)ᴴ * X) h
  simp only [← Matrix.mul_assoc (strandEmb n)ᴴ, strandEmb_gram, Matrix.smul_mul, Matrix.one_mul] at h'
  have hn' : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  exact smul_right_injective _ hn' h'

end Embedding

section Host

variable {n : ℕ} (D : TriangleData n) (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)

/-- **The coefficient of a block of a passage on the range of `Q`**: `λ_yx = v_yx* M_yx Q / n`. -/
def passCoef (y x b : Fin n) : ℂ := (∑ a, star (fourVec D y x a) * (oddPassBlock C y x * Q) a b) / n

/-- **A block of the passage on the range of `Q` is rank one along the four-cycle block**: if
`p_yx M_yx Q = M_yx Q`, then `M_yx Q = v_yx λ_yx`. -/
theorem pass_factor (hblock : ∀ y x, fourBlock D y x * oddPassBlock C y x * Q = oddPassBlock C y x * Q)
    (y x e b : Fin n) : (oddPassBlock C y x * Q) e b = fourVec D y x e * passCoef D C Q y x b := by
  rw [← hblock y x, Matrix.mul_assoc, Matrix.mul_apply, passCoef, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fourBlock_apply]
  ring

/-- The diagonal of a map `A ⊗ X → X`, followed by `Q` on the strand. -/
theorem diag_mul_apply (F : Matrix (Fin n) (Fin n × Fin n) ℂ) (c b : Fin n) :
    ((Matrix.of fun c' b' => F c' (b', c')) * Q) c b = (F * (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) c (b, c) := by
  simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The diagonal of a map `X ⊗ A → X`, followed by `Q` on the strand. -/
theorem diag_mul_apply' (G : Matrix (Fin n) (Fin n × Fin n) ℂ) (y b : Fin n) :
    ((Matrix.of fun y' b' => G y' (y', b')) * Q) y b = (G * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Q)) y (y, b) := by
  simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **A passage commuting with a matrix on the odd strand**, in block entries: from `C (1 ⊗ V) = (V ⊗ 1) C`,
`Σ_k M_yk V(k, x) = Σ_k V(y, k) M_kx`. -/
theorem block_comm (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : C * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V) = (V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C)
    (y x e' e : Fin n) : ∑ k, C (y, e') (e, k) * V k x = ∑ k, V y k * C (k, e') (e, x) := by
  have h := congrFun (congrFun hV (y, e')) (e, x)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

/-- The same on the range of `Q`. -/
theorem block_comm_mul (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : C * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V) = (V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C)
    (y x e' b : Fin n) :
    ∑ k, (oddPassBlock C y k * Q) e' b * V k x = ∑ k, V y k * (oddPassBlock C k x * Q) e' b := by
  have h : ∀ e, ∑ k, C (y, e') (e, k) * Q e b * V k x = ∑ k, V y k * (C (k, e') (e, x) * Q e b) := fun e => by
    have h1 := block_comm C V hV y x e' e
    calc ∑ k, C (y, e') (e, k) * Q e b * V k x = Q e b * ∑ k, C (y, e') (e, k) * V k x := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = Q e b * ∑ k, V y k * C (k, e') (e, x) := by rw [h1]
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  calc ∑ k, (oddPassBlock C y k * Q) e' b * V k x = ∑ k, ∑ e, C (y, e') (e, k) * Q e b * V k x :=
        Finset.sum_congr rfl fun k _ => by simp only [Matrix.mul_apply, Finset.sum_mul, oddPassBlock]
    _ = ∑ e, ∑ k, C (y, e') (e, k) * Q e b * V k x := Finset.sum_comm
    _ = ∑ e, ∑ k, V y k * (C (k, e') (e, x) * Q e b) := Finset.sum_congr rfl fun e _ => h e
    _ = ∑ k, ∑ e, V y k * (C (k, e') (e, x) * Q e b) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => by simp only [Matrix.mul_apply, Finset.mul_sum, oddPassBlock]

/-- **A passage commuting with a unitary on the odd strand commutes with its adjoint.** -/
theorem comm_conjTranspose (V : Matrix (Fin n) (Fin n) ℂ) (hV₁ : V * Vᴴ = 1) (hV₂ : Vᴴ * V = 1)
    (hV : C * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V) = (V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C) :
    C * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Vᴴ) = (Vᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C := by
  have k₁ : ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Vᴴ) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV₁, Matrix.one_kronecker_one]
  have k₂ : (Vᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV₂, Matrix.one_kronecker_one]
  calc C * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Vᴴ)
      = (Vᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C *
          ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Vᴴ) := by rw [k₂, Matrix.one_mul]
    _ = (Vᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (C * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V)) *
          ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Vᴴ) := by
        rw [hV]
        simp only [Matrix.mul_assoc]
    _ = (Vᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, k₁, Matrix.mul_one]

/-- **The crossing past `X` commutes with the edge**: if the passage `c` of the strand past the pair commutes with the
edge tilde, its compression `(j* ⊗ 1) c (1 ⊗ j)` by the chart commutes with `U = S / s`. -/
theorem cross_source_comm (φ : Fin n → ℂ) (c : Matrix ((Fin n × Fin n) × Fin n) (Fin n × (Fin n × Fin n)) ℂ)
    (hc : c * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ edgeTilde D) = (edgeTilde D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * c) :
    ((oddIso D φ)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * c * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ oddIso D φ) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sourceMat D) =
      (sourceMat D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (((oddIso D φ)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * c * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ oddIso D φ)) := by
  have e₁ : ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ oddIso D φ) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sourceMat D) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ edgeTilde D) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ oddIso D φ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, edgeTilde_oddIso]
  have e₂ : ((oddIso D φ)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (edgeTilde D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      (sourceMat D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ((oddIso D φ)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, oddIso_edgeTilde]
  rw [Matrix.mul_assoc _ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ oddIso D φ), e₁, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ c, hc, ← Matrix.mul_assoc, e₂]
  simp only [Matrix.mul_assoc]

/-! ## The map `Ψ` of the source relation of the right action -/

/-- **The diagonal of the source conjugate of the right action of `X` after the passage `C`**, in class coordinates:
`Ψ(c, b) = (U ρ (U* ⊗ 1) C)(c, (b, c))`. -/
abbrev psiHost : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun c b =>
    (sourceMat D * (classCopy (n := n))ᴴ * ((sourceMat D)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C) c (b, c)

variable {D C Q}

/-- `Ψ Q` is the sum of the coefficients of the blocks into each class: `(Ψ Q)(c, b) = Σ_y λ_yc(b)`. -/
theorem psi_mul_apply (hblock : ∀ y x, fourBlock D y x * oddPassBlock C y x * Q = oddPassBlock C y x * Q)
    (c b : Fin n) : (psiHost D C * Q) c b = ∑ y, passCoef D C Q y c b := by
  rw [psiHost, diag_mul_apply Q _ c b, sourceRight_apply (sourceMat D) C Q c b c]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := source_fourVec_right D c y c
  rw [ite_eq_left rfl] at h
  calc ∑ e, sourceMat D c e * star (sourceMat D y e) * (oddPassBlock C y c * Q) e b
      = (∑ e, sourceMat D c e * star (sourceMat D y e) * fourVec D y c e) * passCoef D C Q y c b := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => by rw [pass_factor D C Q hblock]; ring
    _ = passCoef D C Q y c b := by rw [h, one_mul]

/-- **The coefficients of the blocks from the commutation with the edge**:
`Σ_c v̄_ex(c) (Ψ Q)(c, b) = n S̄(e, x) λ_ex(b)`. -/
theorem psi_coef (hblock : ∀ y x, fourBlock D y x * oddPassBlock C y x * Q = oddPassBlock C y x * Q)
    (hU : C * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sourceMat D) = (sourceMat D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C)
    (e x b : Fin n) :
    ∑ c, star (fourVec D e x c) * ∑ y, passCoef D C Q y c b = (n : ℂ) * star (D.H e x) * passCoef D C Q e x b := by
  have hs : D.scale⁻¹ ≠ 0 := inv_ne_zero D.scale_ne_zero
  have hu : ∀ y, star (D.H y e) * D.H y e = 1 := fun y => by rw [mul_comm]; exact D.entry_unit y e
  have hcol : ∀ k, ∑ y, star (D.H y e) * D.H y k = if e = k then (n : ℂ) else 0 := fun k => by
    rw [show (∑ y, star (D.H y e) * D.H y k) = ∑ y, D.H y k * star (D.H y e) from
      Finset.sum_congr rfl fun y _ => mul_comm _ _, H_cols]
    by_cases h : e = k
    · subst h
      simp
    · simp [h, Ne.symm h]
  have hL : ∑ y, star (D.H y e) * ∑ k, (oddPassBlock C y k * Q) e b * sourceMat D k x =
      D.scale⁻¹ * ∑ c, star (fourVec D e x c) * ∑ y, passCoef D C Q y c b := by
    calc ∑ y, star (D.H y e) * ∑ k, (oddPassBlock C y k * Q) e b * sourceMat D k x
        = ∑ y, ∑ k, D.scale⁻¹ * (star (D.H e k) * D.H k x) * passCoef D C Q y k b := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pass_factor D C Q hblock]
          simp only [fourVec, sourceMat, Matrix.smul_apply, smul_eq_mul]
          linear_combination (D.scale⁻¹ * star (D.H e k) * D.H k x * passCoef D C Q y k b) * hu y
      _ = ∑ k, ∑ y, D.scale⁻¹ * (star (D.H e k) * D.H k x) * passCoef D C Q y k b := Finset.sum_comm
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum]
          simp only [fourVec, star_mul', star_star]
          ring
  have hR : ∑ y, star (D.H y e) * ∑ k, sourceMat D y k * (oddPassBlock C k x * Q) e b =
      D.scale⁻¹ * ((n : ℂ) * star (D.H e x) * passCoef D C Q e x b) := by
    calc ∑ y, star (D.H y e) * ∑ k, sourceMat D y k * (oddPassBlock C k x * Q) e b
        = ∑ y, ∑ k, D.scale⁻¹ * (D.H k e * star (D.H e x)) * passCoef D C Q k x b *
            (star (D.H y e) * D.H y k) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pass_factor D C Q hblock]
          simp only [fourVec, sourceMat, Matrix.smul_apply, smul_eq_mul]
          ring
      _ = ∑ k, D.scale⁻¹ * (D.H k e * star (D.H e x)) * passCoef D C Q k x b *
            ∑ y, star (D.H y e) * D.H y k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = _ := by
          simp only [hcol, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, D.diagonal_one]
          ring
  have hmid : ∑ y, star (D.H y e) * ∑ k, (oddPassBlock C y k * Q) e b * sourceMat D k x =
      ∑ y, star (D.H y e) * ∑ k, sourceMat D y k * (oddPassBlock C k x * Q) e b :=
    Finset.sum_congr rfl fun y _ => by rw [block_comm_mul C Q (sourceMat D) hU y x e b]
  exact mul_left_cancel₀ hs (hL.symm.trans (hmid.trans hR))

/-- **The four-cycle block of `Ψ Q` is the block of the passage**: `p_ex Ψ Q = S̄(e, x) M_ex Q`. -/
theorem fourBlock_psi (hblock : ∀ y x, fourBlock D y x * oddPassBlock C y x * Q = oddPassBlock C y x * Q)
    (hU : C * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sourceMat D) = (sourceMat D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C)
    (e x : Fin n) : fourBlock D e x * (psiHost D C * Q) = star (D.H e x) • (oddPassBlock C e x * Q) := by
  have hn := D.n_ne_zero
  ext f b
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pass_factor D C Q hblock]
  simp only [psi_mul_apply hblock, fourBlock_apply]
  calc ∑ c, fourVec D e x f * star (fourVec D e x c) / n * ∑ y, passCoef D C Q y c b
      = fourVec D e x f / n * ∑ c, star (fourVec D e x c) * ∑ y, passCoef D C Q y c b := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ = _ := by
        rw [psi_coef hblock hU]
        have e₁ : fourVec D e x f / n * ((n : ℂ) * star (D.H e x) * passCoef D C Q e x b) =
            star (D.H e x) * (fourVec D e x f * passCoef D C Q e x b) * ((n : ℂ) / n) := by ring
        rw [e₁, div_self hn, mul_one]

/-- **`Ψ Q` through one row of blocks**: `Ψ Q = Σ_x S̄(e, x) M_ex Q` for every `e`. -/
theorem psi_sum (hblock : ∀ y x, fourBlock D y x * oddPassBlock C y x * Q = oddPassBlock C y x * Q)
    (hU : C * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sourceMat D) = (sourceMat D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C)
    (e : Fin n) : psiHost D C * Q = ∑ x, star (D.H e x) • (oddPassBlock C e x * Q) := by
  calc psiHost D C * Q = (∑ x, fourBlock D e x) * (psiHost D C * Q) := by rw [fourBlock_row_sum, Matrix.one_mul]
    _ = ∑ x, fourBlock D e x * (psiHost D C * Q) := by rw [Finset.sum_mul]
    _ = _ := Finset.sum_congr rfl fun x _ => fourBlock_psi hblock hU e x

/-- **`Ψ` maps the range of `Q` into itself** when every block maps it into itself. -/
theorem psi_range_host (hblock : ∀ y x, fourBlock D y x * oddPassBlock C y x * Q = oddPassBlock C y x * Q)
    (hU : C * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sourceMat D) = (sourceMat D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C)
    (hQN : ∀ y x, Q * (oddPassBlock C y x * Q) = oddPassBlock C y x * Q) :
    Q * (psiHost D C * Q) = psiHost D C * Q := by
  rw [psi_sum hblock hU ⟨0, D.order_pos⟩, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [Matrix.mul_smul, hQN]

/-! ## The map `Φ` of the source relation of the left action -/

variable (D) in
/-- **The diagonal of the source conjugate of the left action of `X̄` after the inverse passage `C'`**, in class
coordinates: `Φ(y, b) = (U* λ (1 ⊗ U) C'*)(y, (y, b))`. -/
abbrev phiHost (C' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun y b =>
    ((sourceMat D)ᴴ * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sourceMat D) * C'ᴴ) y (y, b)

/-- `Φ Q` is the sum of the coefficients of the blocks out of each class, when the blocks of `C'` are the adjoints of
those of `C`: `(Φ Q)(y, b) = Σ_x λ_yx(b)`. -/
theorem phi_mul_apply {C' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hC' : ∀ y x, oddPassBlock C' y x = (oddPassBlock C y x)ᴴ)
    (hblock : ∀ y x, fourBlock D y x * oddPassBlock C y x * Q = oddPassBlock C y x * Q) (y b : Fin n) :
    (phiHost D C' * Q) y b = ∑ x, passCoef D C Q y x b := by
  rw [phiHost, diag_mul_apply' Q _ y b, sourceLeft_apply (sourceMat D) C' Q y y b]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := source_fourVec_left D y y x
  rw [ite_eq_left rfl] at h
  calc ∑ a, star (sourceMat D a y) * sourceMat D a x * ((oddPassBlock C' y x)ᴴ * Q) a b
      = (∑ a, star (sourceMat D a y) * sourceMat D a x * fourVec D y x a) * passCoef D C Q y x b := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hC', conjTranspose_conjTranspose, pass_factor D C Q hblock]
        ring
    _ = passCoef D C Q y x b := by rw [h, one_mul]

/-- **The coefficients of the blocks from the commutation with the adjoint edge**:
`Σ_c v̄_ye'(c) (Φ Q)(c, b) = n S(y, e') λ_ye'(b)`. -/
theorem phi_coef (hblock : ∀ y x, fourBlock D y x * oddPassBlock C y x * Q = oddPassBlock C y x * Q)
    (hU : C * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sourceMat D) = (sourceMat D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C)
    (y e' b : Fin n) :
    ∑ c, star (fourVec D y e' c) * ∑ x, passCoef D C Q c x b = (n : ℂ) * D.H y e' * passCoef D C Q y e' b := by
  have hs : D.scale⁻¹ ≠ 0 := inv_ne_zero D.scale_ne_zero
  have hUH := comm_conjTranspose C (sourceMat D) (sourceMat_mul_conjTranspose D) (sourceMat_conjTranspose_mul D) hU
  have hUa : ∀ k x, (sourceMat D)ᴴ k x = D.scale⁻¹ * star (D.H k x) := fun k x => by
    rw [conjTranspose_apply]
    change star ((D.scale⁻¹ • D.H) x k) = _
    rw [Matrix.smul_apply, smul_eq_mul, star_mul', star_scale_inv, D.symmetric x k]
  have hrow : ∀ k, ∑ x, star (D.H k x) * D.H e' x = if e' = k then (n : ℂ) else 0 := fun k => by
    rw [show (∑ x, star (D.H k x) * D.H e' x) = ∑ x, D.H e' x * star (D.H k x) from
      Finset.sum_congr rfl fun x _ => mul_comm _ _, H_rows']
  have hL : ∑ x, D.H e' x * ∑ k, (oddPassBlock C y k * Q) e' b * (sourceMat D)ᴴ k x =
      D.scale⁻¹ * ((n : ℂ) * D.H y e' * passCoef D C Q y e' b) := by
    calc ∑ x, D.H e' x * ∑ k, (oddPassBlock C y k * Q) e' b * (sourceMat D)ᴴ k x
        = ∑ x, ∑ k, D.scale⁻¹ * (D.H y e' * star (D.H e' k)) * passCoef D C Q y k b *
            (star (D.H k x) * D.H e' x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pass_factor D C Q hblock, hUa]
          simp only [fourVec]
          ring
      _ = ∑ k, D.scale⁻¹ * (D.H y e' * star (D.H e' k)) * passCoef D C Q y k b *
            ∑ x, star (D.H k x) * D.H e' x := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = _ := by
          simp only [hrow, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, D.diagonal_one,
            star_one]
          ring
  have hR : ∑ x, D.H e' x * ∑ k, (sourceMat D)ᴴ y k * (oddPassBlock C k x * Q) e' b =
      D.scale⁻¹ * ∑ c, star (fourVec D y e' c) * ∑ x, passCoef D C Q c x b := by
    calc ∑ x, D.H e' x * ∑ k, (sourceMat D)ᴴ y k * (oddPassBlock C k x * Q) e' b
        = ∑ x, ∑ k, D.scale⁻¹ * (star (D.H y k) * D.H k e') * passCoef D C Q k x b := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pass_factor D C Q hblock, hUa]
          simp only [fourVec]
          linear_combination (D.scale⁻¹ * star (D.H y k) * D.H k e' * passCoef D C Q k x b) * D.entry_unit e' x
      _ = ∑ k, ∑ x, D.scale⁻¹ * (star (D.H y k) * D.H k e') * passCoef D C Q k x b := Finset.sum_comm
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum]
          simp only [fourVec, star_mul', star_star]
          ring
  have hmid : ∑ x, D.H e' x * ∑ k, (oddPassBlock C y k * Q) e' b * (sourceMat D)ᴴ k x =
      ∑ x, D.H e' x * ∑ k, (sourceMat D)ᴴ y k * (oddPassBlock C k x * Q) e' b :=
    Finset.sum_congr rfl fun x _ => by rw [block_comm_mul C Q (sourceMat D)ᴴ hUH y x e' b]
  exact mul_left_cancel₀ hs (hR.symm.trans (hmid.symm.trans hL))

/-- **The four-cycle block of `Φ Q` is the block of the passage**: `p_yx Φ Q = S(y, x) M_yx Q`. -/
theorem fourBlock_phi {C' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hC' : ∀ y x, oddPassBlock C' y x = (oddPassBlock C y x)ᴴ)
    (hblock : ∀ y x, fourBlock D y x * oddPassBlock C y x * Q = oddPassBlock C y x * Q)
    (hU : C * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sourceMat D) = (sourceMat D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C)
    (y x : Fin n) : fourBlock D y x * (phiHost D C' * Q) = D.H y x • (oddPassBlock C y x * Q) := by
  have hn := D.n_ne_zero
  ext f b
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pass_factor D C Q hblock]
  simp only [phi_mul_apply hC' hblock, fourBlock_apply]
  calc ∑ c, fourVec D y x f * star (fourVec D y x c) / n * ∑ x', passCoef D C Q c x' b
      = fourVec D y x f / n * ∑ c, star (fourVec D y x c) * ∑ x', passCoef D C Q c x' b := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ = _ := by
        rw [phi_coef hblock hU]
        have e₁ : fourVec D y x f / n * ((n : ℂ) * D.H y x * passCoef D C Q y x b) =
            D.H y x * (fourVec D y x f * passCoef D C Q y x b) * ((n : ℂ) / n) := by ring
        rw [e₁, div_self hn, mul_one]

/-- **`Φ Q` through one row of blocks**: `Φ Q = Σ_x S(y, x) M_yx Q` for every `y`. -/
theorem phi_sum {C' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hC' : ∀ y x, oddPassBlock C' y x = (oddPassBlock C y x)ᴴ)
    (hblock : ∀ y x, fourBlock D y x * oddPassBlock C y x * Q = oddPassBlock C y x * Q)
    (hU : C * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sourceMat D) = (sourceMat D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C)
    (y : Fin n) : phiHost D C' * Q = ∑ x, D.H y x • (oddPassBlock C y x * Q) := by
  calc phiHost D C' * Q = (∑ x, fourBlock D y x) * (phiHost D C' * Q) := by rw [fourBlock_row_sum, Matrix.one_mul]
    _ = ∑ x, fourBlock D y x * (phiHost D C' * Q) := by rw [Finset.sum_mul]
    _ = _ := Finset.sum_congr rfl fun x _ => fourBlock_phi hC' hblock hU y x

/-- **`Φ` maps the range of `Q` into itself** when every block maps it into itself. -/
theorem phi_range_host {C' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hC' : ∀ y x, oddPassBlock C' y x = (oddPassBlock C y x)ᴴ)
    (hblock : ∀ y x, fourBlock D y x * oddPassBlock C y x * Q = oddPassBlock C y x * Q)
    (hU : C * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sourceMat D) = (sourceMat D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C)
    (hQN : ∀ y x, Q * (oddPassBlock C y x * Q) = oddPassBlock C y x * Q) :
    Q * (phiHost D C' * Q) = phiHost D C' * Q := by
  rw [phi_sum hC' hblock hU ⟨0, D.order_pos⟩, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [Matrix.mul_smul, hQN]

end Host

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The four-cycle blocks commute with the vacuum atom** (Lemma 17.20): the blocks of the aggregate probe commute
with the pinching, and the embedding
`a ↦ a ⊗ η` carries both to the strand. -/
theorem fourBlock_vac_comm (y x : Fin L.order) :
    fourBlock P.tri y x * P.atoms.P P.atoms.vac = P.atoms.P P.atoms.vac * fourBlock P.tri y x := by
  let S := probeStrands L P.hdiag P.scale P.frt
  have hM : S.M y x * strandEmb L.order = strandEmb L.order * fourBlock P.tri y x :=
    probeBlock_mul_strandEmb P.tri _ y x
  have hP : S.P * strandEmb L.order = strandEmb L.order * P.atoms.P P.atoms.vac := pinch_mul_strandEmb P.atoms
  have key : strandEmb L.order * (fourBlock P.tri y x * P.atoms.P P.atoms.vac) =
      strandEmb L.order * (P.atoms.P P.atoms.vac * fourBlock P.tri y x) := by
    rw [← Matrix.mul_assoc, ← hM, Matrix.mul_assoc, ← hP, ← Matrix.mul_assoc, S.M_P, Matrix.mul_assoc, hM,
      ← Matrix.mul_assoc, hP, Matrix.mul_assoc]
  exact strandEmb_cancel L.order_pos key

/-- **The blocks of the crossing past `X` commute with the vacuum atom**: they are the odd passage of the strand family
of the four-cycle blocks on the range of `P_0`. -/
theorem cross_vac_comm (y x : Fin L.order) :
    oddPassBlock (crossClassX P words true) y x * P.atoms.P P.atoms.vac =
      P.atoms.P P.atoms.vac * oddPassBlock (crossClassX P words true) y x := by
  rw [crossClassX_odd P words (strandProbe P.tri (P.atoms.P P.atoms.vac) (P.atoms.idem _) (P.atoms.herm _)
    (fourBlock_vac_comm P)) rfl]
  exact StrandFamily.odd_P _ _ y x

/-- **The crossing of the strand past `X` commutes with the edge** (Lemma 17.7): the
passage of the lifted family is natural for the edge tilde, a structural map of the pair. -/
theorem crossClassX_source_comm :
    crossClassX P words true * ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ sourceMat P.tri) =
      (sourceMat P.tri ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) * crossClassX P words true :=
  cross_source_comm P.tri P.φ₀ (crossMatAX P words true)
    ((liftTypedFamily L P.hdiag P.scale P.frt).passage.natural_right strand
      (structural_mem P.tri (codePK P.atoms) (edgeTilde_mem P.tri)))

/-- The host matrix of `psiRightH` is given by the right source class map. -/
theorem hostA_psiRightH :
    hostA P words (psiRightH P words) = Matrix.of fun c b => sourceRightClass P words c (b, c) :=
  stateExp_planeRightDiag P words _ _ (stateExp_sourceRightDiag P words)

/-- The host matrix of `phiLeftH` is given by the left source class map. -/
theorem hostA_phiLeftH :
    hostA P words (phiLeftH P words) = Matrix.of fun y b => sourceLeftClass P words y (y, b) :=
  stateExp_planeLeftDiag P words _ _ (stateExp_sourceLeftDiag P words)

variable {words}

/-- The vacuum atom is invariant under the pass blocks of the odd crossing. -/
theorem vac_cross_vac (y x : Fin L.order) :
    P.atoms.P P.atoms.vac * (oddPassBlock (crossClassX P words true) y x * P.atoms.P P.atoms.vac) =
      oddPassBlock (crossClassX P words true) y x * P.atoms.P P.atoms.vac := by
  rw [cross_vac_comm P words y x, ← Matrix.mul_assoc, P.atoms.idem]

/-- **`Ψ` maps the vacuum into itself** (Lemma 17.20): for a map `Q₀` of the strand whose host matrix
is the vacuum atom, `Q₀ ≫ Ψ ≫ Q₀ = Q₀ ≫ Ψ`, the hypothesis `hΨ` of `pinned_readX_comm_splitActX_neutral`. -/
theorem psiRightH_vacuum (Q₀ : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even))
      (Word.letter (some CompiledLetter.even))) (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac) :
    hcomp P words Q₀ (hcomp P words (psiRightH P words) Q₀) = hcomp P words Q₀ (psiRightH P words) := by
  have hb := hblock_vacuum_atom P Q₀ hQ
  rw [hQ] at hb
  apply Subtype.ext
  apply stateExp_injective
  change stateExp P words ((Q₀.1 * (psiRightH P words).1) * Q₀.1) =
    stateExp P words ((psiRightH P words).1 * Q₀.1)
  rw [stateExp_mul, stateExp_mul, stateExp_mul]
  change hostA P words Q₀ * hostA P words (psiRightH P words) * hostA P words Q₀ =
    hostA P words (psiRightH P words) * hostA P words Q₀
  rw [hQ, hostA_psiRightH, Matrix.mul_assoc]
  exact psi_range_host hb (crossClassX_source_comm P words) (vac_cross_vac P)

/-- **`Φ` maps the vacuum into itself** (Lemma 17.20): for a map `Q₀` of the strand whose host matrix
is the vacuum atom, `Q₀ ≫ Φ ≫ Q₀ = Q₀ ≫ Φ`, the hypothesis `hΦ` of `pinned_readX_comm_leftActX_false_neutral`. -/
theorem phiLeftH_vacuum (Q₀ : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even))
      (Word.letter (some CompiledLetter.even))) (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac) :
    hcomp P words Q₀ (hcomp P words (phiLeftH P words) Q₀) = hcomp P words Q₀ (phiLeftH P words) := by
  have hb := hblock_vacuum_atom P Q₀ hQ
  rw [hQ] at hb
  apply Subtype.ext
  apply stateExp_injective
  change stateExp P words ((Q₀.1 * (phiLeftH P words).1) * Q₀.1) =
    stateExp P words ((phiLeftH P words).1 * Q₀.1)
  rw [stateExp_mul, stateExp_mul, stateExp_mul]
  change hostA P words Q₀ * hostA P words (phiLeftH P words) * hostA P words Q₀ =
    hostA P words (phiLeftH P words) * hostA P words Q₀
  rw [hQ, hostA_phiLeftH, Matrix.mul_assoc]
  exact phi_range_host (crossClassX_false_eq P words) hb (crossClassX_source_comm P words) (vac_cross_vac P)

end SymPlGH.Evaluation.Ordinary.Palette
