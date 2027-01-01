module

public import SymPlGH.Paper.Section14StepsSquareRange

/-!
# The identity (14.calib) for the range of the squares (Lemma 14.15, the matrix form)

With the passages `L^{(a)}`, `R^{(a)}` of the two colours through `W` and the matched vectors `p_x`,
`q_y` of Lemma 14.15, the numbers `⟨q_ŷ, L_{z'x'} R_{ŷ'y'} p_z⟩` are `t (P_{z'x'} S^* P'_{ŷ'y'})(ŷ, z)`
(`inner_eq`), and multiplied by `⟨z, ŷ | y', x'⟩_a` and summed over `x', y'` they give
`λ_{zŷ} ⟨z, ŷ | ŷ', z'⟩_{a-2}` (`calibrated`): the sum over `x'` is the orthogonality of the columns of
`C^{∘a}`, and, as `a - 2 = b`, the sum over `y'` is the orthogonality of the rows of `C^{∘b}`.

`squareRange_runs`: with the relation (14.host) for these passages (the lemma on five wires), the range of
the squares runs from `a` to `a - 2` (Lemma 14.14).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSquareRange

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsFiveWire
open scoped BigOperators ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "nn" => (Fintype.card ι : ℂ)

/-- **The scalar core of (14.calib).** For Hadamard matrices `A = C^{∘a}`, `B = C^{∘b}` and a matrix
`Q₂ = C^{∘2}` of unit entries with `A = Q₂ ∘ B`, and the numbers
`F(x', y', u, x'') = ⟨z, ŷ | y', x'⟩_a · t P_{z'x'}(ŷ, u) S^*(u, x'') P'_{ŷ'y'}(x'', z)`,
`∑ F = λ ⟨z, ŷ | ŷ', z'⟩_b` with `λ = √t/√n · conj Q₂(z, ŷ)`. -/
theorem calib_core [Nonempty ι] {A B Q2 : Matrix ι ι ℂ} (hA : A.IsHadamard) (hB : B.IsHadamard)
    (uQ : ∀ x y, star (Q2 x y) * Q2 x y = 1) (hAQB : ∀ x y, A x y = Q2 x y * B x y)
    (t st sn : ℂ) (hst : st ^ 2 = t) (hsn : sn ^ 2 = nn) (st0 : st ≠ 0) (sn0 : sn ≠ 0)
    (z yh z' yh' : ι) :
    ∑ x', ∑ y', coefOf A z yh y' x' * (t * ∑ x'', (∑ u,
        (nn⁻¹ * ((star (A x' yh) * B z' yh) * star (star (A x' u) * B z' u))) *
          ((sn * st)⁻¹ * star (Q2 x'' u))) *
        (nn⁻¹ * ((A x'' y' * star (B x'' yh')) * star (A z y' * star (B z yh'))))) =
      (st * sn⁻¹ * star (Q2 z yh)) * coefOf B z yh yh' z' := by
  have hn : nn ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set K : ℂ := nn⁻¹ * t * nn⁻¹ * (sn * st)⁻¹ * nn⁻¹ * (star (A z yh) * B z' yh * B z yh') with hK
  have term : ∀ x' y' x'' u, coefOf A z yh y' x' * (t *
      ((nn⁻¹ * ((star (A x' yh) * B z' yh) * star (star (A x' u) * B z' u))) *
          ((sn * st)⁻¹ * star (Q2 x'' u)) *
        (nn⁻¹ * ((A x'' y' * star (B x'' yh')) * star (A z y' * star (B z yh')))))) =
      K * ((star (A x' y') * A x' u) * ((star (B z' u) * star (Q2 x'' u)) * (A x'' y' * star (B x'' yh')))) := by
    intro x' y' x'' u
    have h1 := habs hA x' yh
    have h2 := habs hA z y'
    simp only [coefOf, star_mul', star_star, hK]
    simp only [RCLike.star_def] at h1 h2 ⊢
    linear_combination (nn⁻¹ * t * nn⁻¹ * (sn * st)⁻¹ * nn⁻¹ * (conj (A z yh) * B z' yh * B z yh') *
      (conj (A x' y') * A x' u) * (conj (B z' u) * conj (Q2 x'' u)) * (A x'' y' * conj (B x'' yh'))) *
      ((conj (A z y') * A z y') * h1 + h2)
  -- distribute the sums
  have lhs : ∑ x', ∑ y', coefOf A z yh y' x' * (t * ∑ x'', (∑ u,
        (nn⁻¹ * ((star (A x' yh) * B z' yh) * star (star (A x' u) * B z' u))) *
          ((sn * st)⁻¹ * star (Q2 x'' u))) *
        (nn⁻¹ * ((A x'' y' * star (B x'' yh')) * star (A z y' * star (B z yh'))))) =
      ∑ x', ∑ y', ∑ x'', ∑ u,
        K * ((star (A x' y') * A x' u) * ((star (B z' u) * star (Q2 x'' u)) * (A x'' y' * star (B x'' yh')))) := by
    refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x'' _ => Finset.sum_congr rfl fun u _ => term x' y' x'' u
  rw [lhs]
  -- the sum over `x'`: the columns of `A`
  have sx : ∀ y' x'' u, ∑ x', K * ((star (A x' y') * A x' u) * ((star (B z' u) * star (Q2 x'' u)) *
      (A x'' y' * star (B x'' yh')))) =
      if y' = u then K * nn * ((star (B z' u) * star (Q2 x'' u)) * (A x'' y' * star (B x'' yh'))) else 0 := by
    intro y' x'' u
    have e : ∀ x', K * ((star (A x' y') * A x' u) * ((star (B z' u) * star (Q2 x'' u)) *
        (A x'' y' * star (B x'' yh')))) = (star (A x' y') * A x' u) *
        (K * ((star (B z' u) * star (Q2 x'' u)) * (A x'' y' * star (B x'' yh')))) := fun x' => by ring
    simp_rw [e, ← Finset.sum_mul, hcol hA y' u]
    split_ifs <;> ring
  calc ∑ x', ∑ y', ∑ x'', ∑ u,
        K * ((star (A x' y') * A x' u) * ((star (B z' u) * star (Q2 x'' u)) * (A x'' y' * star (B x'' yh'))))
      = ∑ y', ∑ x'', ∑ u, ∑ x',
        K * ((star (A x' y') * A x' u) * ((star (B z' u) * star (Q2 x'' u)) * (A x'' y' * star (B x'' yh')))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x'' _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ y', ∑ x'', K * nn * ((star (B z' y') * star (Q2 x'' y')) * (A x'' y' * star (B x'' yh'))) := by
        refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x'' _ => ?_
        simp_rw [sx]
        rw [Finset.sum_ite_eq]
        simp
    _ = ∑ x'', K * nn * star (B x'' yh') * ∑ y', B x'' y' * star (B z' y') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x'' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [hAQB x'' y']
        have := uQ x'' y'
        linear_combination (K * nn * star (B z' y') * B x'' y' * star (B x'' yh')) * this
    _ = K * nn * nn * star (B z' yh') := by
        simp_rw [hrow hB]
        rw [Finset.sum_eq_single z' (fun x'' _ h => by simp [h]) (by simp)]
        simp only [ite_true]
        ring
    _ = _ := by
        have hsA : star (A z yh) = star (Q2 z yh) * star (B z yh) := by rw [hAQB, star_mul']
        rw [hK, hsA, ← hst]
        simp only [coefOf, RCLike.star_def]
        field_simp

section Rectprod

/-- The core of (14.rectprod): for Hadamard `A`, `B`, `E`, with `v^{AB}_{xz}(y) = conj A(x,y) B(z,y)`,
`P^{AE}_{zx} (ψ · χ) = ∑_{x'} (P^{AB}_{x'x} ψ) · (P^{BE}_{zx'} χ)`. -/
theorem rankOne_rectprod [Nonempty ι] {A B E : Matrix ι ι ℂ} (hB : B.IsHadamard) (z x : ι) (ψ χ : ι → ℂ) :
    rankOne (fun x z y => star (A x y) * E z y) z x *ᵥ (ψ * χ) =
      ∑ x', (rankOne (fun x z y => star (A x y) * B z y) x' x *ᵥ ψ) *
        (rankOne (fun x z y => star (B x y) * E z y) z x' *ᵥ χ) := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext y
  simp only [rankOne, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, Pi.smul_apply, Pi.mul_apply,
    smul_eq_mul, Finset.sum_apply, dotProduct, Pi.star_apply, star_mul', star_star]
  set m := (Fintype.card ι : ℂ)⁻¹
  have step1 : ∀ x', (m * ((∑ u, A x u * star (B x' u) * ψ u) * (star (A x y) * B x' y))) *
      (m * ((∑ w, B x' w * star (E z w) * χ w) * (star (B x' y) * E z y))) =
      (m * m * (star (A x y) * E z y)) * ((∑ u, A x u * star (B x' u) * ψ u) *
        (∑ w, B x' w * star (E z w) * χ w)) := by
    intro x'
    have h := habs hB x' y
    linear_combination (m * m * (star (A x y) * E z y) * ((∑ u, A x u * star (B x' u) * ψ u) *
        (∑ w, B x' w * star (E z w) * χ w))) * h
  have step2 : ∑ x', (∑ u, A x u * star (B x' u) * ψ u) * (∑ w, B x' w * star (E z w) * χ w) =
      (Fintype.card ι : ℂ) * ∑ u, A x u * star (E z u) * (ψ u * χ u) := by
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    have e : ∀ w, ∑ x', A x u * star (B x' u) * ψ u * (B x' w * star (E z w) * χ w) =
        (A x u * ψ u * star (E z w) * χ w) * ∑ x', star (B x' u) * B x' w := fun w => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [e, hcol hB u, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    ring
  simp_rw [step1]
  rw [← Finset.mul_sum, step2]
  simp only [m]
  field_simp

/-- **(14.rectprod), the rows**: `P^{(a,e)}_{zx}(ψ · χ) = ∑_{x'} (P^{(a,b)}_{x'x} ψ) · (P^{(b,e)}_{zx'} χ)`. -/
theorem Pab_rectprod [Nonempty ι] {C : Matrix ι ι ℂ} {b : ℤ} (hb : (pw C b).IsHadamard) (a e : ℤ)
    (z x : ι) (ψ χ : ι → ℂ) :
    Pab C a e z x *ᵥ (ψ * χ) = ∑ x', (Pab C a b x' x *ᵥ ψ) * (Pab C b e z x' *ᵥ χ) :=
  rankOne_rectprod hb z x ψ χ

/-- **(14.rectprod), the columns**:
`P'^{(a,e)}_{ŷy}(ψ · χ) = ∑_{y'} (P'^{(a,b)}_{y'y} ψ) · (P'^{(b,e)}_{ŷy'} χ)`. -/
theorem Pab'_rectprod [Nonempty ι] {C : Matrix ι ι ℂ} {b : ℤ} (hb : (pw C b).IsHadamard) (a e : ℤ)
    (yh y : ι) (ψ χ : ι → ℂ) :
    Pab' C a e yh y *ᵥ (ψ * χ) = ∑ y', (Pab' C a b y' y *ᵥ ψ) * (Pab' C b e yh y' *ᵥ χ) := by
  have e' : ∀ u v : ℤ, sigma C u v = fun x z w => star ((pw C u)ᴴ x w) * (pw C v)ᴴ z w := fun u v => by
    funext y yh x; simp [sigma, conjTranspose_apply]
  simp only [Pab', e']
  exact rankOne_rectprod hb.conjTranspose yh y ψ χ

end Rectprod

namespace SquareClasses

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl] {C : Matrix ι ι ℂ} (Q : SquareClasses C Cl)

theorem qv_eq' [Nonempty ι] (y : ι) : Q.qv y = Q.st • (Q.eWᴴ *ᵥ Pi.single y 1) := by
  unfold qv
  rw [Matrix.mul_assoc, Q.sq_adj_sq, ← Matrix.mul_assoc, Q.eW_iso, Matrix.one_mul]

theorem adj_projL [Nonempty ι] : Q.Sᴴ * (Q.eWL * Q.eWLᴴ) = Q.Sᴴ := by
  rw [← Q.sq_sq_adj, ← Matrix.mul_assoc, Q.sq_adj_sq, Q.proj_S_adj]

/-- **The numbers of (14.calib) in the colour coordinates**:
`⟨q_ŷ, L^{(a)}_{z'x'} R^{(a)}_{ŷ'y'} p_z⟩ = t (P^{(a,b)}_{z'x'} S^* P'^{(a,b)}_{ŷ'y'})(ŷ, z)`. -/
theorem inner_eq [Nonempty ι] (hC : C.IsHadamard) {N : ℕ} (hN : 0 < N) (roots : ∀ x y, C x y ^ N = 1)
    (chordR : ChordRows C Q.clR) (chordC : ChordCols C Q.clL) (a : ℤ) (cop : a.natAbs.Coprime N)
    (z yh z' x' yh' y' : ι) :
    star (Q.qv yh) ⬝ᵥ ((Q.Lsq a z' x' * Q.Rsq a yh' y') *ᵥ Q.pv z) =
      (Q.t : ℂ) * (Pab C a (a - 2) z' x' * Q.Sᴴ * Pab' C a (a - 2) yh' y') yh z := by
  set P := Pab C a (a - 2) z' x' with hP
  set P' := Pab' C a (a - 2) yh' y' with hP'
  have cP : Q.eW * Q.eWᴴ * P = P * (Q.eW * Q.eWᴴ) := by
    simp only [hP, Pab, rankOne, Matrix.mul_smul, Matrix.smul_mul]
    rw [commute_vecMulVec Q.eW Q.eW_iso _ (Q.rho_range hC hN roots chordR a cop x' z')]
  have cP' : Q.eWL * Q.eWLᴴ * P' = P' * (Q.eWL * Q.eWLᴴ) := by
    simp only [hP', Pab', rankOne, Matrix.mul_smul, Matrix.smul_mul]
    rw [commute_vecMulVec Q.eWL Q.eWL_iso _ (Q.sigma_range hC hN roots chordC a cop y' yh')]
  have k : ∀ {Z : Type} (M : Matrix ι Z ℂ), Q.eW * (Q.eWᴴ * (Q.Sᴴ * M)) = Q.Sᴴ * M := fun M => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Q.proj_S_adj]
  have A1 : Q.Lsq a z' x' * Q.Rsq a yh' y' = Q.eWᴴ * (P * Q.Sᴴ * P' * Q.S) * Q.eW := by
    simp only [Lsq, Rsq, T, conjTranspose_mul, Matrix.mul_assoc, k, hP, hP']
  have core : Q.eW * Q.eWᴴ * (P * Q.Sᴴ * P' * Q.S) * (Q.eW * Q.eWᴴ) * Q.Sᴴ = P * Q.Sᴴ * P' := by
    calc Q.eW * Q.eWᴴ * (P * Q.Sᴴ * P' * Q.S) * (Q.eW * Q.eWᴴ) * Q.Sᴴ
        = Q.eW * Q.eWᴴ * P * Q.Sᴴ * P' * (Q.S * ((Q.eW * Q.eWᴴ) * Q.Sᴴ)) := by
          simp only [Matrix.mul_assoc]
      _ = Q.eW * Q.eWᴴ * P * Q.Sᴴ * (P' * (Q.eWL * Q.eWLᴴ)) := by
          rw [Q.proj_S_adj, Q.sq_sq_adj]; simp only [Matrix.mul_assoc]
      _ = Q.eW * Q.eWᴴ * P * (Q.Sᴴ * (Q.eWL * Q.eWLᴴ)) * P' := by
          rw [← cP']; simp only [Matrix.mul_assoc]
      _ = P * ((Q.eW * Q.eWᴴ) * Q.Sᴴ) * P' := by
          rw [Q.adj_projL, cP]; simp only [Matrix.mul_assoc]
      _ = P * Q.Sᴴ * P' := by rw [Q.proj_S_adj]
  rw [Q.qv_eq', A1]
  unfold pv
  rw [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, star_mulVec, conjTranspose_conjTranspose,
    ← dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have : Q.eW * (Q.eWᴴ * (P * Q.Sᴴ * P' * Q.S) * Q.eW) * (Q.eWᴴ * Q.Sᴴ) =
      Q.eW * Q.eWᴴ * (P * Q.Sᴴ * P' * Q.S) * (Q.eW * Q.eWᴴ) * Q.Sᴴ := by
    simp only [Matrix.mul_assoc]
  rw [this, core, Pi.star_single, star_one, single_one_dotProduct, mulVec_single_one, col_apply,
    smul_eq_mul, smul_eq_mul, Q.star_st, ← mul_assoc, ← pow_two, Q.st_sq]

/-- **The identity (14.calib) for the range of the squares**, with `b = a - 2`. -/
theorem calibrated [Nonempty ι] (hC : C.IsHadamard) {N : ℕ} (hN : 0 < N) (roots : ∀ x y, C x y ^ N = 1)
    (chordR : ChordRows C Q.clR) (chordC : ChordCols C Q.clL) (a : ℤ) (cop : a.natAbs.Coprime N)
    (ha : (pw C a).IsHadamard) (hb : (pw C (a - 2)).IsHadamard) :
    Calibrated C a (a - 2) (Q.Lsq a) (Q.Rsq a) Q.pv Q.qv := by
  intro z yh z' yh'
  have uQ : ∀ x y, star (pw C 2 x y) * pw C 2 x y = 1 := fun x y => by
    rw [pw_apply, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, star_pow, ← mul_pow, habs hC x y,
      one_pow]
  have hAQB : ∀ x y, pw C a x y = pw C 2 x y * pw C (a - 2) x y := fun x y => by
    have u := habs hC x y
    have c0 : C x y ≠ 0 := by rintro h; rw [h] at u; simp at u
    rw [pw_apply, pw_apply, pw_apply, ← zpow_add₀ c0]
    ring_nf
  have core := calib_core (A := pw C a) (B := pw C (a - 2)) (Q2 := pw C 2) ha hb uQ hAQB Q.t Q.st sn
    Q.st_sq (sn_sq' (ι := ι)) Q.st_ne_zero (sn_ne_zero' (ι := ι)) z yh z' yh'
  rw [Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => by
    rw [Q.inner_eq hC hN roots chordR chordC a cop z yh z' x' yh' y'], Q.lam_eq hC z yh]
  convert core using 4 with x' _ y' _
  all_goals try rfl
  simp only [Matrix.mul_apply, Pab, Pab', rankOne, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
    conjTranspose_apply, S, rho, sigma, smul_eq_mul, star_mul', star_inv₀, star_sn (ι := ι), Q.star_st]

/-- **Lemma 14.15 (Step 2), the matrix form.** Let `C` be a Hadamard matrix whose entries are roots of
unity of order dividing `N`, with square classes `Q` (Lemma 14.12) and the chord test on rows and columns
(Lemma 9.8), let `a` and `a - 2` be prime to `N`. Then every `ρ_{xz}` lies in `W` or is orthogonal to it,
every `σ_{yŷ}` lies in `W_L` or is orthogonal to it; `L^{(a)}`, `R^{(a)}` are arrays of orthogonal
projections of `W` with sum `1` in every row and column; the unit vectors
`p_x = √t S^* e_x = n^{-1/2} ρ_{xx}` and `q_y = √t S^* S e_y = β_y e^{(-1)}_{clR y}` (defined without `a`)
are matched at `x` and at `y`, with `⟨q_y, p_x⟩ = √(t/n) conj C(x, y)^2 ≠ 0`, and (14.calib) holds. With
the relation (14.host) of the lemma on five wires, `W` with these passages runs from `a` to `a - 2`. -/
theorem squareRange [Nonempty ι] (hC : C.IsHadamard) {N : ℕ} (hN : 0 < N) (roots : ∀ x y, C x y ^ N = 1)
    (chordR : ChordRows C Q.clR) (chordC : ChordCols C Q.clL) (a : ℤ) (cop : a.natAbs.Coprime N)
    (cop' : (a - 2).natAbs.Coprime N) :
    (∀ x z, (Q.eW * Q.eWᴴ) *ᵥ rho C a (a - 2) x z = rho C a (a - 2) x z ∨ Q.eWᴴ *ᵥ rho C a (a - 2) x z = 0) ∧
    (∀ y yh, (Q.eWL * Q.eWLᴴ) *ᵥ sigma C a (a - 2) y yh = sigma C a (a - 2) y yh ∨
      Q.eWLᴴ *ᵥ sigma C a (a - 2) y yh = 0) ∧
    PassageArray (Q.Lsq a) ∧ PassageArray (Q.Rsq a) ∧
    (∀ x, Q.eW *ᵥ Q.pv x = Q.st • (Q.Sᴴ *ᵥ Pi.single x 1) ∧
      Q.eW *ᵥ Q.pv x = (sn (ι := ι))⁻¹ • rho C a (a - 2) x x) ∧
    (∀ y, Q.eW *ᵥ Q.qv y = Q.st • ((Q.Sᴴ * Q.S) *ᵥ Pi.single y 1) ∧
      Q.eW *ᵥ Q.qv y = Q.β y • Q.eW.col (Q.clR y)) ∧
    (∀ x, star (Q.pv x) ⬝ᵥ Q.pv x = 1) ∧ (∀ y, star (Q.qv y) ⬝ᵥ Q.qv y = 1) ∧
    (∀ x, Matched (Q.Lsq a) (Q.pv x) x) ∧ (∀ y, Matched (Q.Rsq a) (Q.qv y) y) ∧
    (∀ x y, star (Q.qv y) ⬝ᵥ Q.pv x = Q.st * (sn (ι := ι))⁻¹ * star (pw C 2 x y) ∧
      star (Q.qv y) ⬝ᵥ Q.pv x ≠ 0) ∧
    Calibrated C a (a - 2) (Q.Lsq a) (Q.Rsq a) Q.pv Q.qv ∧
    (FiveWireHost C a (Q.Lsq a) (Q.Rsq a) → RunsFrom C (Q.Lsq a) (Q.Rsq a) a (a - 2)) := by
  have ha := pw_isHadamard hC hN roots a cop
  have hb := pw_isHadamard hC hN roots (a - 2) cop'
  have hR := Q.Rsq_passageArray hC hN roots chordC a ha hb cop
  refine ⟨Q.rho_range hC hN roots chordR a cop, Q.sigma_range hC hN roots chordC a cop,
    Q.Lsq_passageArray hC hN roots chordR a ha hb cop, hR, fun x => ⟨?_, Q.eW_pv hC a x⟩,
    fun y => ⟨?_, ?_⟩, Q.pv_unit hC a ha hb, Q.qv_unit, Q.matched_L hC a ha hb, Q.matched_R hC a ha hb,
    fun x y => ⟨Q.lam_eq hC x y, Q.lam_ne_zero hC x y⟩, Q.calibrated hC hN roots chordR chordC a cop ha hb,
    fun host => runsFrom_of_matched host hR.herm (Q.matched_L hC a ha hb) (Q.matched_R hC a ha hb)
      (Q.lam_ne_zero hC) (Q.calibrated hC hN roots chordR chordC a cop ha hb)⟩
  · unfold pv
    rw [mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Q.proj_S_adj]
  · rw [Q.eW_qv, Q.sq_adj_sq]
  · rw [Q.qv_eq, mulVec_smul, mulVec_single_one]

/-- `p_I = S^* e^{(1)}_I`, in the basis `e^{(-1)}_J` of `W`. -/
def pI (I : Cl) : Cl → ℂ := Q.eWᴴ *ᵥ (Q.Sᴴ *ᵥ Q.eWL.col I)

theorem S_adj_scaled [Nonempty ι] (x : ι) :
    Q.st • (Q.Sᴴ *ᵥ Pi.single x 1) = star (Q.α x) • (Q.Sᴴ *ᵥ Q.eWL.col (Q.clL x)) := by
  funext y
  simp only [Pi.smul_apply, mulVec_single_one, col_apply, conjTranspose_apply, S, Matrix.smul_apply,
    smul_eq_mul, mulVec, dotProduct, eWL, Matrix.of_apply, Q.pw_two, star_mul', star_inv₀,
    star_sn (ι := ι), Q.star_st, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun x' hx' => by rw [(Finset.mem_filter.mp hx').2])]
  rw [Finset.sum_congr rfl (fun x' _ => show (sn (ι := ι) * Q.st)⁻¹ * (star (Q.α x') * star (Q.β y) *
      star (Q.K (Q.clL x) (Q.clR y))) * (Q.st⁻¹ * Q.α x') = (sn (ι := ι) * Q.st)⁻¹ * (star (Q.β y) *
      star (Q.K (Q.clL x) (Q.clR y))) * Q.st⁻¹ by
    linear_combination ((sn (ι := ι) * Q.st)⁻¹ * (star (Q.β y) * star (Q.K (Q.clL x) (Q.clR y))) * Q.st⁻¹) *
      Q.α_unit x')]
  rw [Finset.sum_const, Q.fibL, nsmul_eq_mul]
  have := Q.st_sq
  have hn := sn_ne_zero' (ι := ι)
  field_simp [Q.st_ne_zero]
  rw [this]
  ring

/-- **(14.pframe)**: `p_x = conj(α_x) p_{clL x}`. -/
theorem pframe_eq [Nonempty ι] (x : ι) : Q.pv x = star (Q.α x) • Q.pI (Q.clL x) := by
  unfold pv pI
  rw [← Matrix.mulVec_mulVec, ← mulVec_smul, Q.S_adj_scaled, mulVec_smul]

/-- **(14.pframe)**: the `p_I` are an orthonormal basis of `W` (orthonormal, as many as the classes). -/
theorem pI_orth [Nonempty ι] (I I' : Cl) : star (Q.pI I) ⬝ᵥ Q.pI I' = if I = I' then 1 else 0 := by
  have hT : Q.Tᴴ = Q.eWᴴ * Q.Sᴴ := by unfold T; rw [conjTranspose_mul]
  have e : ∀ J, Q.pI J = Q.Tᴴ *ᵥ Q.eWL.col J := fun J => by rw [hT, ← Matrix.mulVec_mulVec]; rfl
  have c : ∀ J, Q.eWL.col J = Q.eWL *ᵥ Pi.single J 1 := fun J => (mulVec_single_one _ _).symm
  rw [e, e, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, Matrix.mulVec_mulVec, Q.T_proj,
    c, c, Matrix.mulVec_mulVec, Matrix.mul_assoc, Q.eWL_iso, Matrix.mul_one,
    dot_isometry Q.eWL Q.eWL_iso, Pi.star_single, star_one, single_one_dotProduct, Pi.single_apply]

/-- **(14.pframe)**: `√(n/t) ⟨p_x, e^{(-1)}_J⟩ = α_x K(clL x, J)`. -/
theorem pframe_coord [Nonempty ι] (hC : C.IsHadamard) (x : ι) (J : Cl) :
    sn (ι := ι) / Q.st * star (Q.pv x J) = Q.α x * Q.K (Q.clL x) J := by
  have hr : rho C 1 (1 - 2) x x = fun y' => star (Q.β y') * star (Q.α x * Q.K (Q.clL x) (Q.clR y')) :=
    funext fun y' => by rw [Q.rho_eq hC 1 x x y', habs' hC x y', one_zpow, one_mul]
  have unit : ∀ y, star (star (Q.β y)) * star (Q.β y) = 1 := fun y => by
    rw [star_star, mul_comm]; exact Q.β_unit y
  rw [Q.pv_eq hC 1 x, hr, Pi.smul_apply, Q.eW_eq, Q.classMat_adj_mulVec Q.clR _ _ unit]
  rw [Finset.sum_congr rfl (fun y' hy' => by rw [(Finset.mem_filter.mp hy').2]), Finset.sum_const, Q.fibR,
    nsmul_eq_mul]
  have := Q.st_sq
  have hn := sn_ne_zero' (ι := ι)
  simp only [smul_eq_mul, star_mul', star_inv₀, star_sn (ι := ι), Q.star_st, star_star, star_natCast]
  field_simp [Q.st_ne_zero]
  rw [this]

end SquareClasses

end SymPlGH.Paper.StepsSquareRange
