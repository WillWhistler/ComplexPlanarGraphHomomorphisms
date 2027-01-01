module

public import SymPlGH.Evaluation.Odd.Selection.BlockUnits
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Equal block dimension and the permutation of the blocks (Lemma 15.17)

See Lemma 15.17.

The route differs from the text, which uses the super fibre functor and the powers rule.
Here the dimension is read off traces:

* an orthonormal basis of `B = ⊕_a M_{d_a} ⊗ 1_{m_a}` gives the Gram operator
  `∑ bᴴ b = ∑_a (d_a/m_a) p_a`; by the grading by positions it is the scalar `s^{-1}`, so `s^{-1} m_a = d_a`
  (`gramScalar_mul_m`);
* `θ_g(p_a)` is a block unit `p_{σ_g a}` (`theta_blockUnit`), and `θ_g` keeps traces
  (`trace_theta`), so `d_{σ_g a} m_{σ_g a} = d_a m_a`, whence `d_{σ_g a} = d_a`;
* when a central element of `C` in the vacuum is a scalar (`Factor`), `σ` is transitive
  (`blockMove_surjective`): the sum `∑_g θ_g(p_a)` is central in `C`, hence a scalar, and it is nonzero
  on every block.

Under `Factor` every block has the same dimension (`blockDim_eq`), and `vacuum_blocks` is Lemma 15.17 in the
form used by the comparison code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix SymPlGH.CopyPartition
open scoped BigOperators

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

/-! ### An orthonormal basis of the vacuum -/

/-- `m_a^{-1/2}`. -/
def vacScale (a : Fin A.vacuumChart.r) : ℂ := ((Real.sqrt (A.vacuumChart.m a))⁻¹ : ℝ)

/-- The vacuum scale squared times the multiplicity is one. -/
theorem vacScale_sq (a : Fin A.vacuumChart.r) :
    A.vacScale a * A.vacScale a * (A.vacuumChart.m a : ℂ) = 1 := by
  have hm : (0 : ℝ) < A.vacuumChart.m a := by exact_mod_cast A.vacuumChart.m_pos a
  have e : (Real.sqrt (A.vacuumChart.m a))⁻¹ * (Real.sqrt (A.vacuumChart.m a))⁻¹ *
      (A.vacuumChart.m a : ℝ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hm.le, inv_mul_cancel₀ hm.ne']
  have := congrArg (fun t : ℝ => (t : ℂ)) e
  push_cast at this
  simpa [vacScale] using this

/-- The vacuum scale is real. -/
theorem star_vacScale (a : Fin A.vacuumChart.r) : star (A.vacScale a) = A.vacScale a :=
  Complex.conj_ofReal _

/-- The orthonormal basis `m_a^{-1/2} ρ(E^a_{uv})` of the vacuum. -/
def vacFrame (k : Σ a : Fin A.vacuumChart.r, Fin (A.vacuumChart.d a) × Fin (A.vacuumChart.d a)) :
    Matrix A.ι A.ι ℂ :=
  A.vacScale k.1 • A.blockMap k.1 (single k.2.1 k.2.2 1)

/-- The adjoint of a vacuum frame element is the scaled block map of the transposed matrix unit. -/
theorem vacFrame_star (k : Σ a : Fin A.vacuumChart.r, Fin (A.vacuumChart.d a) × Fin (A.vacuumChart.d a)) :
    (A.vacFrame k)ᴴ = A.vacScale k.1 • A.blockMap k.1 (single k.2.2 k.2.1 1) := by
  rw [vacFrame, conjTranspose_smul, star_vacScale, blockMap_star, conjTranspose_single, star_one]

/-- The vacuum frame is a Parseval frame of the grade zero part. -/
theorem vacFrame_isParseval : IsParsevalFrame (A.part 0) A.vacFrame := by
  refine ⟨fun k => (A.part 0).smul_mem _ (A.blockMap_mem _ _), fun x hx => ?_⟩
  obtain ⟨X, rfl⟩ := A.vacuumChart.surj x hx
  have coeff (k : Σ a : Fin A.vacuumChart.r, Fin (A.vacuumChart.d a) × Fin (A.vacuumChart.d a)) :
      ((A.vacFrame k)ᴴ * A.vacuumChart.rho X).trace • A.vacFrame k =
        A.blockMap k.1 (single k.2.1 k.2.2 (X k.1 k.2.1 k.2.2)) := by
    rw [vacFrame_star, smul_mul, blockMap_mul_rho, trace_smul, trace_blockMap, trace_single_mul,
      vacFrame, smul_smul, one_smul, ← map_smul, smul_single, smul_eq_mul, mul_one]
    congr 2
    have := A.vacScale_sq k.1
    linear_combination (X k.1 k.2.1 k.2.2) * this
  simp only [coeff]
  rw [Fintype.sum_sigma, A.rho_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  dsimp only
  conv_lhs => rw [matrix_eq_sum_single (X a)]
  simp only [map_sum]

/-- The Gram sum of the vacuum frame is a combination of the block units. -/
theorem vacFrame_gram :
    ∑ k, (A.vacFrame k)ᴴ * A.vacFrame k =
      ∑ a, (A.vacScale a * A.vacScale a * (A.vacuumChart.d a : ℂ)) • A.blockUnit a := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  have term (u v : Fin (A.vacuumChart.d a)) :
      (A.vacFrame ⟨a, (u, v)⟩)ᴴ * A.vacFrame ⟨a, (u, v)⟩ =
        (A.vacScale a * A.vacScale a) • A.blockMap a (single v v 1) := by
    rw [vacFrame_star, vacFrame]
    dsimp only
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← blockMap_mul, single_mul_single_same, one_mul]
  rw [Fintype.sum_prod_type]
  simp only [term]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum, ← map_sum,
    sum_single_one, ← blockUnit, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  ring

/-- **(Lemma 15.17), first step.** `s^{-1} m_a = d_a`: the coisometry of `μ_{0,0}` forces the
weight of every block to be proportional to its dimension. -/
theorem gramScalar_mul_m (a : Fin A.vacuumChart.r) :
    (A.gramScalar : ℂ) * (A.vacuumChart.m a : ℂ) = A.vacuumChart.d a := by
  have h := gram_indep (A.frame_isParseval 0) A.vacFrame_isParseval
  rw [(A.frame 0).gram, vacFrame_gram] at h
  have h2 := congrArg (· * A.blockUnit a) h
  simp only [smul_mul, one_mul, Finset.sum_mul] at h2
  rw [Finset.sum_eq_single a, A.blockUnit_idem] at h2
  · have h3 : ((A.gramScalar : ℂ) - A.vacScale a * A.vacScale a * (A.vacuumChart.d a : ℂ)) •
        A.blockUnit a = 0 := by rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp h3 with h4 | h4
    · have hs := A.vacScale_sq a
      linear_combination (A.vacuumChart.m a : ℂ) * h4 + (A.vacuumChart.d a : ℂ) * hs
    · exact absurd h4 (A.blockUnit_ne_zero a)
  · intro b _ hb
    rw [A.blockUnit_orth hb, smul_zero]
  · simp

/-! ### The moves of the block units -/

/-- Distinct blocks have distinct block units. -/
theorem blockUnit_injective : Function.Injective A.blockUnit := by
  intro a b h
  by_contra hab
  have := A.blockUnit_orth hab
  rw [h, A.blockUnit_idem] at this
  exact A.blockUnit_ne_zero b this

/-- Central elements are closed under addition. -/
theorem central_add {x y : Matrix A.ι A.ι ℂ} (hx : A.grading.Central x) (hy : A.grading.Central y) :
    A.grading.Central (x + y) :=
  ⟨(A.part 0).add_mem hx.1 hy.1, fun c hc => by rw [add_mul, mul_add, hx.2 c hc, hy.2 c hc]⟩

/-- Central elements are closed under finite sums. -/
theorem central_sum {κ : Type} (s : Finset κ) (f : κ → Matrix A.ι A.ι ℂ)
    (hf : ∀ k, A.grading.Central (f k)) : A.grading.Central (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨(A.part 0).zero_mem, fun c _ => by simp⟩
  | insert k s hk ih => rw [Finset.sum_insert hk]; exact A.central_add (hf k) ih

/-- A central idempotent is `0` or `p_b` on every block. -/
theorem central_idem_mul_blockUnit {e : Matrix A.ι A.ι ℂ} (he : A.grading.Central e)
    (idem : e * e = e) (b : Fin A.vacuumChart.r) :
    e * A.blockUnit b = 0 ∨ e * A.blockUnit b = A.blockUnit b := by
  obtain ⟨t, rfl⟩ := A.central_eq_sum he
  have mulb (s : Fin A.vacuumChart.r → ℂ) :
      (∑ a, s a • A.blockUnit a) * A.blockUnit b = s b • A.blockUnit b := by
    rw [Finset.sum_mul, Finset.sum_eq_single b]
    · rw [smul_mul, A.blockUnit_idem]
    · intro c _ hc; rw [smul_mul, A.blockUnit_orth hc, smul_zero]
    · simp
  have h := congrArg (· * A.blockUnit b) idem
  simp only [mul_assoc, mulb] at h
  rw [Matrix.mul_smul, mulb, smul_smul] at h
  have h2 : (t b * t b - t b) • A.blockUnit b = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · have : t b = 0 ∨ t b = 1 := by
      have : t b * (t b - 1) = 0 := by linear_combination h3
      rcases mul_eq_zero.mp this with h4 | h4
      · exact Or.inl h4
      · exact Or.inr (by linear_combination h4)
    rcases this with h4 | h4
    · left; rw [mulb, h4, zero_smul]
    · right; rw [mulb, h4, one_smul]
  · exact absurd h3 (A.blockUnit_ne_zero b)

/-- Every matrix is the sum of its products with the block units. -/
theorem eq_sum_mul_blockUnit (e : Matrix A.ι A.ι ℂ) : e = ∑ b, e * A.blockUnit b := by
  rw [← Finset.mul_sum, A.sum_blockUnit, mul_one]

/-- `θ_g θ_{-g} = id`. -/
theorem theta_theta_neg (g : A.G) {p : Matrix A.ι A.ι ℂ} (hp : A.grading.Central p) :
    (A.split g).theta ((A.split (-g)).theta p) = p := by
  rw [Grading.Split.theta_comp]
  exact Grading.theta_of_grade_eq_zero (add_neg_cancel g) _ hp

/-- The actions of `-g` and `g` on central elements are inverse. -/
theorem theta_neg_theta (g : A.G) {p : Matrix A.ι A.ι ℂ} (hp : A.grading.Central p) :
    (A.split (-g)).theta ((A.split g).theta p) = p := by
  rw [Grading.Split.theta_comp]
  exact Grading.theta_of_grade_eq_zero (neg_add_cancel g) _ hp

/-- The action of `g` sends zero to zero. -/
theorem theta_zero' (g : A.G) : (A.split g).theta 0 = 0 := by
  simp [Grading.Split.theta]

/-- A nonzero central idempotent below `p_a` is `p_a`. -/
theorem eq_blockUnit_of_le {f : Matrix A.ι A.ι ℂ} (hf : A.grading.Central f) (idem : f * f = f)
    (ne : f ≠ 0) {a : Fin A.vacuumChart.r} (le : A.blockUnit a * f = f) : f = A.blockUnit a := by
  have hcomm : f * A.blockUnit a = A.blockUnit a * f := hf.2 _ (A.blockUnit_mem a)
  rcases A.central_idem_mul_blockUnit hf idem a with h | h
  · exfalso; apply ne; rw [← le, ← hcomm, h]
  · rw [← le, ← hcomm, h]

/-- **(Lemma 15.17).** `θ_g(p_a)` is a block unit. -/
theorem theta_blockUnit (g : A.G) (a : Fin A.vacuumChart.r) :
    ∃ b, (A.split g).theta (A.blockUnit a) = A.blockUnit b := by
  set e := (A.split g).theta (A.blockUnit a) with he
  have pa := A.blockUnit_central a
  have ce : A.grading.Central e := (A.split g).theta_central pa
  have ie : e * e = e := (A.split g).theta_idempotent pa (A.blockUnit_idem a)
  have ne : e ≠ 0 := by
    intro h0
    have := A.theta_neg_theta g pa
    rw [← he, h0, theta_zero'] at this
    exact A.blockUnit_ne_zero a this.symm
  -- the blocks fixed by `e`
  have exists_b : ∃ b, e * A.blockUnit b = A.blockUnit b := by
    by_contra hno
    push Not at hno
    apply ne
    rw [A.eq_sum_mul_blockUnit e]
    refine Finset.sum_eq_zero fun b _ => ?_
    rcases A.central_idem_mul_blockUnit ce ie b with h | h
    · exact h
    · exact absurd h (hno b)
  obtain ⟨b, hb⟩ := exists_b
  -- `θ_{-g}` of a block fixed by `e` is `p_a`
  have back (c : Fin A.vacuumChart.r) (hc : e * A.blockUnit c = A.blockUnit c) :
      (A.split (-g)).theta (A.blockUnit c) = A.blockUnit a := by
    have pc := A.blockUnit_central c
    set f := (A.split (-g)).theta (A.blockUnit c)
    have cf : A.grading.Central f := (A.split (-g)).theta_central pc
    have idf : f * f = f := (A.split (-g)).theta_idempotent pc (A.blockUnit_idem c)
    have nf : f ≠ 0 := by
      intro h0
      have := A.theta_theta_neg g pc
      rw [show (A.split (-g)).theta (A.blockUnit c) = 0 from h0, theta_zero'] at this
      exact A.blockUnit_ne_zero c this.symm
    have le : A.blockUnit a * f = f := by
      have := (A.split (-g)).theta_mul ce (b' := A.blockUnit c)
      rw [hc, A.theta_neg_theta g pa] at this
      exact this.symm
    exact A.eq_blockUnit_of_le cf idf nf le
  refine ⟨b, ?_⟩
  rw [A.eq_sum_mul_blockUnit e, Finset.sum_eq_single b]
  · exact hb
  · intro c _ hcb
    rcases A.central_idem_mul_blockUnit ce ie c with h | h
    · exact h
    · exfalso
      have orth := (A.split (-g)).theta_orthogonal (A.blockUnit_central b) (A.blockUnit_orth (Ne.symm hcb))
      rw [back b hb, back c h, A.blockUnit_idem] at orth
      exact A.blockUnit_ne_zero a orth
  · simp

/-- The permutation `σ_g` of the blocks: `θ_g(p_a) = p_{σ_g a}`. -/
def blockMove (g : A.G) (a : Fin A.vacuumChart.r) : Fin A.vacuumChart.r :=
  Classical.choose (A.theta_blockUnit g a)

/-- The action of `g` permutes the block units. -/
theorem theta_blockUnit_eq (g : A.G) (a : Fin A.vacuumChart.r) :
    (A.split g).theta (A.blockUnit a) = A.blockUnit (A.blockMove g a) :=
  Classical.choose_spec (A.theta_blockUnit g a)

/-- The zero grade fixes every block. -/
theorem blockMove_zero (a : Fin A.vacuumChart.r) : A.blockMove 0 a = a := by
  apply A.blockUnit_injective
  rw [← theta_blockUnit_eq]
  exact (A.split 0).theta_zero_grade (A.blockUnit_central a)

/-- **(Lemma 15.17).** `σ_g σ_h = σ_{g+h}`. -/
theorem blockMove_add (g h : A.G) (a : Fin A.vacuumChart.r) :
    A.blockMove g (A.blockMove h a) = A.blockMove (g + h) a := by
  apply A.blockUnit_injective
  rw [← theta_blockUnit_eq, ← theta_blockUnit_eq, ← theta_blockUnit_eq, Grading.Split.theta_comp]
  exact Grading.Split.theta_indep _ _ (A.blockUnit_central a)

/-- The action of `g` is additive over finite sums. -/
theorem theta_sum (g : A.G) {κ : Type} [Fintype κ] (f : κ → Matrix A.ι A.ι ℂ) :
    (A.split g).theta (∑ k, f k) = ∑ k, (A.split g).theta (f k) := by
  simp only [Grading.Split.theta, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- An element commuting with all graded parts commutes with the algebra `C`. -/
theorem commute_C_of {z : Matrix A.ι A.ι ℂ} (hz : ∀ g, ∀ c ∈ A.part g, z * c = c * z)
    (c : Matrix A.ι A.ι ℂ) (hc : c ∈ A.C) : z * c = c * z := by
  refine Submodule.iSup_induction A.part (motive := fun c => z * c = c * z) hc ?_ ?_ ?_
  · exact fun g c hc => hz g c hc
  · simp
  · intro x y hx hy; rw [mul_add, add_mul, hx, hy]

/-- **(Lemma 15.17).** On one common unit component the blocks form one orbit. -/
theorem blockMove_surjective (hfac : A.Factor) (a b : Fin A.vacuumChart.r) : ∃ g, A.blockMove g a = b := by
  set z := ∑ g, A.blockUnit (A.blockMove g a) with hz
  have cz : A.grading.Central z := A.central_sum _ _ fun g => A.blockUnit_central _
  have invariant (h : A.G) : (A.split h).theta z = z := by
    rw [hz, theta_sum]
    simp only [theta_blockUnit_eq, blockMove_add]
    exact Fintype.sum_equiv (Equiv.addLeft h) _ _ (fun g => rfl)
  have comm : ∀ c ∈ A.C, z * c = c * z := by
    refine A.commute_C_of fun h c hc => ?_
    rw [(A.split h).mul_eq_theta_mul cz hc, invariant]
  obtain ⟨t, ht⟩ := hfac z cz.1 comm
  have count (c : Fin A.vacuumChart.r) :
      A.blockUnit c * z = ((Finset.univ.filter fun g => A.blockMove g a = c).card : ℂ) •
        A.blockUnit c := by
    rw [hz, Finset.mul_sum]
    have term (g : A.G) : A.blockUnit c * A.blockUnit (A.blockMove g a) =
        if A.blockMove g a = c then A.blockUnit c else 0 := by
      split_ifs with h
      · rw [h, A.blockUnit_idem]
      · exact A.blockUnit_orth (Ne.symm h)
    simp only [term]
    rw [← Finset.sum_filter, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  by_contra hno
  push Not at hno
  have empty : (Finset.univ.filter fun g => A.blockMove g a = b) = ∅ :=
    Finset.filter_false_of_mem fun g _ => hno g
  have hb := count b
  rw [empty, Finset.card_empty, Nat.cast_zero, zero_smul, ht, Matrix.mul_smul, mul_one] at hb
  have t0 : t = 0 := by
    rcases smul_eq_zero.mp hb with h | h
    · exact h
    · exact absurd h (A.blockUnit_ne_zero b)
  have ha := count a
  rw [ht, t0, zero_smul, mul_zero] at ha
  have pos : 0 < (Finset.univ.filter fun g => A.blockMove g a = a).card :=
    Finset.card_pos.mpr ⟨0, by simp [blockMove_zero]⟩
  rcases smul_eq_zero.mp ha.symm with h | h
  · exact absurd (by exact_mod_cast h) pos.ne'
  · exact A.blockUnit_ne_zero a h

/-- **(Lemma 15.17).** All blocks of the vacuum have one dimension. -/
theorem blockDim_eq (hfac : A.Factor) (a b : Fin A.vacuumChart.r) : A.vacuumChart.d a = A.vacuumChart.d b := by
  obtain ⟨g, rfl⟩ := A.blockMove_surjective hfac a b
  have tr := A.trace_theta g (A.blockUnit a)
  rw [theta_blockUnit_eq, trace_blockUnit, trace_blockUnit] at tr
  have hs : (A.gramScalar : ℂ) ≠ 0 := by exact_mod_cast A.gramScalar_pos.ne'
  have e1 := A.gramScalar_mul_m a
  have e2 := A.gramScalar_mul_m (A.blockMove g a)
  have sq : ((A.vacuumChart.d (A.blockMove g a) * A.vacuumChart.d (A.blockMove g a) : ℕ) : ℂ) =
      ((A.vacuumChart.d a * A.vacuumChart.d a : ℕ) : ℂ) := by
    push_cast
    linear_combination (A.gramScalar : ℂ) * tr - (A.vacuumChart.d (A.blockMove g a) : ℂ) * e2 +
      (A.vacuumChart.d a : ℂ) * e1
  exact (Nat.mul_self_inj.mp (by exact_mod_cast sq)).symm

/-- All blocks have one multiplicity on `S`. -/
theorem blockMult_eq (hfac : A.Factor) (a b : Fin A.vacuumChart.r) : A.vacuumChart.m a = A.vacuumChart.m b := by
  have hs : (A.gramScalar : ℂ) ≠ 0 := by exact_mod_cast A.gramScalar_pos.ne'
  have e1 := A.gramScalar_mul_m a
  have e2 := A.gramScalar_mul_m b
  rw [A.blockDim_eq hfac a b, ← e2] at e1
  exact_mod_cast mul_left_cancel₀ hs e1

/-- The block units all have the same trace (rank on `S`). -/
theorem trace_blockUnit_eq (hfac : A.Factor) (a b : Fin A.vacuumChart.r) :
    (A.blockUnit a).trace = (A.blockUnit b).trace := by
  rw [trace_blockUnit, trace_blockUnit, A.blockDim_eq hfac a b, A.blockMult_eq hfac a b]

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
