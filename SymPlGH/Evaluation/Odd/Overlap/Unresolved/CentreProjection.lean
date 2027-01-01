module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.CentreBlocks

/-!
# The centre projection of an actual unital subalgebra is actual (Theorem 15.22)

Theorem 15.22.

For an actual projection `Q` onto a graded unital `*`-subalgebra `U` with block units `z_d`:

* the averaging `K = avgOp Q` multiplies every block unit by a positive constant `λ_d`
  (`avg_blockUnit`);
* `T = K Q = ∑_d λ_d |ẑ_d⟩⟨ẑ_d|` (`T_eq`), `ẑ_d = z_d / ‖z_d‖` (`unitVec`);
* by Lemma 13.1 (`eq_of_r1`) the `λ_d` are one constant, so `∑_d |ẑ_d⟩⟨ẑ_d|` is actual
  (`centre_actual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

variable {S : SiteAlphabet}

/-- The normalized vector of a block unit. -/
def unitVec {t : Fin S.types} {r : ℕ} (z : Fin r → SiteMat S t) (d : Fin r) : WordSiteIdx S [t] → ℂ :=
  ((Real.sqrt (blockRank z d) : ℂ)⁻¹) • vecOf (z d)

section

variable {t : Fin S.types} {U : Algebra.Super.GradedStarSub (sitePar S t)} {r : ℕ}
  {z : Fin r → SiteMat S t}

/-- The square root of a positive real is nonzero in `ℂ`. -/
theorem sqrt_ne {x : ℝ} (hx : 0 < x) : ((Real.sqrt x : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr hx).ne'

/-- The square root of a positive real squares to it in `ℂ`. -/
theorem sqrt_mul_self' {x : ℝ} (hx : 0 < x) :
    ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx.le]

/-- The inverse square root of a real is real. -/
theorem star_sqrt_inv (x : ℝ) : star (((Real.sqrt x : ℝ) : ℂ)⁻¹) = ((Real.sqrt x : ℝ) : ℂ)⁻¹ := by
  rw [star_inv₀]; simp

/-- The normalized block vectors are orthonormal. -/
theorem IsBlocks.unitVec_orth (hz : IsBlocks U z) (d e : Fin r) :
    star (unitVec z d) ⬝ᵥ unitVec z e = if d = e then 1 else 0 := by
  unfold unitVec
  rw [star_smul, star_sqrt_inv, smul_dotProduct, dotProduct_smul, ← trace_eq_dot, hz.herm,
    smul_eq_mul, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [hz.idem, hz.trace_eq]
    have hp := hz.rank_pos d
    field_simp
    rw [sq, sqrt_mul_self' hp]
  · rw [hz.orth d e h, trace_zero, mul_zero, mul_zero]

/-- The matrix of a normalized block vector is the block idempotent over the square root of its
    rank. -/
theorem matOf_unitVec (d : Fin r) :
    matOf (unitVec z d) = ((Real.sqrt (blockRank z d) : ℂ)⁻¹) • z d := by
  unfold unitVec
  ext a b; simp [matOf, vecOf]

end

/-- **The averaging multiplies each block unit by a positive constant.** -/
theorem avg_blockUnit {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} {U : Algebra.Super.GradedStarSub (sitePar S t)}
    {Q : SiteMatrix ℂ S [t] [t]} (hQ : Q ∈ CActual C [t] [t])
    (hP : ProjectsOnto Q (Subalgebra.toSubmodule U.carrier)) {r : ℕ} {z : Fin r → SiteMat S t}
    (hz : IsBlocks U z) :
    ∃ lam : Fin r → ℝ, (∀ e, 0 < lam e) ∧ ∀ e, actOn (avgOp Q) (z e) = (lam e : ℂ) • z e := by
  classical
  obtain ⟨k0, k1, b, pv, orth, hom, hsum, hv, hpv, horth, hspan⟩ := exists_basis_of_proj C U hQ hP
  set v : Fin k0 ⊕ Fin k1 → SiteMat S t := fun i => matOf (b i) with hv_def
  set s := Algebra.Super.avgL (sitePar S t) v pv 1 with hs_def
  have sU : s ∈ U.carrier := Algebra.Super.avgL_mem_A U v pv hv U.carrier.one_mem
  have sC : s ∈ Algebra.Super.gradedCommutant (sitePar S t) U.carrier :=
    Algebra.Super.avgL_mem U v pv hv hpv horth hspan 1
  obtain ⟨c, hc⟩ := hz.span s sU sC
  have s_eq : s = ∑ i, v i * (v i)ᴴ := by
    rw [hs_def, Algebra.Super.avgL_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : Algebra.Super.twist (sitePar S t) (pv i) 1 = 1 := by
      ext a b; rw [twist_apply]; by_cases h : a = b
      · subst h
        simp only [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul, mul_zero,
          Algebra.Super.sgn_zero, Matrix.one_apply_eq, mul_one]
      · simp [h]
    rw [this, Matrix.mul_one]
  have act : ∀ e, actOn (avgOp Q) (z e) = c e • z e := by
    intro e
    rw [actOn_avgOp b pv hom hsum]
    have h1 := Algebra.Super.avgL_mul_right U v pv hv hpv 1 (hz.central e)
    rw [Matrix.one_mul] at h1
    change Algebra.Super.avgL (sitePar S t) v pv (z e) = _
    rw [h1, ← hs_def, hc, Finset.sum_mul]
    rw [Finset.sum_eq_single e]
    · rw [Matrix.smul_mul, hz.idem]
    · intro d _ hd; rw [Matrix.smul_mul, hz.orth d e hd, smul_zero]
    · simp
  -- `tr(z_e s) = c_e tr(z_e)` and `tr(z_e s) = ∑ ‖z_e v_i‖²`
  have tr1 : ∀ e, (z e * s).trace = c e * (blockRank z e : ℂ) := by
    intro e
    rw [hc, hz.mul_sum, trace_smul, hz.trace_eq, smul_eq_mul]
  have tr2 : ∀ e, (z e * s).trace =
      ((∑ i, ∑ a, ∑ b', Complex.normSq ((z e * v i) b' a) : ℝ) : ℂ) := by
    intro e
    rw [s_eq, Matrix.mul_sum, trace_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have := trace_star_mul_self_eq (z e * v i)
    push_cast at this
    rw [← this, conjTranspose_mul, hz.herm]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (z e) (z e), hz.idem, trace_mul_comm ((v i)ᴴ), Matrix.mul_assoc]
  refine ⟨fun e => (∑ i, ∑ a, ∑ b', Complex.normSq ((z e * v i) b' a)) / blockRank z e,
    fun e => ?_, fun e => ?_⟩
  · refine div_pos ?_ (hz.rank_pos e)
    rcases (show 0 ≤ ∑ i, ∑ a, ∑ b', Complex.normSq ((z e * v i) b' a) from
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Complex.normSq_nonneg _).lt_or_eq with h | h
    · exact h
    · exfalso
      have zero : ∀ i, z e * v i = 0 := by
        intro i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)).mp h.symm i (Finset.mem_univ _)
        ext b' a
        have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Complex.normSq_nonneg _)).mp hi a (Finset.mem_univ _)
        have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp ha b'
          (Finset.mem_univ _)
        simpa using hb
      have all : ∀ x ∈ Submodule.span ℂ (Set.range v), z e * x = 0 := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx => obtain ⟨i, rfl⟩ := hx; exact zero i
        | zero => simp
        | add x y _ _ hx hy => rw [Matrix.mul_add, hx, hy, add_zero]
        | smul a x _ hx => rw [Matrix.mul_smul, hx, smul_zero]
      have one : z e * 1 = 0 := all 1 (by rw [hspan]; exact U.carrier.one_mem)
      exact hz.ne e (by rwa [Matrix.mul_one] at one)
  · rw [act]
    congr 1
    have hp := hz.rank_pos e
    have hp' : (blockRank z e : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [Complex.ofReal_div, eq_div_iff hp']
    exact (tr1 e).symm.trans (tr2 e)
/-- The action is additive in the operator. -/
theorem actOn_sum_left {t : Fin S.types} {ι : Type} [Fintype ι] (M : ι → SiteMatrix ℂ S [t] [t])
    (x : SiteMat S t) : actOn (∑ i, M i) x = ∑ i, actOn (M i) x := by
  ext a b
  simp only [actOn, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **`T = avgOp Q * Q` is `∑ λ_e |ẑ_e⟩⟨ẑ_e|`.** -/
theorem T_eq {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} {U : Algebra.Super.GradedStarSub (sitePar S t)}
    {Q : SiteMatrix ℂ S [t] [t]} (hQ : Q ∈ CActual C [t] [t])
    (hP : ProjectsOnto Q (Subalgebra.toSubmodule U.carrier)) {r : ℕ} {z : Fin r → SiteMat S t}
    (hz : IsBlocks U z) (lam : Fin r → ℝ)
    (hlam : ∀ e, actOn (avgOp Q) (z e) = (lam e : ℂ) • z e) :
    avgOp Q * Q = ∑ e, ((lam e : ℝ) : ℂ) • vecMulVec (unitVec z e) (star (unitVec z e)) := by
  classical
  obtain ⟨k0, k1, b, pv, orth, hom, hsum, hv, hpv, horth, hspan⟩ := exists_basis_of_proj C U hQ hP
  have Kh : (avgOp Q)ᴴ = avgOp Q := avgOp_herm C hQ hP (fun x hx => U.star_mem x hx)
  apply actOn_injective
  intro x
  rw [actOn_mul]
  set u := actOn Q x with hu
  have uU : u ∈ U.carrier := hP.2.2.1 x
  set y := actOn (avgOp Q) u with hy
  have yU : y ∈ U.carrier := by
    rw [hy, actOn_avgOp b pv hom hsum]
    exact Algebra.Super.avgL_mem_A U _ pv hv uU
  have yC : y ∈ Algebra.Super.gradedCommutant (sitePar S t) U.carrier := by
    rw [hy, actOn_avgOp b pv hom hsum]
    exact Algebra.Super.avgL_mem U _ pv hv hpv horth hspan u
  obtain ⟨a, ha⟩ := hz.span y yU yC
  -- the coefficients
  have coef : ∀ e, a e * (blockRank z e : ℂ) = (lam e : ℂ) * (z e * x).trace := by
    intro e
    have h1 : (z e * y).trace = a e * (blockRank z e : ℂ) := by
      rw [ha, hz.mul_sum, trace_smul, hz.trace_eq, smul_eq_mul]
    have h2 : (z e * y).trace = (lam e : ℂ) * (z e * u).trace := by
      conv_lhs => rw [← hz.herm e]
      rw [hy, trace_actOn_herm Kh, hlam, conjTranspose_smul, hz.herm, Matrix.smul_mul, trace_smul,
        smul_eq_mul]
      simp
    have h3 : (z e * u).trace = (z e * x).trace := by
      conv_lhs => rw [← hz.herm e]
      rw [hu, trace_actOn_herm hP.2.1, hP.2.2.2 _ (hz.mem e), hz.herm]
    rw [← h1, h2, h3]
  rw [ha, actOn_sum_left]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [actOn_smul_left, actOn_vecMulVec, matOf_unitVec, unitVec, star_smul, star_sqrt_inv,
    smul_dotProduct, ← trace_eq_dot, hz.herm, smul_smul, smul_smul, smul_eq_mul]
  have hp := hz.rank_pos e
  have hp' : (blockRank z e : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  congr 1
  rw [show a e = (lam e : ℂ) * (z e * x).trace / (blockRank z e : ℂ) from by
    rw [eq_div_iff hp', coef]]
  have hs := sqrt_mul_self' hp
  field_simp
  rw [← hs]; ring

/-- **The centre projection is actual** (for Lemma 15.21). -/
theorem centre_actual {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} {U : Algebra.Super.GradedStarSub (sitePar S t)}
    {Q : SiteMatrix ℂ S [t] [t]} (hQ : Q ∈ CActual C [t] [t])
    (hP : ProjectsOnto Q (Subalgebra.toSubmodule U.carrier)) {r : ℕ} {z : Fin r → SiteMat S t}
    (hz : IsBlocks U z) :
    (∑ e, vecMulVec (unitVec z e) (star (unitVec z e))) ∈ CActual C [t] [t] := by
  classical
  obtain ⟨lam, pos, hlam⟩ := avg_blockUnit C hQ hP hz
  have hT : avgOp Q * Q ∈ CActual C [t] [t] := by
    rw [← avgDiagram_eq]; exact CActual.mul_mem C (avgDiagram_mem C hQ) hQ
  have Teq := T_eq C hQ hP hz lam hlam
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    have h1 : (1 : SiteMat S t) = 0 := by rw [← hz.sum]; simp
    have hn : S.spin t = 0 := by
      by_contra h
      have := congrFun (congrFun h1 ⟨0, Nat.pos_of_ne_zero h⟩) ⟨0, Nat.pos_of_ne_zero h⟩
      simp at this
    have : (∑ e : Fin 0, vecMulVec (unitVec z e) (star (unitVec z e))) =
        (1 : SiteMatrix ℂ S [t] [t]) := by
      ext ⟨⟨a, _⟩, _⟩; exact absurd a.2 (by omega)
    rw [this]; exact CActual.one_mem C [t]
  · have d0 : Fin r := ⟨0, hr⟩
    have eq := eq_of_r1 C hT (unitVec z) hz.unitVec_orth lam pos Teq
    have hl0 : ((lam d0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pos d0).ne'
    have : (∑ e, vecMulVec (unitVec z e) (star (unitVec z e))) =
        ((lam d0 : ℝ) : ℂ)⁻¹ • (avgOp Q * Q) := by
      rw [Teq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [smul_smul, eq e d0, inv_mul_cancel₀ hl0, one_smul]
    rw [this]
    exact CActual.smul_mem C hT (inv_ne_zero hl0)

end Structure

end SymPlGH.Evaluation.Odd.Overlap
