module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.CentreSpider
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.AlgebraicBlocks

/-!
# The block units of an actual unital subalgebra are algebraic

Lemma 15.21 (the block units of `U` give a resolution, read over an
overfield of the record field).

The centre projection `Z = ∑ |ẑ_d⟩⟨ẑ_d|` is actual (`centre_actual`), hence algebraic. The matrices
of its columns are combinations `∑ c_y(d) z_d` of the block units; their self-adjoint and
skew-adjoint parts have algebraic entries and separate the blocks, so every block unit has
algebraic entries (`blocks_algebraic`, `blockUnits_algebraic`).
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

/-- The block units of a subalgebra form a family of orthogonal idempotents. -/
theorem IsBlocks.idem_family {t : Fin S.types} {U : Algebra.Super.GradedStarSub (sitePar S t)} {r : ℕ}
    {z : Fin r → SiteMat S t} (hz : IsBlocks U z) : IsIdemFamily z where
  mul d e := by
    by_cases h : d = e
    · subst h; simp [hz.idem]
    · simp [hz.orth d e h, h]
  sum := hz.sum

/-- The adjoint of a combination of block units is the conjugate combination. -/
theorem combo_conjTranspose {t : Fin S.types} {U : Algebra.Super.GradedStarSub (sitePar S t)} {r : ℕ}
    {z : Fin r → SiteMat S t} (hz : IsBlocks U z) (c : Fin r → ℂ) :
    (combo z c)ᴴ = combo z (fun d => star (c d)) := by
  unfold combo
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [conjTranspose_smul, hz.herm]

/-- Blocks separated by an arbitrary finite family of algebraic combinations are algebraic. -/
theorem blocks_algebraic_of_family {t : Fin S.types} {U : Algebra.Super.GradedStarSub (sitePar S t)}
    {r : ℕ} {z : Fin r → SiteMat S t} (hz : IsBlocks U z) {ι : Type} [Fintype ι]
    (c : ι → Fin r → ℂ) (hK : ∀ y, ∀ a b, IsAlgebraic ℚ (combo z (c y) a b))
    (sep : ∀ d e, d ≠ e → ∃ y, c y d ≠ c y e) (d : Fin r) :
    ∀ a b, IsAlgebraic ℚ (z d a b) := by
  classical
  let F := Algebra.Super.GoodField.algebraic
  -- self-adjoint and skew-adjoint parts, indexed by `ι ⊕ ι`, then by `Fin`
  let part : ι ⊕ ι → Fin r → ℂ := fun j => match j with
    | Sum.inl y => fun d => (c y d + star (c y d)) / 2
    | Sum.inr y => fun d => (c y d - star (c y d)) / (2 * Complex.I)
  let eqv := Fintype.equivFin (ι ⊕ ι)
  let a : Fin (Fintype.card (ι ⊕ ι)) → Fin r → ℂ := fun j => part (eqv.symm j)
  have realPart : ∀ j d, star (part j d) = part j d := by
    rintro (y | y) d
    · simp only [part, star_div₀, star_add, star_star, star_ofNat]; ring
    · simp only [part, star_div₀, star_sub, star_mul', Complex.star_def, Complex.conj_I,
        map_ofNat, Complex.conj_conj]
      field_simp; ring
  have hH : ∀ j, (combo z (a j))ᴴ = combo z (a j) := by
    intro j
    rw [combo_conjTranspose hz]
    congr 1; funext d; exact realPart _ d
  have hKg : ∀ y, Algebra.Super.KMat F (combo z (c y)) := fun y i j =>
    Algebra.Super.GoodField.mem_algebraic_iff.mpr (hK y i j)
  have hKa : ∀ j, Algebra.Super.KMat F (combo z (a j)) := by
    intro j
    have hstar : ∀ y, Algebra.Super.KMat F (combo z (fun d => star (c y d))) := by
      intro y; rw [← combo_conjTranspose hz]; exact (hKg y).conjTranspose
    have two : (2 : ℂ) ∈ F.K := by exact_mod_cast Algebra.Super.GoodField.natCast_mem F 2
    rcases h : eqv.symm j with y | y
    · have : combo z (a j) = (1 / 2 : ℂ) • (combo z (c y) + combo z (fun d => star (c y d))) := by
        simp only [a, h, part, combo, ← Finset.sum_add_distrib, Finset.smul_sum, ← add_smul,
          smul_smul]
        refine Finset.sum_congr rfl fun d _ => ?_
        congr 1; ring
      rw [this]
      exact ((hKg y).add (hstar y)).smul (F.K.div_mem F.K.one_mem two)
    · have : combo z (a j) = (1 / (2 * Complex.I) : ℂ) •
          (combo z (c y) - combo z (fun d => star (c y d))) := by
        simp only [a, h, part, combo, ← Finset.sum_sub_distrib, Finset.smul_sum, ← sub_smul,
          smul_smul]
        refine Finset.sum_congr rfl fun d _ => ?_
        congr 1; ring
      rw [this]
      exact ((hKg y).sub (hstar y)).smul
        (F.K.div_mem F.K.one_mem (F.K.mul_mem two F.I_mem))
  have sep' : ∀ d e, z d ≠ 0 → z e ≠ 0 → d ≠ e → ∃ j, a j d ≠ a j e := by
    intro d e _ _ hde
    obtain ⟨y, hy⟩ := sep d e hde
    by_contra hall
    push Not at hall
    apply hy
    have h1 := hall (eqv (Sum.inl y))
    have h2 := hall (eqv (Sum.inr y))
    simp only [a, Equiv.symm_apply_apply, part] at h1 h2
    have hI : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have e1 : c y d + star (c y d) = c y e + star (c y e) := by
      have := congrArg (· * 2) h1; simpa using this
    have e2 : c y d - star (c y d) = c y e - star (c y e) := by
      rw [div_eq_div_iff hI hI] at h2
      exact mul_right_cancel₀ hI h2
    linear_combination (e1 + e2) / 2
  intro i j
  exact Algebra.Super.GoodField.mem_algebraic_iff.mp
    (blocks_algebraic hz.idem_family a hH hKa sep' d i j)
/-- **The block units of an actual unital subalgebra have algebraic entries.** -/
theorem blockUnits_algebraic {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} {U : Algebra.Super.GradedStarSub (sitePar S t)}
    {Q : SiteMatrix ℂ S [t] [t]} (hQ : Q ∈ CActual C [t] [t])
    (hP : ProjectsOnto Q (Subalgebra.toSubmodule U.carrier)) {r : ℕ} {z : Fin r → SiteMat S t}
    (hz : IsBlocks U z) (d : Fin r) : ∀ a b, IsAlgebraic ℚ (z d a b) := by
  classical
  set Z := ∑ e, vecMulVec (unitVec z e) (star (unitVec z e)) with hZ
  have hZm : Z ∈ CActual C [t] [t] := centre_actual C hQ hP hz
  have Zfix : ∀ e, Z *ᵥ unitVec z e = unitVec z e := by
    intro e
    have := sum_rankOne_mulVec (unitVec z) hz.unitVec_orth (fun _ => 1) e
    simp only [one_smul] at this
    exact this
  have hZne : Z ≠ 0 := by
    intro h
    have := Zfix d
    rw [h, Matrix.zero_mulVec] at this
    exact unit_ne_zero (unitVec z) hz.unitVec_orth d this.symm
  have algZ := CActual.algebraic_of_idem C hZm (centre_idem hz) hZne
  let c : WordSiteIdx S [t] → Fin r → ℂ := fun y e =>
    star (unitVec z e y) * ((Real.sqrt (blockRank z e) : ℂ)⁻¹)
  have col : ∀ y, combo z (c y) = matOf fun w => Z w y := by
    intro y
    ext a b
    simp only [combo, c, matOf, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      hZ, vecMulVec_apply, Pi.star_apply, unitVec, Pi.smul_apply, vecOf]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  have colsum : ∀ v : WordSiteIdx S [t] → ℂ, matOf (Z *ᵥ v) = ∑ y, v y • matOf fun w => Z w y := by
    intro v
    ext a b
    simp [matOf, Matrix.mulVec, dotProduct, Matrix.sum_apply, mul_comm]
  refine blocks_algebraic_of_family hz c (fun y a b => ?_) ?_ d
  · rw [col y]; exact algZ _ _
  · intro d e hde
    by_contra hall
    push Not at hall
    have h1 : matOf (unitVec z d) = combo z (fun f => ∑ y, unitVec z d y * c y f) := by
      conv_lhs => rw [← Zfix d]
      rw [colsum]
      simp only [← col]
      unfold combo
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
    have h2 : matOf (unitVec z d) = combo z (fun f => if f = d then
        ((Real.sqrt (blockRank z d) : ℂ)⁻¹) else 0) := by
      rw [matOf_unitVec]
      unfold combo
      rw [Finset.sum_eq_single d]
      · simp
      · intro f _ hf; simp [hf]
      · simp
    have h3 := h2.symm.trans h1
    have cd := hz.idem_family.coeff_eq h3 d (hz.ne d)
    have ce := hz.idem_family.coeff_eq h3 e (hz.ne e)
    simp only [ite_true, Ne.symm hde, ite_false] at cd ce
    have : ∑ y, unitVec z d y * c y d = ∑ y, unitVec z d y * c y e :=
      Finset.sum_congr rfl fun y _ => by rw [hall y]
    rw [← cd, ← ce] at this
    exact sqrt_ne (hz.rank_pos d) (inv_eq_zero.mp this)

end Structure

end SymPlGH.Evaluation.Odd.Overlap
