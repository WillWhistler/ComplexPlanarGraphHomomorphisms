module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.CommutantActual

/-!
# The actual projection onto a graded commutant

See Section 15.

* `actOn_avgOp`: on a homogeneous orthonormal basis `v` of the range of `Q`, the actual operator
  `avgOp Q` acts as the averaging `Algebra.Super.avgL`.
* `commutant_projection`: for an actual orthogonal projection `Q` onto a graded-simple graded unital
  `*`-subalgebra `A` of the site, a positive multiple of `avgOp Q` is an actual orthogonal
  projection onto the graded commutant of `A`.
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

/-- The entry of the parity twist by `e` of a site matrix `x` at `(r, s)` is `sgn (e * (par r + par
    s)) * x r s`. -/
theorem twist_apply {t : Fin S.types} (e : ZMod 2) (x : SiteMat S t) (r s : Fin (S.spin t)) :
    Algebra.Super.twist (sitePar S t) e x r s =
      Algebra.Super.sgn (e * (sitePar S t r + sitePar S t s)) * x r s := by
  unfold Algebra.Super.twist
  rcases Algebra.Super.zmod2_cases e with rfl | rfl
  · simp [Algebra.Super.sgn_zero]
  · simp [Algebra.Super.gradingOp_conj_apply]

/-- **The actual averaging operator is the averaging map** of a homogeneous orthonormal basis. -/
theorem actOn_avgOp {t : Fin S.types} {Q : SiteMatrix ℂ S [t] [t]} {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (b : ι → WordSiteIdx S [t] → ℂ) (pv : ι → ZMod 2)
    (hom : ∀ i y, b i y ≠ 0 → wordParity S y = pv i)
    (hsum : Q = ∑ i, vecMulVec (b i) (star (b i))) (x : SiteMat S t) :
    actOn (avgOp Q) x = Algebra.Super.avgL (sitePar S t) (fun i => matOf (b i)) pv x := by
  ext p q
  rw [Algebra.Super.avgL_apply]
  simp only [actOn, avgOp, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
    conjTranspose_apply, matOf, twist_apply]
  rw [sum_word1, Fintype.sum_prod_type]
  rw [hsum]
  simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
  -- LHS: `∑ r, ∑ s, ∑ i`; RHS: `∑ i, ∑ s, ∑ r`
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : b i ((p, r), ()) = 0
  · simp [h]
  · have hp := hom i _ h
    simp only [wordParity, siteParity, add_zero] at hp
    rw [sgn_eq_super, ← hp]
    simp only [siteParity, sitePar]
    ring_nf

/-- A sum of rank-one maps `b b*` applied to `w` expands in the `b i`. -/
theorem sum_vecMulVec_mulVec {ι W : Type} [Fintype ι] [Fintype W] (b : ι → W → ℂ) (w : W → ℂ) :
    (∑ i, vecMulVec (b i) (star (b i))) *ᵥ w = ∑ i, (star (b i) ⬝ᵥ w) • b i := by
  rw [Matrix.sum_mulVec]
  simp only [vecMulVec_mulVec, op_smul_eq_smul]

/-- **The projection onto the graded commutant is actual** (for Lemma 15.21). -/
theorem commutant_projection {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} (A : Algebra.Super.GradedStarSub (sitePar S t))
    (hA : Algebra.Super.GradedSimple A) {Q : SiteMatrix ℂ S [t] [t]} (hQ : Q ∈ CActual C [t] [t])
    (hP : ProjectsOnto Q (Subalgebra.toSubmodule A.carrier)) :
    ∃ Q' ∈ CActual C [t] [t],
      ProjectsOnto Q' (Submodule.span ℂ (Algebra.Super.gradedCommutant (sitePar S t) A.carrier)) := by
  classical
  rcases Nat.eq_zero_or_pos (S.spin t) with hn | hn
  · have sub : Subsingleton (SiteMat S t) := by
      constructor; intro x y; ext a; exact absurd a.2 (by omega)
    refine ⟨Q, hQ, hP.1, hP.2.1, fun x => ?_, fun x _ => Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (actOn Q x) 0]; exact Submodule.zero_mem _
  have a0 : Fin (S.spin t) := ⟨0, hn⟩
  obtain ⟨idem, herm, into, fix⟩ := hP
  obtain ⟨k0, k1, b, orth, hom, -, hsum⟩ := exists_homBasis C hQ idem herm
  set pv : Fin k0 ⊕ Fin k1 → ZMod 2 := Sum.elim (fun _ => 0) (fun _ => 1) with hpv_def
  set v : Fin k0 ⊕ Fin k1 → SiteMat S t := fun i => matOf (b i) with hv_def
  have Qb : ∀ i, Q *ᵥ b i = b i := by
    intro i
    rw [hsum, sum_vecMulVec_mulVec]
    simp only [orth]
    simp [Finset.sum_ite_eq']
  have hv : ∀ i, v i ∈ A.carrier := by
    intro i
    have : actOn Q (v i) = v i := by
      rw [actOn_eq_matOf]
      change matOf (Q *ᵥ vecOf (matOf (b i))) = matOf (b i)
      rw [vecOf_matOf, Qb]
    rw [← this]; exact into _
  have hpv : ∀ i, Algebra.Super.IsHom (sitePar S t) (pv i) (v i) := by
    intro i a c h
    have := hom i ((a, c), ()) h
    simp only [wordParity, siteParity, add_zero] at this
    exact this
  have horth : ∀ i j, ((v i)ᴴ * v j).trace = if i = j then 1 else 0 := by
    intro i j; rw [hv_def]; simp only; rw [trace_matOf, orth]
  have hspan : Submodule.span ℂ (Set.range v) = Subalgebra.toSubmodule A.carrier := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hv i
    · intro x hx
      rw [← fix x hx, actOn_eq_matOf]
      change matOf (Q *ᵥ vecOf x) ∈ _
      rw [hsum, sum_vecMulVec_mulVec, matOf_sum]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  set c : ℂ := (Fintype.card (Fin k0 ⊕ Fin k1) : ℂ) / (S.spin t : ℂ) with hc_def
  have hn0 : (S.spin t : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcard : Fintype.card (Fin k0 ⊕ Fin k1) ≠ 0 := by
    intro h0
    have hemp : IsEmpty (Fin k0 ⊕ Fin k1) := Fintype.card_eq_zero_iff.mp h0
    have h1 : (1 : SiteMat S t) ∈ Submodule.span ℂ (Set.range v) := by
      rw [hspan]; exact A.carrier.one_mem
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h1
    have := congrFun (congrFun h1 a0) a0
    simp at this
  have hc0 : c ≠ 0 := div_ne_zero (by exact_mod_cast hcard) hn0
  have avg1 : Algebra.Super.avgL (sitePar S t) v pv 1 = c • 1 := by
    have := Algebra.Super.avg_of_mem A v pv hv hpv horth hspan hA a0 A.carrier.one_mem
    rw [this, trace_one, Fintype.card_fin, hc_def]
    congr 1
    field_simp
  have onComm : ∀ w ∈ Algebra.Super.gradedCommutant (sitePar S t) A.carrier,
      Algebra.Super.avgL (sitePar S t) v pv w = c • w := by
    intro w hw
    have := Algebra.Super.avgL_mul_right A v pv hv hpv 1 hw
    rw [Matrix.one_mul, avg1, Matrix.smul_mul, Matrix.one_mul] at this
    exact this
  have act : ∀ x, actOn (c⁻¹ • avgOp Q) x = c⁻¹ • Algebra.Super.avgL (sitePar S t) v pv x := by
    intro x
    rw [actOn_smul_left, actOn_avgOp b pv hom hsum]
  have intoC : ∀ x, Algebra.Super.avgL (sitePar S t) v pv x ∈
      Algebra.Super.gradedCommutant (sitePar S t) A.carrier :=
    fun x => Algebra.Super.avgL_mem A v pv hv hpv horth hspan x
  refine ⟨c⁻¹ • avgOp Q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← avgDiagram_eq]; exact CActual.smul_mem C (avgDiagram_mem C hQ) (inv_ne_zero hc0)
  · apply actOn_injective
    intro m
    rw [actOn_mul, act, act, map_smul, onComm _ (intoC m), smul_smul, smul_smul,
      inv_mul_cancel_right₀ hc0]
  · have hcs : star c⁻¹ = c⁻¹ := by
      rw [hc_def, star_inv₀, star_div₀]; simp
    rw [conjTranspose_smul, hcs, avgOp_herm C hQ ⟨idem, herm, into, fix⟩ (fun x hx => A.star_mem x hx)]
  · intro x
    rw [act]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (intoC x))
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem w hw => rw [act, onComm w hw, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    | zero => ext a b; simp [actOn]
    | add x y _ _ hx hy => rw [actOn_add, hx, hy]
    | smul d x _ hx => rw [actOn_smul, hx]

end Structure

end SymPlGH.Evaluation.Odd.Overlap
