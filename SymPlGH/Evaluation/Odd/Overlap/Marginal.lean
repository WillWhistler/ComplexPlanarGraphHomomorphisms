module

public import SymPlGH.Evaluation.Odd.Overlap.Positive

/-!
# Fullness after conditioning: the refinement test of (Lemma 12.7)

See Lemma 12.7.

The controlled one-site marginals `m_z` of a projected block density form a family of
positive matrices with three properties, each an instance of Lemma 15.21 on an actual code
tensor:

* the Gram kernel `Tr(m_z m_w)` has one nonzero value;
* the traces `Tr(m_z)` have one nonzero value;
* each `m_z` is proportional to a projection, `m_z m_z = λ_z m_z` (R1 on left
  multiplication);

and their sum is the scalar marginal `s · I`, `s ≠ 0`. Then (`refinement`):

* distinct nonzero members are orthogonal (`m_z m_w = 0`);
* they share one scale `λ ≠ 0` (`m_z m_z = λ m_z`), so the projections `m_z / λ` have
  equal ranks;
* every nonzero value occurs equally often;
* the distinct nonzero members sum to `λ · I`: the projections `m_z / λ` resolve the
  identity, which is the refinement of the resolution used against maximality.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Matrix
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The hypotheses of the refinement test Lemma 12.7 on a finite family of controlled
marginals. -/
structure RefinementData {Z : Type} [Fintype Z] (m : Z → Matrix n n ℂ) where
  pos : ∀ z, IsGram (m z)
  /-- Lemma 15.21 on the Gram kernel. -/
  gram : OneNonzeroValue fun z w => (m z * m w).trace
  /-- Lemma 15.21 on the traces. -/
  trace : ∃ τ : ℂ, ∀ z, (m z).trace ≠ 0 → (m z).trace = τ
  /-- Lemma 15.21 on left multiplication: each member is a multiple of a projection. -/
  proj : ∀ z, ∃ μ : ℂ, m z * m z = μ • m z
  /-- The scalar marginal. -/
  scalar : ℂ
  scalar_ne : scalar ≠ 0
  sum : ∑ z, m z = scalar • (1 : Matrix n n ℂ)

omit [DecidableEq n] in
/-- A nonzero Gram matrix has nonzero trace. -/
theorem IsGram.trace_ne_zero {A : Matrix n n ℂ} (hA : IsGram A) (h : A ≠ 0) : A.trace ≠ 0 := by
  obtain ⟨k, X, rfl⟩ := hA
  intro t
  apply h
  rw [(trace_conjTranspose_mul_self_eq_zero_iff).mp t, Matrix.mul_zero]

namespace RefinementData

variable {Z : Type} [Fintype Z] {m : Z → Matrix n n ℂ} (R : RefinementData m)
include R

/-- Distinct nonzero members are orthogonal. -/
theorem orthogonal {z w : Z} (hz : m z ≠ 0) (hw : m w ≠ 0) (ne : m z ≠ m w) :
    m z * m w = 0 :=
  (positiveTest m R.pos R.gram hz hw).resolve_left ne

/-- All nonzero members share one scale. -/
theorem exists_scale [Nonempty n] :
    ∃ lam : ℂ, lam ≠ 0 ∧ ∀ z, m z ≠ 0 → m z * m z = lam • m z := by
  classical
  obtain ⟨c, hc⟩ := R.gram
  obtain ⟨τ, hτ⟩ := R.trace
  refine ⟨c / τ, ?_, ?_⟩
  · by_cases hZ : ∃ z, m z ≠ 0
    · obtain ⟨z, hz⟩ := hZ
      have t1 := hc z z ((R.pos z).trace_mul_self_ne_zero hz)
      have t2 := hτ z ((R.pos z).trace_ne_zero hz)
      have c0 : c ≠ 0 := t1 ▸ (R.pos z).trace_mul_self_ne_zero hz
      have τ0 : τ ≠ 0 := t2 ▸ (R.pos z).trace_ne_zero hz
      exact div_ne_zero c0 τ0
    · push Not at hZ
      exfalso
      apply R.scalar_ne
      have := R.sum
      simp only [hZ, Finset.sum_const_zero] at this
      have := congrFun (congrFun this (Classical.arbitrary n)) (Classical.arbitrary n)
      simpa using this.symm
  · intro z hz
    obtain ⟨μ, hμ⟩ := R.proj z
    have tz := hτ z ((R.pos z).trace_ne_zero hz)
    have t2 : (m z * m z).trace = c := hc z z ((R.pos z).trace_mul_self_ne_zero hz)
    rw [hμ, Matrix.trace_smul, tz, smul_eq_mul] at t2
    have τ0 : τ ≠ 0 := tz ▸ (R.pos z).trace_ne_zero hz
    rw [hμ, show μ = c / τ by field_simp; linear_combination t2]

/-- Every nonzero value occurs equally often: its multiplicity times the scale is the scalar
marginal. -/
theorem multiplicity_mul_scale {lam : ℂ} (hsq : ∀ z, m z ≠ 0 → m z * m z = lam • m z) {z : Z}
    (hz : m z ≠ 0) :
    ((Finset.univ.filter fun w => m w = m z).card : ℂ) * lam = R.scalar := by
  classical
  have key : (∑ w, m w) * m z = R.scalar • m z := by
    rw [R.sum, Matrix.smul_mul, Matrix.one_mul]
  rw [Finset.sum_mul] at key
  have terms : ∀ w, m w * m z = if m w = m z then lam • m z else 0 := by
    intro w
    split_ifs with h
    · rw [h, hsq z hz]
    · by_cases hw : m w = 0
      · rw [hw, Matrix.zero_mul]
      · exact R.orthogonal hw hz h
  simp only [terms] at key
  rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul] at key
  have : (((Finset.univ.filter fun w => m w = m z).card : ℂ) * lam - R.scalar) • m z = 0 := by
    rw [sub_smul, key, sub_self]
  rcases smul_eq_zero.mp this with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hz

/-- **The refinement** (Lemma 12.7): the distinct nonzero marginals sum to
`lam · I`, so the projections `m_z / lam` resolve the identity. -/
theorem sum_distinct {lam : ℂ} (hlam : lam ≠ 0) (hsq : ∀ z, m z ≠ 0 → m z * m z = lam • m z) :
    ∑ M ∈ (Finset.univ.filter fun z => m z ≠ 0).image m, M = lam • (1 : Matrix n n ℂ) := by
  classical
  set s := Finset.univ.filter fun z => m z ≠ 0
  have total : ∑ z ∈ s, m z = R.scalar • (1 : Matrix n n ℂ) := by
    rw [← R.sum, Finset.sum_filter_ne_zero]
  rw [← Finset.sum_fiberwise_of_maps_to (g := m) (t := s.image m)
    (fun x hx => Finset.mem_image_of_mem m hx)] at total
  have fiber : ∀ M ∈ s.image m, ∑ x ∈ s with m x = M, m x = (R.scalar / lam) • M := by
    intro M hM
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hM
    have hz' : m z ≠ 0 := (Finset.mem_filter.mp hz).2
    have same : (s.filter fun x => m x = m z) = Finset.univ.filter fun w => m w = m z := by
      ext w
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hz', h⟩
    rw [Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2, Finset.sum_const, same,
      ← Nat.cast_smul_eq_nsmul ℂ, ← R.multiplicity_mul_scale hsq hz', mul_div_assoc,
      div_self hlam, mul_one]
  rw [Finset.sum_congr rfl fiber, ← Finset.smul_sum] at total
  have := congrArg (fun A => (lam / R.scalar) • A) total
  simp only [smul_smul] at this
  rwa [div_mul_div_cancel₀ R.scalar_ne, div_self hlam, one_smul,
    div_mul_cancel₀ _ R.scalar_ne] at this

end RefinementData

end SymPlGH.Evaluation.Odd.Overlap
