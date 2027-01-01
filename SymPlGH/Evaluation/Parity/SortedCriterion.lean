module

public import SymPlGH.Evaluation.Parity.EvenValue
public import SymPlGH.FiniteType.SortedCriterion

/-!
# The sorted sheet of the even case and its boundary criterion

Theorem 16.8: the sorted
edge `B(x, α) = β_x² Λ(i(x), α)` is a periodic lift with row phases `β²`,
singleton right classes and core `Λ/κ` (`evenSortedLift`); by the
criterion of Lemma 2.1 its FRT is flatness of its two-mark
tables at row marks of degree exactly the period of that lift
(`evenSorted_frt_iff`).

The entries of `Λ = √n G` are unimodular (`regular_unit`): their
`p`-th powers have one modulus by the order test, and each row of
`Λ Λᴴ = n` sums `n` of them.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Hardness.Ordinary
open SymPlGH.ProjectingSpider SymPlGH.FiniteType
open scoped Matrix BigOperators

variable {q : ℕ} {P : Presentation q} (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1)
  (h2 : 2 ≤ L.order) (frt : (EdgeProblem.ordinary P).FRT)
  (G Λ : Matrix (Fin L.order) (Fin L.order) ℂ) (hΛ : Λ = (Real.sqrt L.order : ℂ) • G)
  (hGu : Gᴴ * G = 1) (tri : TriangleLaw L.core G)

include hdiag h2 frt hΛ hGu tri in
/-- The `p`-th powers of the conjugate entries of `Λ` are one constant. -/
theorem exists_regular_pow_const :
    ∃ p, 0 < p ∧ ∃ s : ℂ, ∀ c r, star (Λ c r) ^ p = s := by
  obtain ⟨p, hp, μ, hμ⟩ := core_pow_scalar_of_frt hdiag frt
  refine ⟨p, hp, ((projectingHalfOfLift L hdiag h2 frt).scale⁻¹) ^ p * star μ, fun c r => ?_⟩
  rw [hΛ, Matrix.smul_apply, smul_eq_mul]
  exact regular_pow_const (projectingHalfOfLift L hdiag h2 frt) G hGu tri hμ c r

include hΛ hGu in
/-- The phased columns form a scaled unitary: `Λ Λᴴ = order • 1`. -/
theorem regular_hadamard : Λ * Λᴴ = (L.order : ℂ) • (1 : Matrix (Fin L.order) (Fin L.order) ℂ) := by
  have hright : G * Gᴴ = 1 := mul_eq_one_comm.mp hGu
  rw [hΛ, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hright, smul_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

include hdiag h2 frt hΛ hGu tri in
/-- **The entries of `Λ` are unimodular.** -/
theorem regular_unit (c r : Fin L.order) : Λ c r * star (Λ c r) = 1 := by
  obtain ⟨p, hp, s, hs⟩ := exists_regular_pow_const L hdiag h2 frt G Λ hΛ hGu tri
  -- the moduli squared are one real number
  let a : Fin L.order → Fin L.order → ℝ := fun c r => Complex.normSq (Λ c r)
  have ha (c r : Fin L.order) : (a c r : ℂ) = Λ c r * star (Λ c r) := by
    simp [a, Complex.mul_conj]
  have hpow (c r c' r' : Fin L.order) : a c r ^ p = a c' r' ^ p := by
    have e1 : Complex.normSq (star (Λ c r) ^ p) = Complex.normSq (star (Λ c' r') ^ p) := by
      rw [hs, hs]
    simpa [a, Complex.normSq_conj, map_pow] using e1
  have heq (c r c' r' : Fin L.order) : a c r = a c' r' :=
    (pow_left_inj₀ (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) hp.ne').mp (hpow c r c' r')
  have hrow := congrFun (congrFun (regular_hadamard L G Λ hΛ hGu) c) c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hrow
  have hsum : (∑ j, (a c j : ℂ)) = L.order := by
    rw [← hrow]; exact Finset.sum_congr rfl fun j _ => ha c j
  have hconst : (∑ j, (a c j : ℂ)) = L.order * (a c r : ℂ) := by
    rw [Finset.sum_congr rfl fun j _ => congrArg (fun z : ℝ => (z : ℂ)) (heq c j c r),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
  rw [← ha]
  have := hsum.symm.trans hconst
  exact (mul_left_cancel₀ hn (this.symm.trans (mul_one _).symm))

include hdiag h2 frt hΛ hGu tri in
/-- Ratios of entries of the phased columns are roots of unity. -/
theorem regular_torsion (c r c' r' : Fin L.order) : ∃ k, 0 < k ∧ (Λ c r / Λ c' r') ^ k = 1 := by
  obtain ⟨p, hp, s, hs⟩ := exists_regular_pow_const L hdiag h2 frt G Λ hΛ hGu tri
  refine ⟨p, hp, ?_⟩
  have hne : Λ c' r' ≠ 0 := by
    intro h; have := regular_unit L hdiag h2 frt G Λ hΛ hGu tri c' r'; rw [h, zero_mul] at this
    exact zero_ne_one this
  have hs' : star (Λ c' r') ^ p ≠ 0 := pow_ne_zero _ (star_ne_zero.mpr hne)
  have e : star ((Λ c r / Λ c' r') ^ p) = 1 := by
    rw [star_pow, star_div₀, div_pow, hs, ← hs c' r', div_self hs']
  simpa using congrArg star e

/-- **The sorted lift of the even case**: row classes `i`, row phases
`β²`, singleton right classes, core `Λ/κ`. -/
def evenSortedLift (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K)
    (hB : ∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) :
    PeriodicLift (fun x α => F.complexEmbedding (B x α)) :=
  let c0 : Fin L.order := ⟨0, L.order_pos⟩
  let base := sortedLiftOf L Λ c0 c0 (regular_unit L hdiag h2 frt G Λ hΛ hGu tri)
    (regular_hadamard L G Λ hΛ hGu) (fun c r => regular_torsion L hdiag h2 frt G Λ hΛ hGu tri c r c0 c0)
  { base with entry := fun x α => by rw [hB]; exact base.entry x α }

/-- **The boundary criterion for the sorted sheet** of the even case. -/
theorem evenSorted_frt_iff (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K)
    (hB : ∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) :
    (EdgeProblem.sorted F B).FRT ↔
      SortedExactFlat (Matrix.of B) (evenSortedLift L hdiag h2 frt G Λ hΛ hGu tri F B hB).period := by
  have hq : 0 < q := EvenField.q_pos L h2
  exact EdgeProblem.frt_iff_exactFlat (.sorted F B) _ hq
    ⟨sortedEncoding_of_lift (evenSortedLift L hdiag h2 frt G Λ hΛ hGu tri F B hB),
      sortedReadings_of_lift (evenSortedLift L hdiag h2 frt G Λ hΛ hGu tri F B hB)⟩

end SymPlGH.Evaluation.Parity
