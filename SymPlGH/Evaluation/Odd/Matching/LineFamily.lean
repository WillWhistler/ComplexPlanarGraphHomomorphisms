module

public import SymPlGH.Evaluation.Odd.Matching.LineSummands
public import SymPlGH.Evaluation.Odd.Matching.AlgebraicProjection

/-!
# The lines of a matching decomposition with summands of rank one

Lemma 15.21 (the selected lines are homogeneous).

For `E = Σ_Q P_Q ⊗ Q` whose nonzero summands have rank one, the summand of `Q` is the line of a vector
`v_Q` (`lineVec`): `v_{Q₀} = x₀` for the base summand, a nonzero column of `P_Q` otherwise. The
`v_Q` are pairwise orthogonal (`lineVec_orth`), homogeneous when the summands commute with a parity
operator (`lineVec_hom`), with algebraic entries when `E` has (`lineVec_algebraic`, through the joint
eigenspace projections of the coefficients, `algebraic_of_jointEigenProjection`), and
the lines sum to the sum of the summands (`psum_eq_lines`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Matching

open Matrix
open scoped Kronecker ComplexOrder

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable {E : Matrix (X × Y) (X × Y) ℂ} {S : Finset (Matrix Y Y ℂ)} {PQ : Matrix Y Y ℂ → Matrix X X ℂ}

/-- The summands that are not zero. -/
def good (S : Finset (Matrix Y Y ℂ)) (PQ : Matrix Y Y ℂ → Matrix X X ℂ) : Finset (Matrix Y Y ℂ) :=
  S.filter fun Q => Q ≠ 0 ∧ PQ Q ≠ 0

/-- Membership in the good summands: in `S`, nonzero, with nonzero projection. -/
theorem mem_good {Q : Matrix Y Y ℂ} : Q ∈ good S PQ ↔ Q ∈ S ∧ Q ≠ 0 ∧ PQ Q ≠ 0 := by
  simp [good]

/-- A matrix of trace one has a nonzero diagonal entry. -/
theorem exists_diag_ne {P : Matrix X X ℂ} (tr : P.trace = 1) : ∃ k, P k k ≠ 0 := by
  by_contra h
  push Not at h
  simp only [trace, diag] at tr
  rw [Finset.sum_eq_zero fun k _ => h k] at tr
  exact zero_ne_one tr

open Classical in
/-- The vector of the line of a summand. -/
def lineVec (PQ : Matrix Y Y ℂ → Matrix X X ℂ) (Q0 : Matrix Y Y ℂ) (x0 : X → ℂ) (Q : Matrix Y Y ℂ) :
    X → ℂ :=
  if Q = Q0 then x0 else
    if h : ∃ k, PQ Q k k ≠ 0 then fun x => PQ Q x h.choose else 0

/-- The line vector of each summand is fixed by its projection. -/
theorem lineVec_fix (h : Summands E S PQ) {Q0 : Matrix Y Y ℂ} {x0 : X → ℂ} (hx0 : x0 ≠ 0)
    (hP0 : PQ Q0 = lineProj x0) {Q : Matrix Y Y ℂ} (hQ : Q ∈ S) :
    PQ Q *ᵥ lineVec PQ Q0 x0 Q = lineVec PQ Q0 x0 Q := by
  classical
  unfold lineVec
  split_ifs with h1 h2
  · subst h1; rw [hP0, lineProj_mulVec_self hx0]
  · funext x
    have := congrFun (congrFun (h.proj_p Q hQ).1 x) h2.choose
    rw [Matrix.mul_apply] at this
    simpa [mulVec, dotProduct] using this
  · simp

/-- The line vector of a summand of trace one is nonzero. -/
theorem lineVec_ne_zero {Q0 : Matrix Y Y ℂ} {x0 : X → ℂ} (hx0 : x0 ≠ 0) {Q : Matrix Y Y ℂ}
    (htr : (PQ Q).trace = 1) : lineVec PQ Q0 x0 Q ≠ 0 := by
  classical
  unfold lineVec
  split_ifs with h1 h2
  · exact hx0
  · intro h0
    exact h2.choose_spec (congrFun h0 h2.choose)
  · exact absurd (exists_diag_ne htr) h2

/-- **Every nonzero summand is the line of its vector.** -/
theorem summand_eq_line (h : Summands E S PQ) {Q0 : Matrix Y Y ℂ} {x0 : X → ℂ} (hx0 : x0 ≠ 0)
    (hP0 : PQ Q0 = lineProj x0) {Q : Matrix Y Y ℂ} (hQ : Q ∈ S) (htr : (PQ Q).trace = 1) :
    PQ Q = lineProj (lineVec PQ Q0 x0 Q) :=
  eq_lineProj_of_trace_one (h.proj_p Q hQ).1 (h.proj_p Q hQ).2 htr (lineVec_ne_zero hx0 htr)
    (lineVec_fix h hx0 hP0 hQ)

/-- Line vectors of distinct summands are orthogonal. -/
theorem lineVec_orth (h : Summands E S PQ) {Q0 : Matrix Y Y ℂ} {x0 : X → ℂ} (hx0 : x0 ≠ 0)
    (hP0 : PQ Q0 = lineProj x0) {Q Q' : Matrix Y Y ℂ} (hQ : Q ∈ S) (hQ' : Q' ∈ S) (hne : Q ≠ Q') :
    star (lineVec PQ Q0 x0 Q) ⬝ᵥ lineVec PQ Q0 x0 Q' = 0 := by
  rw [← lineVec_fix h hx0 hP0 hQ, ← lineVec_fix h hx0 hP0 hQ', star_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, (h.proj_p Q hQ).2, h.orthP Q hQ Q' hQ' hne, zero_mulVec, dotProduct_zero]

/-- **The sum of the summands is the sum of the lines.** -/
theorem psum_eq_lines (h : Summands E S PQ) {Q0 : Matrix Y Y ℂ} {x0 : X → ℂ} (hx0 : x0 ≠ 0)
    (hP0 : PQ Q0 = lineProj x0) (hrank : ∀ Q ∈ S, Q ≠ 0 → PQ Q ≠ 0 → (PQ Q).trace = 1) :
    psum S PQ = ∑ Q ∈ good S PQ, lineProj (lineVec PQ Q0 x0 Q) := by
  classical
  rw [psum]
  symm
  rw [Finset.sum_congr rfl fun Q hQ =>
    (summand_eq_line h hx0 hP0 (mem_good.1 hQ).1 (hrank Q (mem_good.1 hQ).1 (mem_good.1 hQ).2.1
      (mem_good.1 hQ).2.2)).symm]
  apply Finset.sum_subset
  · intro Q hQ
    have := mem_good.1 hQ
    exact Finset.mem_filter.2 ⟨this.1, this.2.1⟩
  · intro Q hQ hnot
    have h1 := Finset.mem_filter.1 hQ
    by_contra hP
    exact hnot (mem_good.2 ⟨h1.1, h1.2, hP⟩)

/-- The sign map on `ZMod 2` is injective. -/
theorem sgn_inj {a b : ZMod 2} (h : Algebra.Super.sgn a = Algebra.Super.sgn b) : a = b := by
  have h01 : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
  · rfl
  · rw [Algebra.Super.sgn_zero, Algebra.Super.sgn_one] at h; norm_num at h
  · rw [Algebra.Super.sgn_zero, Algebra.Super.sgn_one] at h; norm_num at h
  · rfl

/-- **The lines are homogeneous.** -/
theorem lineVec_hom {pX : X → ZMod 2} {Q0 : Matrix Y Y ℂ} {x0 : X → ℂ} (hx0 : ∀ x, x0 x ≠ 0 → pX x = 0)
    {Q : Matrix Y Y ℂ}
    (hΓ : diagonal (fun x => Algebra.Super.sgn (pX x)) * PQ Q = PQ Q * diagonal (fun x => Algebra.Super.sgn (pX x))) :
    ∃ e : ZMod 2, ∀ x, lineVec PQ Q0 x0 Q x ≠ 0 → pX x = e := by
  classical
  unfold lineVec
  split_ifs with h1 h2
  · exact ⟨0, hx0⟩
  · refine ⟨pX h2.choose, fun x hx => sgn_inj ?_⟩
    have := congrFun (congrFun hΓ x) h2.choose
    rw [diagonal_mul, mul_diagonal] at this
    exact mul_right_cancel₀ hx (by rw [this, mul_comm])
  · exact ⟨0, fun x hx => absurd rfl hx⟩

/-- **The summands have algebraic entries** when `E` has: they are joint eigenspace projections of
the coefficients of `E`. -/
theorem summand_algebraic (h : Summands E S PQ) (hE : ∀ a b, IsAlgebraic ℚ (E a b)) {Q : Matrix Y Y ℂ}
    (hQ : Q ∈ S) (hQ0 : Q ≠ 0) (hP : PQ Q ≠ 0) : ∀ x x', IsAlgebraic ℚ (PQ Q x x') := by
  classical
  have hcoef : ∀ y y', coefficient E y y' = ∑ Q' ∈ S, Q' y y' • PQ Q' := coefficient_form' h
  have hscalar : ∀ k : Y × Y, coefficient E k.1 k.2 * PQ Q = Q k.1 k.2 • PQ Q := by
    intro k
    rw [hcoef, Finset.sum_mul, Finset.sum_eq_single Q]
    · rw [Matrix.smul_mul, (h.proj_p Q hQ).1]
    · intro Q' hQ' hne; rw [Matrix.smul_mul, h.orthP Q' hQ' Q hQ hne, smul_zero]
    · intro hn; exact absurd hQ hn
  refine algebraic_of_jointEigenProjection (fun k : Y × Y => coefficient E k.1 k.2)
    (fun k i j => hE _ _) (h.proj_p Q hQ).1 (h.proj_p Q hQ).2 hP (fun k => Q k.1 k.2) hscalar ?_
  intro v hv
  -- the other summands kill `v`
  have hother : ∀ Q' ∈ S, Q' ≠ Q → PQ Q' *ᵥ v = 0 := by
    intro Q' hQ' hne
    obtain ⟨y, y', hyy⟩ : ∃ y y', (Q' - Q) y y' ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (sub_eq_zero.1 (Matrix.ext hall))
    have e1 := congrArg (fun u => PQ Q' *ᵥ u) (hv (y, y'))
    simp only at e1
    rw [mulVec_mulVec, hcoef, Matrix.mul_sum, Finset.sum_eq_single Q', Matrix.mul_smul,
      (h.proj_p Q' hQ').1, smul_mulVec, mulVec_smul] at e1
    · have : ((Q' - Q) y y') • (PQ Q' *ᵥ v) = 0 := by
        rw [Matrix.sub_apply, sub_smul, e1, sub_self]
      exact (smul_eq_zero.1 this).resolve_left hyy
    · intro Q'' hQ'' hne'; rw [Matrix.mul_smul, h.orthP Q' hQ' Q'' hQ'' (Ne.symm hne'), smul_zero]
    · intro hn; exact absurd hQ' hn
  obtain ⟨y, y', hyy⟩ : ∃ y y', Q y y' ≠ 0 := by
    by_contra hall; push Not at hall
    exact hQ0 (Matrix.ext hall)
  have e2 := hv (y, y')
  simp only at e2
  rw [hcoef, sum_mulVec, Finset.sum_eq_single Q, smul_mulVec] at e2
  · exact smul_right_injective _ hyy e2
  · intro Q' hQ' hne; rw [smul_mulVec, hother Q' hQ' hne, smul_zero]
  · intro hn; exact absurd hQ hn

/-- With algebraic entries, the line vectors have algebraic entries. -/
theorem lineVec_algebraic (h : Summands E S PQ) (hE : ∀ a b, IsAlgebraic ℚ (E a b)) {Q0 : Matrix Y Y ℂ}
    {x0 : X → ℂ} (hx0 : ∀ x, IsAlgebraic ℚ (x0 x)) {Q : Matrix Y Y ℂ} (hQ : Q ∈ S) (hQ0 : Q ≠ 0)
    (hP : PQ Q ≠ 0) : ∀ x, IsAlgebraic ℚ (lineVec PQ Q0 x0 Q x) := by
  classical
  intro x
  unfold lineVec
  split_ifs with h1 h2
  · exact hx0 x
  · exact summand_algebraic h hE hQ hQ0 hP x _
  · exact isAlgebraic_zero

/-! ### A projection determined by its range -/

/-- **The range projection of `V` is the projection onto an orthonormal family spanning the range.** -/
theorem rangeProj_eq_sum {Z K ι : Type} [Fintype Z] [DecidableEq Z] [Fintype K] [Fintype ι] [DecidableEq ι]
    {R : Matrix Z Z ℂ} (hRh : Rᴴ = R) {V : Matrix Z K ℂ} {c : ℂ} (hc : c ≠ 0) (hRV : R * V = V)
    (h_vv : V * Vᴴ = c • R) (ℓ : ι → Z → ℂ)
    (orth : ∀ i j, star (ℓ i) ⬝ᵥ ℓ j = if i = j then 1 else 0)
    (cols : ∀ k, ∃ β : ι → ℂ, (fun z => V z k) = ∑ i, β i • ℓ i)
    (rng : ∀ i, ∃ γ : K → ℂ, ℓ i = V *ᵥ γ) :
    R = ∑ i, vecMulVec (ℓ i) (star (ℓ i)) := by
  classical
  set Pi0 := ∑ i, vecMulVec (ℓ i) (star (ℓ i))
  have hPℓ : ∀ j, Pi0 *ᵥ ℓ j = ℓ j := by
    intro j
    simp only [Pi0, sum_mulVec, vecMulVec_mulVec, op_smul_eq_smul, orth]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · simp
  have hPV : Pi0 * V = V := by
    ext z k
    obtain ⟨β, hβ⟩ := cols k
    have hcol : ∀ z, V z k = (∑ i, β i • ℓ i) z := fun z => congrFun hβ z
    have : (Pi0 * V) z k = (Pi0 *ᵥ fun z => V z k) z := by simp [Matrix.mul_apply, mulVec, dotProduct]
    rw [this, hβ, mulVec_sum]
    simp only [mulVec_smul, hPℓ]
    exact (hcol z).symm
  have hPR : Pi0 * R = R := by
    have hR : R = c⁻¹ • (V * Vᴴ) := by rw [h_vv, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hR, Matrix.mul_smul, ← Matrix.mul_assoc, hPV]
  have hRPi0 : R * Pi0 = Pi0 := by
    apply eq_of_mulVec
    intro u
    simp only [Pi0, Matrix.mul_sum, sum_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨γ, hγ⟩ := rng i
    rw [← mulVec_mulVec, vecMulVec_mulVec, mulVec_smul, hγ, mulVec_mulVec, hRV]
  have hPh : Pi0ᴴ = Pi0 := by
    simp only [Pi0, conjTranspose_sum, conjTranspose_vecMulVec, star_star]
  have h1 : R * Pi0 = R := by
    have := congrArg conjTranspose hPR
    rwa [conjTranspose_mul, hRh, hPh] at this
  rw [← h1, hRPi0]

/-- **If the summands reach only the line of `x₀`, `E` has `x₀` as first leg.** -/
theorem only_base (h : Summands E S PQ) {x0 : X → ℂ} (hx0 : x0 ≠ 0) {Q0 : Matrix Y Y ℂ} (hQ0 : Q0 ∈ S)
    (hP0 : PQ Q0 = lineProj x0) (hunit : ∀ v, ∃ μ : ℂ, psum S PQ *ᵥ v = μ • x0) (u : X × Y → ℂ) :
    ∃ g : Y → ℂ, E *ᵥ u = fun b => x0 b.1 * g b.2 := by
  classical
  have hzero : ∀ Q ∈ S, Q ≠ 0 → Q ≠ Q0 → PQ Q = 0 := by
    intro Q hQ hQ0' hne
    apply eq_of_mulVec; intro v
    obtain ⟨μ, hμ⟩ := hunit (PQ Q *ᵥ v)
    have e1 : PQ Q *ᵥ v = μ • x0 := by
      rw [← hμ, mulVec_mulVec, psum_mul_summand h hQ hQ0']
    have hx : PQ Q *ᵥ x0 = 0 := by
      rw [← lineProj_mulVec_self hx0, ← hP0, mulVec_mulVec, h.orthP Q hQ Q0 hQ0 hne, zero_mulVec]
    rw [zero_mulVec, ← (h.proj_p Q hQ).1, ← mulVec_mulVec, e1, mulVec_smul, hx, smul_zero]
  have hE : ∀ x x' y y', E (x, y) (x', y') = PQ Q0 x x' * Q0 y y' := by
    intro x x' y y'
    rw [h.form]
    simp only [Matrix.sum_apply, kroneckerMap_apply]
    rw [Finset.sum_eq_single Q0]
    · intro Q hQ hne
      by_cases h0 : Q = 0
      · simp [h0]
      · rw [hzero Q hQ h0 hne]; simp
    · intro hn; exact absurd hQ0 hn
  refine ⟨fun y => (star x0 ⬝ᵥ x0)⁻¹ * ∑ x' : X, ∑ y' : Y, star (x0 x') * Q0 y y' * u (x', y'), ?_⟩
  funext b
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [hE, hP0, lineProj, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Pi.star_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => by ring

end SymPlGH.Evaluation.Odd.Matching
