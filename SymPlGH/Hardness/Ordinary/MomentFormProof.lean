module

public import SymPlGH.Hardness.Ordinary.MomentSteps
public import SymPlGH.Hardness.Ordinary.MomentAlgebraic
public import SymPlGH.Hardness.Ordinary.CompilerGauss

/-!
# The supported form of the moments

Lemmas 37.2 and 37.4, Section 37 and Theorem 37.6.

`Moments.momentForm_of`: a separated chart has `MomentForm` as soon as,
at every moment that is not identically zero, the three tests of
`MomentChart` hold: `BlockClasses` (the restricted unary and the four-root
tensor in one plane class of Cycles with the normalized product form,
Lemma 31.7), `ModuliLines` and `ThetaLines` (finitely many rays of
the Schur powers of the compressed unary and of the theta binary, the
residual finite type 3.8(e)).

Proof (3.10(g)). Take a live cable; `λ` is its modulus, common to all live
cables (Lemma 37.4). For each `(i, k)` with a live cable `(i, p₀, k)` put
`q_{i,k}(x) = d_{i,p₀,k}(x) / (d_{i,p₀,k}(0) α_{ik}(x))`; this is
`(δ/δ(0)) (α_{ik} α_{i, inv_i k})⁻¹` with `δ = d α_{i, inv_i k}`, a proper
quadratic phase by Lemma 37.5 and the fusion cocycle (`SeparatedChart.fusion`
with `α_ii = i^{|x|}`). Put `ρ(i, p, k) = d_{i,p,k}(0) / √λ` on live cables
and zero elsewhere. Equal profiles (Lemma 37.4) give
`d_{i,p,k}(x) = √λ ρ(i, p, k) α_{ik}(x) q_{i,k}(x)`, and the counit of the
reader (Section 37) gives the expansion.

`Moments.momentFormTheorem_of`: `MomentFormTheorem` from these three tests
at every separated chart of a selected pump.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- The colour with the coordinates of the label of `u` is `u`. -/
theorem colour_label (u : Fin L.order) :
    colour C (C.label u).1 (C.label u).2.1 (C.label u).2.2.1 (C.label u).2.2.2 = u := by
  simp [colour]

/-- Every gauge sign of the chart is nonzero. -/
theorem gauge_ne_zero (u : Fin L.order) : C.gauge u ≠ 0 := by
  rcases C.gauge_sign u with h | h <;> rw [h] <;> norm_num

/-- A moment that is not identically zero has a live cable. -/
theorem exists_live {n : ℕ} (hn : ∃ c, classMoment L n c ≠ 0) : ∃ b : Cable C, Live C n b := by
  obtain ⟨c, hc⟩ := hn
  have hf : field C n (C.label c).1 (C.label c).2.1 (C.label c).2.2.1 (C.label c).2.2.2 ≠ 0 := by
    unfold field
    rw [colour_label]
    exact mul_ne_zero (pow_ne_zero _ (gauge_ne_zero C c)) hc
  rw [field_eq_sum_reader] at hf
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  exact ⟨((C.label c).1, (C.label c).2.1, k), (C.label c).2.2.1, left_ne_zero_of_mul hk⟩

/-- Every endpoint phase is nonzero. -/
alias α_ne_zero' := SymPlGH.Hardness.Ordinary.α_ne_zero

/-- The product `α_{ik} α_{i, inv_i k}` is a proper quadratic phase (Lemma 35.10,
the fusion cocycle times `α_ii`). -/
theorem isQuadPhase_αα (i k : Fin C.h) :
    IsQuadPhase fun x => C.α i k x * C.α i (outerInv C i k) x := by
  have hf := C.fusion i k (outerInv C i k)
  simp only [mul_outerInv] at hf
  have hii : IsQuadPhase fun x => C.α i i x :=
    isQuadPhase_ipowHamming.congr fun x => (C.α_diag i x).symm
  refine (hf.mul hii).congr fun x => ?_
  field_simp [α_ne_zero' C i i x]

/-- **Theorem 37.6** at one moment. -/
theorem momentForm_at {n : ℕ} (hn : ∃ c, classMoment L n c ≠ 0) (hB : BlockClasses C n)
    (hA : ModuliLines C n) (hE : ThetaLines C n) :
    ∃ (lam : ℝ) (ρn : Fin C.h → Fin C.s → Fin C.h → ℂ) (qn : Fin C.h → Fin C.h → Cube C.e → ℂ),
      0 < lam ∧ IsAlgebraic ℚ (Real.sqrt lam : ℂ) ∧ (∀ i p k, IsAlgebraic ℚ (ρn i p k)) ∧
      (∀ i p k, ρn i p k = 0 ∨ star (ρn i p k) * ρn i p k = 1) ∧
      (∀ i k, IsQuadPhase (qn i k) ∧ qn i k 0 = 1) ∧
      ∀ u, C.gauge u ^ n * classMoment L n u = (Real.sqrt lam : ℂ) *
        ∑ k, ρn (C.label u).1 (C.label u).2.1 k * C.α (C.label u).1 k (C.label u).2.2.1 *
          qn (C.label u).1 k (C.label u).2.2.1 * C.U (C.label u).1 (C.label u).2.2.2 k := by
  classical
  obtain ⟨b0, hb0⟩ := exists_live C hn
  set lam := Complex.normSq (cab C n b0 0) with hlam
  have hlam_pos : 0 < lam := normSq_pos_of_live C hB hb0 0
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hsqC : ((Real.sqrt lam : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq_pos.ne'
  let ρn : Fin C.h → Fin C.s → Fin C.h → ℂ := fun i p k =>
    if Live C n (i, p, k) then cab C n (i, p, k) 0 / (Real.sqrt lam : ℂ) else 0
  let qn : Fin C.h → Fin C.h → Cube C.e → ℂ := fun i k =>
    if h : ∃ p, Live C n (i, p, k) then
      fun x => cab C n (i, h.choose, k) x / (cab C n (i, h.choose, k) 0 * C.α i k x)
    else fun _ => 1
  have hcab0 : ∀ {b : Cable C}, Live C n b → cab C n b 0 ≠ 0 := fun hb =>
    Complex.normSq_pos.mp (normSq_pos_of_live C hB hb 0)
  refine ⟨lam, ρn, qn, hlam_pos, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_algC.mp (sqrt_mem_algC hlam_pos.le (normSq_cab_mem_algC C n b0 0))
  · intro i p k
    simp only [ρn]
    split_ifs
    · exact mem_algC.mp (algC.div_mem (cab_mem_algC C n _ 0)
        (sqrt_mem_algC hlam_pos.le (normSq_cab_mem_algC C n b0 0)))
    · exact isAlgebraic_zero
  · intro i p k
    simp only [ρn]
    split_ifs with hb
    · right
      have h1 : star (cab C n (i, p, k) 0) * cab C n (i, p, k) 0 = (lam : ℂ) := by
        have e : Complex.normSq (cab C n (i, p, k) 0) = lam := normSq_eq_of_live C hB hA hb hb0
        rw [← e]; exact (normSq_cast _).symm
      have h2 : ((Real.sqrt lam : ℝ) : ℂ) * (Real.sqrt lam : ℂ) = lam := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hlam_pos.le]
      have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam_pos.ne'
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
      rw [div_mul_div_comm, ← Complex.star_def, h1, h2, div_self hl]
    · left; rfl
  · intro i k
    simp only [qn]
    split_ifs with h
    · have hp := h.choose_spec
      set p0 := h.choose
      have hne := hcab0 hp
      refine ⟨?_, ?_⟩
      · have hq := (isQuadPhase_rootCoeff C hB hp).mul (isQuadPhase_αα C i k).inv
        refine hq.congr fun x => ?_
        simp only [rootCoeff, C.α_zero, mul_one]
        have h1 := α_ne_zero' C i k x
        have h2 := α_ne_zero' C i (outerInv C i k) x
        field_simp
      · simp only [C.α_zero, mul_one]
        exact div_self hne
    · exact ⟨isQuadPhase_one, rfl⟩
  · intro u
    have hfield : C.gauge u ^ n * classMoment L n u =
        field C n (C.label u).1 (C.label u).2.1 (C.label u).2.2.1 (C.label u).2.2.2 := by
      unfold field; rw [colour_label]
    rw [hfield, field_eq_sum_reader, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    set i := (C.label u).1
    set p := (C.label u).2.1
    set x := (C.label u).2.2.1
    show cab C n (i, p, k) x * _ = _
    by_cases hb : Live C n (i, p, k)
    · have hex : ∃ p', Live C n (i, p', k) := ⟨p, hb⟩
      simp only [ρn, qn, hb, ite_true, hex, dite_true]
      have hp := hex.choose_spec
      have hprof := profile_eq C hB hA hE (α := (i, p, k)) (β := (i, hex.choose, k)) hb hp rfl rfl x
      have hne := hcab0 hp
      have h1 := α_ne_zero' C i k x
      field_simp
      linear_combination (C.U i (C.label u).2.2.2 k) * hprof
    · have hz : cab C n (i, p, k) x = 0 := by
        simp only [Live, not_exists, not_not] at hb; exact hb x
      simp only [ρn, hb, ite_false, hz]
      ring

/-- **3.10**: the supported form of the moments from the three tests. -/
theorem momentForm_of
    (h : ∀ n, (∃ c, classMoment L n c ≠ 0) → BlockClasses C n ∧ ModuliLines C n ∧ ThetaLines C n) :
    MomentForm C := by
  intro n hn
  obtain ⟨hB, hA, hE⟩ := h n hn
  exact momentForm_at C hn hB hA hE

/-- **S3** (Theorem 37.6) from the three tests at every separated chart
of a selected pump. -/
theorem momentFormTheorem_of
    (h : ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → 2 ≤ L.order →
      ¬ IsTuringHard P → ∀ X, IsExtremalPump P L X → ∀ C : SeparatedChart P L X,
        ∀ n, (∃ c, classMoment L n c ≠ 0) → BlockClasses C n ∧ ModuliLines C n ∧ ThetaLines C n) :
    MomentFormTheorem := by
  intro q P L hdiag hord nh X hX C
  exact momentForm_of C (h P L hdiag hord nh X hX C)

end SymPlGH.Hardness.Ordinary.Moments
