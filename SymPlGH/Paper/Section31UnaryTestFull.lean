module

public import SymPlGH.Paper.PrintedFirstE
public import SymPlGH.Core.AffinePolynomialClosure

/-!
# Lemma 31.1 in full (the unary test)

Lemma 31.1: if the problem is not `#P`-hard, every one-terminal value is torsion, and so is every
limit of even one-terminal values; and each of them that has nonnegative real entries is constant
on its support. A limit in Sections 31 to 33 is a member of the polynomial closure: a point at
which every polynomial in the entries vanishes that vanishes at all even one-terminal values.

* `evenUnaryValues`: the even one-terminal values read on indices, with all nonzero multiples.
* `evenUnaryValue_ratio_mem`: the ratio of two nonzero entries of an even one-terminal value is a
  root of unity of the field of the presentation.
* `evenUnaryLimit_ratio_mem`: the same for every member of the polynomial closure (the finitely
  many torsion lines are the zeros of one polynomial for each pair of entries).
* `lemma_31_1_printed_full`: Lemma 31.1, every clause.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.UnaryTestFull

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.TwoSorted SymPlGH.FiniteType SymPlGH.Core
open scoped BigOperators

variable {q : ℕ} {P : Presentation q}

/-- **Even one-terminal values on indices**: the vectors on indices whose pullback, up to a
nonzero scalar, is the value of a gadget with one terminal (Lemma 31.1). -/
def evenUnaryValues (P : Presentation q) (L : OrdLift P) : Set ((Fin 1 → Fin L.order) → ℂ) :=
  {A | ∃ f ∈ ordinaryMarkedTensors (edge P) 1, ∃ c' : ℂ, c' ≠ 0 ∧ ∀ x : Fin 1 → Fin q,
    P.field.complexEmbedding (f x) = c' * A (fun i => L.rowClass (x i))}

/-- The roots of unity of the field of the presentation, in `ℂ`. -/
def unityRoots (P : Presentation q) : Set ℂ :=
  P.field.complexEmbedding '' {z : P.field.K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1}

theorem unityRoots_finite (P : Presentation q) : (unityRoots P).Finite := by
  have := SymPlGH.FiniteType.ExactFieldPresentation.numberField P.field
  exact (SymPlGH.Problem.finite_roots_of_unity_in_number_field P.field.K).image _

/-- The ratio of two nonzero entries of an even one-terminal value is a root of unity of the
field of the presentation. -/
theorem evenUnaryValue_ratio_mem {L : OrdLift P} (nh : ¬ IsTuringHard P)
    {A : (Fin 1 → Fin L.order) → ℂ} (hA : A ∈ evenUnaryValues P L) {a b : Fin 1 → Fin L.order}
    (ha : A a ≠ 0) (hb : A b ≠ 0) : A a / A b ∈ unityRoots P := by
  obtain ⟨f, hf, c', hc', hfA⟩ := hA
  let rep : Fin L.order → Fin q := classRep P L
  have hrep : ∀ x : Fin 1 → Fin L.order, (fun i => L.rowClass (rep (x i))) = x := fun x => by
    funext i; exact classRep_spec P L _
  have ea := hfA (fun i => rep (a i))
  have eb := hfA (fun i => rep (b i))
  rw [hrep] at ea eb
  have hfa : f (fun i => rep (a i)) ≠ 0 := fun h => by
    rw [h, map_zero] at ea; exact (mul_ne_zero hc' ha) ea.symm
  have hfb : f (fun i => rep (b i)) ≠ 0 := fun h => by
    rw [h, map_zero] at eb; exact (mul_ne_zero hc' hb) eb.symm
  have htor := Structure.Rectangular.ordinary_unaryTest P L nh f hf _ _ hfa hfb
  obtain ⟨k, hk, hzk⟩ := isOfFinOrder_iff_pow_eq_one.mp htor
  refine ⟨_, ⟨k, hk, hzk⟩, ?_⟩
  rw [map_div₀, ea, eb]
  field_simp

/-- **The torsion lines are closed**: the ratio of two nonzero entries of a member of the
polynomial closure of the even one-terminal values is a root of unity of the field of the
presentation. -/
theorem evenUnaryLimit_ratio_mem {L : OrdLift P} (nh : ¬ IsTuringHard P)
    {T : (Fin 1 → Fin L.order) → ℂ} (hT : T ∈ polynomialClosure (evenUnaryValues P L))
    {a b : Fin 1 → Fin L.order} (ha : T a ≠ 0) (hb : T b ≠ 0) : T a / T b ∈ unityRoots P := by
  classical
  let Z : Finset ℂ := (unityRoots_finite P).toFinset
  let p : MvPolynomial (Fin 1 → Fin L.order) ℂ :=
    MvPolynomial.X a * MvPolynomial.X b *
      ∏ ζ ∈ Z, (MvPolynomial.X a - MvPolynomial.C ζ * MvPolynomial.X b)
  have evalp (y : (Fin 1 → Fin L.order) → ℂ) :
      MvPolynomial.eval y p = y a * y b * ∏ ζ ∈ Z, (y a - ζ * y b) := by
    simp [p, map_prod]
  have van : ∀ y ∈ evenUnaryValues P L, MvPolynomial.eval y p = 0 := by
    intro y hy
    rw [evalp]
    by_cases hya : y a = 0
    · simp [hya]
    by_cases hyb : y b = 0
    · simp [hyb]
    have mem := evenUnaryValue_ratio_mem nh hy hya hyb
    have hz : y a / y b ∈ Z := (unityRoots_finite P).mem_toFinset.mpr mem
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hz ?_)
    field_simp
    ring
  have h0 := hT p van
  rw [evalp] at h0
  have hprod : ∏ ζ ∈ Z, (T a - ζ * T b) = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (mul_ne_zero ha hb)
    · exact h
  obtain ⟨ζ, hζ, hzero⟩ := Finset.prod_eq_zero_iff.mp hprod
  have e : T a / T b = ζ := by
    rw [div_eq_iff hb]
    linear_combination hzero
  rw [e]
  exact (unityRoots_finite P).mem_toFinset.mp hζ

/-- A ratio of positive reals that is a root of unity of the field is one. -/
theorem eq_of_ratio_mem {ra rb : ℝ} (hra : 0 < ra) (hrb : 0 < rb)
    (h : ((ra : ℂ) / rb) ∈ unityRoots P) : ra = rb := by
  obtain ⟨z, ⟨k, hk, hzk⟩, hz⟩ := h
  have hpow : ((ra : ℂ) / rb) ^ k = 1 := by rw [← hz, ← map_pow, hzk, map_one]
  have hreal : ((ra / rb : ℝ) : ℂ) ^ k = 1 := by push_cast; exact hpow
  have h1 : (ra / rb) ^ k = 1 := by exact_mod_cast hreal
  have h2 : ra / rb = 1 := (pow_eq_one_iff_of_nonneg (div_pos hra hrb).le hk.ne').mp h1
  field_simp at h2
  linarith

/-- **Lemma 31.1 (unary test), every clause**: if the problem is not `#P`-hard, then every
one-terminal value is torsion, and each of them with nonnegative real entries is constant on its
support; and every limit of even one-terminal values (a member of the polynomial closure of the
even one-terminal values on indices) is torsion, and each of them with nonnegative real entries is
constant on its support. -/
theorem lemma_31_1_printed_full {L : OrdLift P} (nh : ¬ IsTuringHard P) :
    (∀ f ∈ ordinaryMarkedTensors (Matrix.of P.interaction.table) 1, HasTorsionRatios f) ∧
    (∀ f ∈ ordinaryMarkedTensors (Matrix.of P.interaction.table) 1,
      ∀ (a b : Fin 1 → Fin q) (ra rb : ℝ), P.field.complexEmbedding (f a) = ra →
        P.field.complexEmbedding (f b) = rb → 0 < ra → 0 < rb → ra = rb) ∧
    (∀ T ∈ polynomialClosure (evenUnaryValues P L), HasTorsionRatios T) ∧
    (∀ T ∈ polynomialClosure (evenUnaryValues P L), ∀ (a b : Fin 1 → Fin L.order) (ra rb : ℝ),
      T a = ra → T b = rb → 0 < ra → 0 < rb → ra = rb) := by
  refine ⟨Structure.Rectangular.ordinary_unaryTest P L nh, ?_, ?_, ?_⟩
  · intro f hf a b ra rb ea eb hra hrb
    have fa : f a ≠ 0 := fun h => by
      rw [h, map_zero] at ea; exact hra.ne' (by exact_mod_cast ea.symm)
    have fb : f b ≠ 0 := fun h => by
      rw [h, map_zero] at eb; exact hrb.ne' (by exact_mod_cast eb.symm)
    have htor := Structure.Rectangular.ordinary_unaryTest P L nh f hf a b fa fb
    obtain ⟨k, hk, hzk⟩ := isOfFinOrder_iff_pow_eq_one.mp htor
    refine eq_of_ratio_mem (P := P) hra hrb ⟨_, ⟨k, hk, hzk⟩, ?_⟩
    rw [map_div₀, ea, eb]
  · intro T hT a b ha hb
    obtain ⟨z, ⟨k, hk, hzk⟩, hz⟩ := evenUnaryLimit_ratio_mem nh hT ha hb
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, ?_⟩
    rw [← hz, ← map_pow, hzk, map_one]
  · intro T hT a b ra rb ea eb hra hrb
    have ha : T a ≠ 0 := by rw [ea]; exact_mod_cast hra.ne'
    have hb : T b ≠ 0 := by rw [eb]; exact_mod_cast hrb.ne'
    have := evenUnaryLimit_ratio_mem nh hT ha hb
    rw [ea, eb] at this
    exact eq_of_ratio_mem hra hrb this

/-- **Lemma 31.1 (unary test).** The printed statement: `SymPlGH.Paper.UnaryTestFull.lemma_31_1_printed_full`. -/
alias _root_.SymPlGH.Paper.PrintedFirstE.lemma_31_1_printed := SymPlGH.Paper.UnaryTestFull.lemma_31_1_printed_full

end SymPlGH.Paper.UnaryTestFull
