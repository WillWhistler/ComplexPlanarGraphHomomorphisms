module

public import SymPlGH.Evaluation.Odd.Overlap.Caps
public import SymPlGH.Evaluation.Summation.CapRule
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Positive cap steps and the support witness of the record

Lemma 15.23; Lemma 12.7 (positive tests and the cap rule).

At step `j` of the cap order the state `t_j(z)` has a positive reduced operator `M_z` on the
next bounded interval `Y` (Section 15). Under Lemma 15.21 for the kernel
`K(z,z') = Tr(M_z M_{z'})` (Section 15), the kernel relation on the support is equality
of the reduced operators (`Overlap.positiveTest_iff`), distinct nonzero reduced operators have
pairwise product zero, and there are at most `dim Y` of them (`card_range_le`). A test that
depends only on `M_z`, such as the cap test `Tr(M_z κ^*κ) ≠ 0`, is constant on the classes.
So one cap step satisfies the hypotheses of the class union program
(`classUnionHypotheses_of_positive`), with the classes numbered in `Fin r` for any
`r ≥ dim Y`.

* `PositiveCapStep`: the data of one step at a context (the positive family, R1, the
  preservation facts of Lemma 15.19, and the complete-tuple programs deciding the kernel and
  the test, Lemma 15.23).
* `capWitness_isSupportWitness_of_positive`: See Section 15. A frame of the
  first support and positive steps whose passing sets cut the support down to the support of
  the record give a support witness of the record.
* `capState`, `capState_eq_zero_iff`: the state after a cap vanishes exactly when the cap
  test `Tr(M κ̄ κ^T)` vanishes (Lemma 15.23: `z ∈ Σ_{j+1}` iff `tr_Y(M_z κ^*κ) > 0`).
* `reducedOperator_eq_zero_iff`: `M_z = 0` exactly when `t_j(z) = 0` (Lemma 15.23: `M_z` is
  nonzero exactly on `Σ_j`).
* `kernel_eq_trace`: the kernel `ζ(t_j(z)^*(1 ⊗ M_{z'} ⊗ 1) t_j(z))` of Lemma 15.23 is
  `Tr(M_{z'} M_z)`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.States

open Matrix SymPlGH.Evaluation.Odd.Overlap
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Evaluation.Summation
open scoped ComplexOrder

/-! ## Distinct positive operators of a kernel with one nonzero value -/

section Count

variable {ι : Type} [Fintype ι] {Z : Type}

/-- Pairwise orthogonal nonzero vectors are linearly independent. -/
theorem linearIndependent_of_orthogonal {S : Type} (v : S → ι → ℂ) (nonzero : ∀ s, v s ≠ 0)
    (orth : ∀ s t, s ≠ t → star (v s) ⬝ᵥ v t = 0) : LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro T c sum s hs
  have dot := congrArg (fun w => star (v s) ⬝ᵥ w) sum
  simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, smul_eq_mul] at dot
  rw [Finset.sum_eq_single s (fun t _ ne => by rw [orth s t (Ne.symm ne), mul_zero])
    (fun h => absurd hs h)] at dot
  exact (mul_eq_zero.mp dot).resolve_right (fun h => nonzero s (dotProduct_star_self_eq_zero.mp h))

/-- A nonzero Gram matrix has a nonzero column. -/
theorem exists_column_ne_zero {M : Matrix ι ι ℂ} (h : M ≠ 0) : ∃ i, (fun k => M k i) ≠ 0 := by
  by_contra none
  simp only [not_exists, not_not] at none
  apply h
  ext k i
  exact congrFun (none i) k

/-- **At most `dim Y` distinct nonzero members.** Distinct nonzero positive operators of a
kernel with one nonzero value have orthogonal ranges (Theorem 15.22 and Lemma 12.7), so
there are at most `card ι` of them. -/
theorem card_range_le [DecidableEq ι] (M : Z → Matrix ι ι ℂ) (pos : ∀ z, IsGram (M z))
    (R1 : OneNonzeroValue fun z w => (M z * M w).trace) (S : Finset (Matrix ι ι ℂ))
    (sub : ∀ A ∈ S, A ≠ 0 ∧ ∃ z, M z = A) : S.card ≤ Fintype.card ι := by
  classical
  have column : ∀ A : S, ∃ i, (fun k => (A : Matrix ι ι ℂ) k i) ≠ 0 :=
    fun A => exists_column_ne_zero (sub A A.2).1
  choose col hcol using column
  let v : S → ι → ℂ := fun A k => (A : Matrix ι ι ℂ) k (col A)
  have orth : ∀ A B : S, A ≠ B → star (v A) ⬝ᵥ v B = 0 := by
    intro A B ne
    obtain ⟨hA, z, hz⟩ := sub A A.2
    obtain ⟨hB, w, hw⟩ := sub B B.2
    have nz : M z ≠ 0 := by rw [hz]; exact hA
    have nw : M w ≠ 0 := by rw [hw]; exact hB
    have distinct : M z ≠ M w := by
      rw [hz, hw]
      exact fun e => ne (Subtype.ext e)
    rcases positiveTest M pos R1 nz nw with e | e
    · exact absurd e distinct
    · have zero : (M z * M w) (col A) (col B) = 0 := by rw [e]; rfl
      have herm := (pos z).isHermitian
      simp only [v, dotProduct, Pi.star_apply]
      rw [Matrix.mul_apply] at zero
      rw [← zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hz, ← hw]
      congr 1
      have := congrFun (congrFun herm (col A)) k
      rw [← this]
      rfl
  have indep := linearIndependent_of_orthogonal v (fun A => hcol A) orth
  have := indep.fintype_card_le_finrank
  simpa using this

end Count

/-! ## One positive cap step satisfies the class union hypotheses -/

section Step

variable {C : Type} (bits : BitEncoding C) {d : ℕ}
variable (same : Program (C × (List (Fin d) × List (Fin d))) Bool
  (prodBitEncoding bits (prodBitEncoding (wordBits d) (wordBits d))) boolBitEncoding)
variable (keep : Program (C × List (Fin d)) Bool (prodBitEncoding bits (wordBits d)) boolBitEncoding)
variable (r : ℕ) (operation : Fin d → Fin d → Fin d → Fin d)

/-- **One positive cap step at a context** (for Lemma 15.23). The
reduced operators `M z` of the states on the next interval are positive, their trace kernel
has one nonzero value (Lemma 15.21); the support is where `M z ≠ 0`; the test is a function
of `M z`; the support, the passing part and equality of the reduced operators are preserved
by the operation (Lemma 15.19); the program `same` decides the kernel `Tr(M_a M_b) ≠ 0`
and the program `keep` the test on complete supported tuples (Section 15); the interval has
at most `r` coordinates. -/
def PositiveCapStep (c : C) {n : ℕ} (support pass : (Fin n → Fin d) → Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (M : (Fin n → Fin d) → Matrix ι ι ℂ),
    (∀ z, IsGram (M z)) ∧
    OneNonzeroValue (fun z w => (M z * M w).trace) ∧
    (∀ z, support z ↔ M z ≠ 0) ∧
    (∀ a b, support a → support b → M a = M b → (pass a ↔ pass b)) ∧
    Fintype.card ι ≤ r ∧
    IsMalTsev operation ∧
    PreservesRelation operation support ∧
    PreservesRelation operation (fun a => support a ∧ pass a) ∧
    (∀ a b c a' b' c', support a → support b → support c → support a' → support b' →
      support c' → M a = M a' → M b = M b' → M c = M c' →
      M (tupleTernaryOperation operation a b c) = M (tupleTernaryOperation operation a' b' c')) ∧
    (∀ a b, support a → support b →
      (same.run (c, (List.ofFn a, List.ofFn b)) = true ↔ (M a * M b).trace ≠ 0)) ∧
    (∀ a, support a → (keep.run (c, List.ofFn a) = true ↔ pass a))

/-- **The class union hypotheses from a positive cap step.** The classes are the distinct
reduced operators, numbered in `Fin r`. -/
theorem classUnionHypotheses_of_positive (c : C) {n : ℕ} {support pass : (Fin n → Fin d) → Prop}
    (step : PositiveCapStep bits same keep r operation c support pass) (positive : 0 < r) :
    ∃ cls : (Fin n → Fin d) → Fin r,
      ClassUnionHypotheses bits same keep r operation c support cls pass := by
  classical
  obtain ⟨ι, _, _, M, pos, R1, hsupp, passConst, card, malTsev, preserves, unionPreserved,
    kernelPreserved, compare, test⟩ := step
  -- the distinct reduced operators on the support
  let S : Finset (Matrix ι ι ℂ) :=
    (Finset.univ.filter fun z : Fin n → Fin d => support z).image M
  have sub : ∀ A ∈ S, A ≠ 0 ∧ ∃ z, M z = A := by
    intro A hA
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨(hsupp z).mp (Finset.mem_filter.mp hz).2, z, rfl⟩
  have size : S.card ≤ r := (card_range_le M pos R1 S sub).trans card
  let index : S ↪ Fin r :=
    (S.equivFin.toEmbedding).trans (Fin.castLEEmb size)
  let cls : (Fin n → Fin d) → Fin r := fun z =>
    if h : support z then index ⟨M z, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h⟩, rfl⟩⟩ else ⟨0, positive⟩
  have clsEq : ∀ a b, support a → support b → (cls a = cls b ↔ M a = M b) := by
    intro a b ha hb
    simp only [cls, ha, hb, ↓reduceDIte]
    constructor
    · intro h
      exact congrArg Subtype.val (index.injective h)
    · intro h
      congr 1
      exact Subtype.ext h
  refine ⟨cls, ⟨malTsev, preserves, ?_, ?_, test, ?_, unionPreserved⟩⟩
  · intro a b c' a' b' c'' ha hb hc ha' hb' hc' ea eb ec
    have sa := preserves a b c' ha hb hc
    have sa' := preserves a' b' c'' ha' hb' hc'
    exact (clsEq _ _ sa sa').mpr (kernelPreserved a b c' a' b' c'' ha hb hc ha' hb' hc'
      ((clsEq a a' ha ha').mp ea) ((clsEq b b' hb hb').mp eb) ((clsEq c' c'' hc hc').mp ec))
  · intro a b ha hb
    rw [compare a b ha hb, clsEq a b ha hb]
    exact positiveTest_iff M pos R1 ((hsupp a).mp ha) ((hsupp b).mp hb)
  · intro a b ha hb e
    exact passConst a b ha hb ((clsEq a b ha hb).mp e)

end Step

/-! ## The witness through all caps -/

section Witness

variable {C : Type} (bits : BitEncoding C) {E : Type} (ebits : BitEncoding E) {d : ℕ}
variable (same : Program (E × (List (Fin d) × List (Fin d))) Bool
  (prodBitEncoding ebits (prodBitEncoding (wordBits d) (wordBits d))) boolBitEncoding)
variable (keep : Program (E × List (Fin d)) Bool (prodBitEncoding ebits (wordBits d)) boolBitEncoding)
variable (r : ℕ) (positive : 0 < r) (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)

/-- **(for Lemma 15.23).** A frame of the first support `Σ_0` (the extension
test of the doubled tree), and positive cap steps, one per arc in the cap order, whose
passing sets cut `Σ_j` down to `Σ_{j+1}` and end at the support of the record, give a support
witness of the record. -/
theorem capWitness_isSupportWitness_of_positive (K : PlanarCounting.Statement.ExactFieldPresentation)
    (start : Program C (RecordFrameCode d) bits (recordFrameCodeBits d))
    (stepList : Program C (List E) bits (listBitEncoding ebits)) (c : C) {n : ℕ}
    (record : (Fin n → Fin d) → K.K) (support : ℕ → (Fin n → Fin d) → Prop)
    (pass : ℕ → (Fin n → Fin d) → Prop)
    (next : ∀ j, support (j + 1) = fun a => support j a ∧ pass j a)
    (steps : ∀ j (h : j < (stepList.run c).length),
      PositiveCapStep ebits same keep r operation (stepList.run c)[j] (support j) (pass j))
    (first : RecordFrameFor (support 0) (start.run c))
    (last : support (stepList.run c).length = fun z => record z ≠ 0) :
    IsSupportWitness K record
      ((capWitness ebits same keep r positive fallback operation bits start stepList).run c) := by
  classical
  have exists_cls : ∀ j, ∃ cls : (Fin n → Fin d) → Fin r, ∀ h : j < (stepList.run c).length,
      ClassUnionHypotheses ebits same keep r operation (stepList.run c)[j] (support j) cls (pass j) := by
    intro j
    by_cases h : j < (stepList.run c).length
    · obtain ⟨cls, hyp⟩ := classUnionHypotheses_of_positive ebits same keep r operation _
        (steps j h) positive
      exact ⟨cls, fun _ => hyp⟩
    · exact ⟨fun _ => ⟨0, positive⟩, fun h' => absurd h' h⟩
  choose cls hcls using exists_cls
  exact capWitness_isSupportWitness ebits same keep r positive fallback operation bits K start
    stepList c record support cls pass next (fun j h => hcls j h) first last

end Witness

/-! ## States, caps and reduced operators -/

section States

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- The state after the cap `κ` on the middle interval (Section 15). -/
def capState (t : A × B × C → ℂ) (κ : B → ℂ) : A × C → ℂ :=
  fun p => ∑ b, κ b * t (p.1, b, p.2)

/-- `Σ |x_i|² = 0` forces `x = 0`. -/
theorem sum_mul_star_eq_zero_iff {S : Type} [Fintype S] (x : S → ℂ) :
    ∑ s, x s * star (x s) = 0 ↔ x = 0 := by
  have : ∑ s, x s * star (x s) = star (star x ⬝ᵥ x) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  rw [this, star_eq_zero, dotProduct_star_self_eq_zero]

/-- **`M_z` is nonzero exactly on `Σ_j`** (Section 15). -/
theorem reducedOperator_eq_zero_iff (t : A × B × C → ℂ) :
    reducedOperator t = 0 ↔ t = 0 := by
  constructor
  · intro h
    have tr : (reducedOperator t).trace = 0 := by rw [h, Matrix.trace_zero]
    have : ∑ p : A × B × C, t p * star (t p) = 0 := by
      rw [← tr]
      simp only [Matrix.trace, Matrix.diag_apply, reducedOperator, Matrix.of_apply,
        Fintype.sum_prod_type]
      exact Finset.sum_comm
    exact (sum_mul_star_eq_zero_iff t).mp this
  · rintro rfl
    ext b b'
    simp [reducedOperator]

end States

end SymPlGH.Evaluation.Odd.States
