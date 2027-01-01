module

public import SymPlGH.Evaluation.Odd.Record.ChargedRoot

/-!
# The algebraic minimal central idempotents sum to the unit

Theorem 15.1, Theorem 15.20 (the datum is read in a number field), Lemma 15.24
(the blocks of `e R`).

When the product and the unit of a reference have algebraic entries, every central idempotent `h` with algebraic
entries is a sum of nonzero central idempotents `e_j` with algebraic entries on each of which every central element is
a scalar (`ComplexRecordData.exists_atomFamily_algebraic_under`): take `e ≤ h` of
`exists_minimal_central_idem_algebraic_under` and continue with the central idempotent `h − e`, whose left
multiplication has smaller rank (`rank_lt_of_lt`). At `h = 1` (`exists_atomFamily_algebraic`); at a resolved frame
whose product and unit are algebraic (`exists_resolvedAtomFamily`), and at the compressed frame algebra of a slot
resolution with algebraic crossings and coordinates (`exists_compAtomFamily`), which do not depend on the coupons.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record

namespace ComplexRecordData

variable {C : ComplexRecordData}

/-- The product respects subtraction in the left factor. -/
theorem prod_sub_left (a b c : Fin C.rdim → ℂ) : C.prod (a - b) c = C.prod a c - C.prod b c := by
  funext i
  simp only [prod, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- The product respects subtraction in the right factor. -/
theorem prod_sub_right (a b c : Fin C.rdim → ℂ) : C.prod a (b - c) = C.prod a b - C.prod a c := by
  funext i
  simp only [prod, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Central elements are closed under subtraction. -/
theorem sub_central {a b : Fin C.rdim → ℂ} (ha : C.IsCentral a) (hb : C.IsCentral b) : C.IsCentral (a - b) := by
  have h := add_central ha (smul_central (-1) hb)
  rwa [neg_one_smul, ← sub_eq_add_neg] at h

/-- **An algebraic central idempotent is a sum of algebraic minimal central idempotents** (Section 15):
nonzero central idempotents with algebraic entries, on each of which every central element is a scalar. -/
theorem exists_atomFamily_algebraic_under (laws : C.ReferenceLaws)
    (hmul : ∀ i ab, IsAlgebraic ℚ (C.mul i ab)) (hunit : ∀ i, IsAlgebraic ℚ (C.unit i)) :
    ∀ (r : ℕ) (h : Fin C.rdim → ℂ), (C.leftMul h).rank = r → C.IsCentral h → C.prod h h = h →
      (∀ i, IsAlgebraic ℚ (h i)) →
      ∃ (m : ℕ) (e : Fin m → Fin C.rdim → ℂ), (∀ j, C.IsCentral (e j) ∧ C.prod (e j) (e j) = e j ∧ e j ≠ 0 ∧
        (∀ z, C.IsCentral z → ∃ c : ℂ, C.prod z (e j) = c • e j) ∧ ∀ i, IsAlgebraic ℚ (e j i)) ∧
        ∑ j, e j = h := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro h hr hhc hhi hha
    by_cases h0 : h = 0
    · subst h0
      exact ⟨0, Fin.elim0, fun j => j.elim0, by simp⟩
    obtain ⟨e, hec, hei, he0, hemin, hea, hhe⟩ :=
      exists_minimal_central_idem_algebraic_under laws hmul hunit hhc hhi h0 hha
    have heh : C.prod e h = e := by rw [← (isCentral_iff_prod h).mp hhc e, hhe]
    have hc' : C.IsCentral (h - e) := sub_central hhc hec
    have hhd : C.prod h (h - e) = h - e := by rw [prod_sub_right, hhi, hhe]
    have hdh : C.prod (h - e) h = h - e := by rw [prod_sub_left, hhi, heh]
    have hi' : C.prod (h - e) (h - e) = h - e := by
      rw [prod_sub_left, hhd, prod_sub_right, heh, hei, sub_self, sub_zero]
    have ha' : ∀ i, IsAlgebraic ℚ ((h - e) i) := fun i => (hha i).sub (hea i)
    have hlt : (C.leftMul (h - e)).rank < r := by
      rw [← hr]
      refine rank_lt_of_lt (by rw [← leftMul_prod laws, hhi]) (by rw [← leftMul_prod laws, hhd])
        (by rw [← leftMul_prod laws, hi']) (by rw [← leftMul_prod laws, hdh]) fun heq => he0 ?_
      have h1 := leftMul_unit laws (h - e)
      rw [heq, leftMul_unit laws] at h1
      exact sub_eq_self.mp h1.symm
    obtain ⟨m, f, hf, hsum⟩ := ih _ hlt (h - e) rfl hc' hi' ha'
    refine ⟨m + 1, Fin.cons e f, fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]
        exact ⟨hec, hei, he0, hemin, hea⟩
      · simp only [Fin.cons_succ]
        exact hf j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hsum]
      abel

/-- **The algebraic minimal central idempotents sum to the unit** (Section 15). -/
theorem exists_atomFamily_algebraic (laws : C.ReferenceLaws)
    (hmul : ∀ i ab, IsAlgebraic ℚ (C.mul i ab)) (hunit : ∀ i, IsAlgebraic ℚ (C.unit i)) :
    ∃ (m : ℕ) (e : Fin m → Fin C.rdim → ℂ), (∀ j, C.IsCentral (e j) ∧ C.prod (e j) (e j) = e j ∧ e j ≠ 0 ∧
      (∀ z, C.IsCentral z → ∃ c : ℂ, C.prod z (e j) = c • e j) ∧ ∀ i, IsAlgebraic ℚ (e j i)) ∧
      ∑ j, e j = C.unit :=
  exists_atomFamily_algebraic_under laws hmul hunit _ C.unit rfl (unit_central laws) (prod_unit laws _) hunit

end ComplexRecordData

section Resolved

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}

/-- **The algebraic minimal central idempotents of a resolved frame sum to its unit** (Section 15), for
a frame whose product and unit have algebraic entries: nonzero central idempotents with algebraic entries, on each of
which every central element is a scalar, stated at the reference of a datum on the frame. -/
theorem exists_resolvedAtomFamily {letters : ℕ} {dim : Fin letters → ℕ} {dual : Fin letters → Fin letters}
    (hmul : ∀ i p, IsAlgebraic ℚ (Fr.mul i p)) (hunit : ∀ i, IsAlgebraic ℚ (Fr.unit i))
    (Lt : ResolvedLetters Fr letters dim) (I : ResolvedRecordInputs slots k letters dim dual) :
    ∃ (m : ℕ) (e : Fin m → Fin k → ℂ), (∀ j, (∀ i, IsAlgebraic ℚ (e j i)) ∧ (resolvedData Fr Lt I).IsCentral (e j) ∧
      (resolvedData Fr Lt I).prod (e j) (e j) = e j ∧ e j ≠ 0 ∧
      ∀ z, (resolvedData Fr Lt I).IsCentral z → ∃ c : ℂ, (resolvedData Fr Lt I).prod z (e j) = c • e j) ∧
      ∑ j, e j = Fr.unit := by
  obtain ⟨m, e, he, hsum⟩ := ComplexRecordData.exists_atomFamily_algebraic (resolvedReferenceLaws Fr Lt I) hmul hunit
  exact ⟨m, e, fun j => ⟨(he j).2.2.2.2, (he j).1, (he j).2.1, (he j).2.2.1, (he j).2.2.2.1⟩, hsum⟩

end Resolved

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k) (letters : ℕ) (oldDim : Fin letters → ℕ) (carrier : ∀ x, F.Carrier (Fin (oldDim x)))
  (dual : Fin letters → Fin letters)

/-- **The algebraic minimal central idempotents of the compressed frame algebra sum to its unit**
(Section 15), for a slot resolution with algebraic crossings and coordinates: nonzero central idempotents with algebraic
entries, on each of which every central element is a scalar (`exists_resolvedAtomFamily` at the resolved frame of
`R`). -/
theorem exists_compAtomFamily (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y))
    (ι_algebraic : ∀ x i, IsAlgebraic ℚ (R.ι x i))
    (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k) :
    ∃ (m : ℕ) (e : Fin m → Fin k → ℂ), (∀ j, (∀ i, IsAlgebraic ℚ (e j i)) ∧ CompCentral (R := R) (e j) ∧
      compProd (R := R) (e j) (e j) = e j ∧ e j ≠ 0 ∧
      ∀ z, CompCentral (R := R) z → ∃ c : ℂ, compProd (R := R) z (e j) = c • e j) ∧
      ∑ j, e j = R.ιᴴ *ᵥ F.frameUnit sort :=
  exists_resolvedAtomFamily (R.resolvedFrame_algebraic cross_algebraic ι_algebraic).mul
    (R.resolvedFrame_algebraic cross_algebraic ι_algebraic).unit
    ((EvenLetterFamily.ofOld letters oldDim carrier dual).resolvedLetters R) (I.toResolved _ sort fun _ _ => 0)

end SymPlGH.Evaluation.Odd.Record
