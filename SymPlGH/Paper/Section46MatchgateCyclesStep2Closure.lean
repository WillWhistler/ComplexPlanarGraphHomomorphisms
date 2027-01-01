module

public import SymPlGH.Paper.Section46MatchgateCyclesStep2Entries

/-!
# Lemma 46.7, step 2: the class `𝒢` is closed under products and under `Rev`

* `matchgateClass_mul_mem`: `A, B ∈ 𝒢 ⇒ A B ∈ 𝒢`.
* `matchgateClass_revOp_conj_mem`: `A ∈ 𝒢 ⇒ Rev A Rev ∈ 𝒢`. Entrywise, reversing the bits turns
  `jwSign D j` into `-σ(D) jwSign (rev D) (rev j)`, so `Rev A Rev` has the row and column
  expressions of `A` at the reversed sets, multiplied by `-σ(α ∆ α')` and `-σ(β ∆ β')`; these
  two signs agree on the support by the parity of `A`.
-/

@[expose] public section

namespace SymPlGH.Paper.MatchgateCycles

open Matrix Finset
open scoped Kronecker symmDiff

variable {l : ℕ}

/-! ## Products -/

theorem parityOp_conj_mul (A B : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ) :
    parityOp l * (A * B) * parityOp l =
      (parityOp l * A * parityOp l) * (parityOp l * B * parityOp l) := by
  calc parityOp l * (A * B) * parityOp l = parityOp l * A * 1 * B * parityOp l := by
        rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = parityOp l * A * (parityOp l * parityOp l) * B * parityOp l := by
        rw [parityOp_mul_parityOp]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem HasParity.mul {A B : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ} (hA : HasParity A)
    (hB : HasParity B) : HasParity (A * B) := by
  unfold HasParity
  rw [parityOp_conj_mul]
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> rw [hA, hB]
  · exact Or.inl rfl
  · exact Or.inr (Matrix.mul_neg _ _)
  · exact Or.inr (Matrix.neg_mul _ _)
  · exact Or.inl (neg_mul_neg _ _)

theorem matchgateClass_mul_mem {A B : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ}
    (hA : A ∈ matchgateClass l) (hB : B ∈ matchgateClass l) : A * B ∈ matchgateClass l := by
  refine ⟨hA.1.mul hB.1, ?_⟩
  rw [mul_kronecker_mul, ← Matrix.mul_assoc, hA.2, Matrix.mul_assoc, hB.2, Matrix.mul_assoc]

/-! ## Reversal of the bits -/

theorem mem_revSet (S : Finset (Fin l)) (i : Fin l) : i ∈ revSet l S ↔ Fin.rev i ∈ S := by
  rw [revSet, Finset.mem_map_equiv]
  rfl

theorem revSet_revSet (S : Finset (Fin l)) : revSet l (revSet l S) = S := by
  ext i
  rw [mem_revSet, mem_revSet, Fin.rev_rev]

theorem revSet_symmDiff (S T : Finset (Fin l)) :
    revSet l (S ∆ T) = revSet l S ∆ revSet l T := by
  ext i
  simp only [mem_revSet, mem_symmDiff]

theorem revSet_singleton (j : Fin l) : revSet l {j} = {Fin.rev j} := by
  ext i
  rw [mem_revSet, mem_singleton, mem_singleton]
  constructor
  · intro h; rw [← h, Fin.rev_rev]
  · intro h; rw [h, Fin.rev_rev]

theorem card_revSet (S : Finset (Fin l)) : (revSet l S).card = S.card := card_map _

theorem setSign_revSet (S : Finset (Fin l)) : setSign (revSet l S) = setSign S := by
  rw [setSign, setSign, card_revSet]

theorem revSet_eq_iff (S U : Finset (Fin l)) : S = revSet l U ↔ U = revSet l S := by
  constructor
  · rintro rfl; rw [revSet_revSet]
  · rintro rfl; rw [revSet_revSet]

theorem revOp_conj_apply (A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ) (x y : Finset (Fin l)) :
    (revOp l * A * revOp l) x y = A (revSet l x) (revSet l y) := by
  have h1 : ∀ z, (revOp l * A) x z = A (revSet l x) z := by
    intro z
    rw [Matrix.mul_apply]
    simp_rw [revOp, Matrix.of_apply, revSet_eq_iff x, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' univ (revSet l x) (fun U => A U z)]
    simp
  rw [Matrix.mul_apply]
  simp_rw [h1, revOp, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' univ (revSet l y) (fun U => A (revSet l x) U)]
  simp

theorem card_filter_lt_add_gt (E : Finset (Fin l)) {j : Fin l} (hj : j ∈ E) :
    (E.filter (· < j)).card + (E.filter (j < ·)).card + 1 = E.card := by
  have h := Finset.card_filter_add_card_filter_not (s := E) (fun i => i < j)
  have h2 : E.filter (fun i => ¬ i < j) = insert j (E.filter (j < ·)) := by
    ext i
    simp only [mem_filter, mem_insert, not_lt]
    constructor
    · rintro ⟨hi, hji⟩
      rcases hji.lt_or_eq with hlt | heq
      · exact Or.inr ⟨hi, hlt⟩
      · exact Or.inl heq.symm
    · rintro (rfl | ⟨hi, hlt⟩)
      · exact ⟨hj, le_refl _⟩
      · exact ⟨hi, hlt.le⟩
  rw [h2, card_insert_of_notMem (by simp)] at h
  omega

theorem neg_one_pow_card_filter_gt (E : Finset (Fin l)) {j : Fin l} (hj : j ∈ E) :
    (-1 : ℂ) ^ (E.filter (j < ·)).card = -(setSign E * jwSign E j) := by
  have hc := card_filter_lt_add_gt E hj
  have hs : setSign E = jwSign E j * (-1) ^ (E.filter (j < ·)).card * (-1) := by
    rw [setSign, ← hc, pow_add, pow_add, pow_one, jwSign]
  rw [hs]
  linear_combination (-(-1 : ℂ) ^ (E.filter (j < ·)).card) * jwSign_mul_self E j

theorem jwSign_revSet (D : Finset (Fin l)) {j : Fin l} (hj : j ∈ D) :
    jwSign (revSet l D) (Fin.rev j) = -(setSign D * jwSign D j) := by
  rw [← neg_one_pow_card_filter_gt D hj, jwSign, revSet, Finset.filter_map, card_map]
  congr 2
  ext i
  simp only [mem_filter, Function.comp_apply, Equiv.coe_toEmbedding, Fin.revPerm_apply,
    Fin.rev_lt_rev]

theorem rowExpr_revOp_conj (A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ)
    (α α' β β' : Finset (Fin l)) :
    rowExpr (revOp l * A * revOp l) α α' β β' =
      -setSign (α ∆ α') * rowExpr A (revSet l α) (revSet l α') (revSet l β) (revSet l β') := by
  rw [rowExpr, rowExpr, ← revSet_symmDiff, revSet, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have e1 : revSet l α ∆ {Fin.revPerm.toEmbedding j} = revSet l (α ∆ {j}) := by
    rw [revSet_symmDiff, revSet_singleton]; rfl
  have e2 : revSet l α' ∆ {Fin.revPerm.toEmbedding j} = revSet l (α' ∆ {j}) := by
    rw [revSet_symmDiff, revSet_singleton]; rfl
  rw [e1, e2, revOp_conj_apply, revOp_conj_apply]
  have hs := jwSign_revSet (α ∆ α') hj
  change jwSign (revSet l (α ∆ α')) (Fin.rev j) = _ at hs
  change _ = -setSign (α ∆ α') * (jwSign (revSet l (α ∆ α')) (Fin.rev j) * _ * _)
  rw [hs]
  linear_combination (-jwSign (α ∆ α') j * A (revSet l (α ∆ {j})) (revSet l β) *
    A (revSet l (α' ∆ {j})) (revSet l β')) * setSign_mul_self (α ∆ α')

theorem colExpr_revOp_conj (A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ)
    (α α' β β' : Finset (Fin l)) :
    colExpr (revOp l * A * revOp l) α α' β β' =
      -setSign (β ∆ β') * colExpr A (revSet l α) (revSet l α') (revSet l β) (revSet l β') := by
  rw [colExpr, colExpr, ← revSet_symmDiff, revSet, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have e1 : revSet l β ∆ {Fin.revPerm.toEmbedding j} = revSet l (β ∆ {j}) := by
    rw [revSet_symmDiff, revSet_singleton]; rfl
  have e2 : revSet l β' ∆ {Fin.revPerm.toEmbedding j} = revSet l (β' ∆ {j}) := by
    rw [revSet_symmDiff, revSet_singleton]; rfl
  rw [e1, e2, revOp_conj_apply, revOp_conj_apply]
  have hs := jwSign_revSet (β ∆ β') hj
  change jwSign (revSet l (β ∆ β')) (Fin.rev j) = _ at hs
  change _ = -setSign (β ∆ β') * (jwSign (revSet l (β ∆ β')) (Fin.rev j) * _ * _)
  rw [hs]
  linear_combination (-jwSign (β ∆ β') j * A (revSet l α) (revSet l (β ∆ {j})) *
    A (revSet l α') (revSet l (β' ∆ {j}))) * setSign_mul_self (β ∆ β')

theorem HasParity.revOp_conj {A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ} (hA : HasParity A) :
    HasParity (revOp l * A * revOp l) := by
  obtain ⟨e, he, h⟩ := (hasParity_iff A).1 hA
  refine (hasParity_iff _).2 ⟨e, he, fun x y => ?_⟩
  rw [revOp_conj_apply, ← setSign_revSet x, ← setSign_revSet y, h]

theorem matchgateClass_revOp_conj_mem {A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ}
    (hA : A ∈ matchgateClass l) : revOp l * A * revOp l ∈ matchgateClass l := by
  refine ⟨hA.1.revOp_conj, (commute_iff_entries _).2 fun α α' β β' => ?_⟩
  have hc := (commute_iff_entries A).1 hA.2 (revSet l α) (revSet l α') (revSet l β) (revSet l β')
  have hs := colExpr_sign hA.1 (revSet l α) (revSet l α') (revSet l β) (revSet l β')
  rw [← revSet_symmDiff, ← revSet_symmDiff, setSign_revSet, setSign_revSet] at hs
  rw [rowExpr_revOp_conj, colExpr_revOp_conj, hc]
  linear_combination setSign (α ∆ α') * hs -
    setSign (β ∆ β') * colExpr A (revSet l α) (revSet l α') (revSet l β) (revSet l β') *
      setSign_mul_self (α ∆ α')

end SymPlGH.Paper.MatchgateCycles
