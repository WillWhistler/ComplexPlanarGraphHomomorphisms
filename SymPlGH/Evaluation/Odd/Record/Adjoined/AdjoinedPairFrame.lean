module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairOld
public import SymPlGH.Evaluation.Odd.Codes.FrobPlaceMulCons

/-!
# The merge of a pair into the pairs, letter by letter (Lemma 15.17 and Section 13)

Lemma 15.17 and Section 13.

In the coordinates of the old word of the pairs:

* `FrameChain.pairMerge_eq_mat`: the merge of a pair into the pair at `j` is the left multiplication of the word of
  the pairs by the two codes at the places of the pair; `FrameChain.pairLeftMul_eq_mat` for one pair;
* `FrameChain.pairPass_pair`: a pair passing the slots of one pair is the adjoint of the passage of the pairs;
* `FrameChain.pairMerge_zero`: the merge into the first pair is the left multiplication of the first pair, the other
  pairs unchanged; `FrameChain.pairMerge_succ`: the merge into a later pair is the pair passing the first pair, then
  merging into the later pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)
open scoped Matrix Kronecker

namespace FrameChain

/-! ### The frame of the pairs -/

section PairFrame

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G)

/-- **The merge of a pair into the pairs is the left multiplication of the word of the pairs at the two places of the
pair.** -/
theorem pairMerge_eq_mat (n : ℕ) (j : Fin n) (hq : 2 * (j : ℕ) + 1 < (oldWord τ (pairSlotSorts n)).length)
    (hc : (oldWord τ (pairSlotSorts n)).get ⟨2 * j, Nat.lt_of_succ_lt hq⟩ = Sum.inl false)
    (hd : (oldWord τ (pairSlotSorts n)).get ⟨2 * j + 1, hq⟩ = Sum.inl true) (f' f : Fin n → F.X false × F.X true)
    (a : F.X false) (b : F.X true) :
    mat ((F.toFrob.sum G M).leftAt2 (oldWord τ (pairSlotSorts n)) (2 * j) hq (Sum.inl false) (Sum.inl true) hc hd)
        ((tupWord F G M (pairSlotSorts n)).symm ((pairSlotTupEquiv F n).symm f'))
        ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl false)
          (Sum.inl true :: oldWord τ (pairSlotSorts n))).symm (oldPoint F G M false a,
          (wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl true) (oldWord τ (pairSlotSorts n))).symm
            (oldPoint F G M true b, (tupWord F G M (pairSlotSorts n)).symm ((pairSlotTupEquiv F n).symm f)))) =
      pairMerge F n j f' ((a, b), f) := by
  rw [(F.toFrob.sum G M).mat_leftAt2_insert_apply, wordProj_oldWord F G M]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  rw [sum_tup F G M (pairSlotSorts n), ← (pairSlotTupEquiv F n).symm.sum_comp]
  simp only [mat_insertAt2_pairs F G M n j hq hc hd, pairMerge, Matrix.of_apply, leftMulM]
  rw [← (pairSlotTupEquiv F n).symm.sum_comp]
  refine Finset.sum_congr rfl fun f₀ _ => ?_
  rw [Equiv.apply_symm_apply, ← mat_wordMul F G M (pairSlotSorts n)]
  rfl

/-- **The left multiplication by a point of a pair is the left multiplication of the word of the pair at its two
places.** -/
theorem pairLeftMul_eq_mat (hq : 0 + 1 < (oldWord τ ![false, true]).length)
    (hc : (oldWord τ ![false, true]).get ⟨0, Nat.lt_of_succ_lt hq⟩ = Sum.inl false)
    (hd : (oldWord τ ![false, true]).get ⟨0 + 1, hq⟩ = Sum.inl true) (x' x : F.X false × F.X true)
    (a : F.X false) (b : F.X true) :
    mat ((F.toFrob.sum G M).leftAt2 (oldWord τ ![false, true]) 0 hq (Sum.inl false) (Sum.inl true) hc hd)
        ((tupWord F G M ![false, true]).symm ((pairTupEquiv' F).symm x'))
        ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl false)
          (Sum.inl true :: oldWord τ ![false, true])).symm (oldPoint F G M false a,
          (wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl true) (oldWord τ ![false, true])).symm
            (oldPoint F G M true b, (tupWord F G M ![false, true]).symm ((pairTupEquiv' F).symm x)))) =
      pairLeftMul F (a, b) x' x := by
  rw [(F.toFrob.sum G M).mat_leftAt2_insert_apply, wordProj_oldWord F G M]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  rw [sum_tup F G M ![false, true], ← (pairTupEquiv' F).symm.sum_comp]
  have hins : ∀ x₀ : F.X false × F.X true,
      mat ((F.toFrob.sum G M).insertAt2 0 (oldWord τ ![false, true]) hq (Sum.inl false) (Sum.inl true) hc hd)
        ((tupWord F G M ![false, true]).symm ((pairTupEquiv' F).symm x₀))
        ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl false) [Sum.inl true]).symm
          (oldPoint F G M false a, (wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl true) []).symm
            (oldPoint F G M true b, ()))) = if x₀ = (a, b) then 1 else 0 := by
    intro x₀
    show (if x₀.1 = a then (1 : ℂ) else 0) * ((if x₀.2 = b then (1 : ℂ) else 0) * 1) *
      (1 : Matrix Unit Unit ℂ) () () = _
    rw [Matrix.one_apply_eq, mul_one, mul_one]
    by_cases h1 : x₀.1 = a <;> by_cases h2 : x₀.2 = b <;> simp [h1, h2, Prod.ext_iff]
  simp only [hins, pairLeftMul, Matrix.submatrix_apply, Matrix.of_apply, leftMulM]
  rw [← (pairTupEquiv' F).symm.sum_comp]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [Equiv.apply_symm_apply, ← mat_wordMul F G M ![false, true]]
  rfl

/-- **A pair passing the slots of one pair is the adjoint of the passage of the pairs.** -/
theorem pairPass_pair (x' x : F.Tup ![false, true]) (p' p : F.X false × F.X true) :
    pairPass F ![false, true] (x', p') (p, x) = (pairPassPair F)ᴴ (pairTupEquiv' F x', p') (p, pairTupEquiv' F x) := by
  have hL : pairPass F ![false, true] (x', p') (p, x) = ∑ p₁ : F.X false × F.X true,
      (∑ x₁, F.cross false false (x' 0, p₁.1) (p.1, x₁) * F.cross true false (x₁, p₁.2) (p.2, x 0)) *
        (∑ x₂, F.cross false true (x' 1, p'.1) (p₁.1, x₂) * F.cross true true (x₂, p'.2) (p₁.2, x 1)) := by
    simp only [pairPass, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rfl
  have hR : (pairPassPair F)ᴴ (pairTupEquiv' F x', p') (p, pairTupEquiv' F x) = ∑ p₁ : F.X false × F.X true,
      (∑ x₁, F.cross false false (x' 0, p₁.1) (p.1, x₁) * F.cross true false (x₁, p₁.2) (p.2, x 0)) *
        (∑ x₂, F.cross false true (x' 1, p'.1) (p₁.1, x₂) * F.cross true true (x₂, p'.2) (p₁.2, x 1)) := by
    show star (∑ y₁ : F.X false × F.X true,
      star (successiveCablePassage (F.cross false false) (F.cross true false) ((pairTupEquiv' F x').1, y₁)
        (p, (pairTupEquiv' F x).1)) *
      star (successiveCablePassage (F.cross false true) (F.cross true true) ((pairTupEquiv' F x').2, p')
        (y₁, (pairTupEquiv' F x).2))) = _
    rw [star_sum]
    simp only [star_mul', star_star]
    rfl
  rw [hL, hR]

end PairFrame


/-! ### The recursion of the merge -/

section MergeRec

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G)

/-- The point of the word of `n + 1` pairs, split after the first pair. -/
theorem tupWord_pairs_succ_symm (n : ℕ) (f : Fin (n + 1) → F.X false × F.X true) :
    (tupWord F G M (pairSlotSorts (n + 1))).symm ((pairSlotTupEquiv F (n + 1)).symm f) =
      (wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ ![false, true])
        (oldWord τ (pairSlotSorts n))).symm ((tupWord F G M ![false, true]).symm ((pairTupEquiv' F).symm (f 0)),
          (tupWord F G M (pairSlotSorts n)).symm ((pairSlotTupEquiv F n).symm (Fin.tail f))) :=
  rfl

/-- A pair in front of the word of `n + 1` pairs, the word split after the first pair. -/
theorem pairs_front_succ_symm (n : ℕ) (a : F.X false) (b : F.X true) (f : Fin (n + 1) → F.X false × F.X true) :
    (wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl false)
      (Sum.inl true :: oldWord τ (pairSlotSorts (n + 1)))).symm (oldPoint F G M false a,
      (wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl true) (oldWord τ (pairSlotSorts (n + 1)))).symm
        (oldPoint F G M true b, (tupWord F G M (pairSlotSorts (n + 1))).symm ((pairSlotTupEquiv F (n + 1)).symm f))) =
    (wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl false)
      (Sum.inl true :: (oldWord τ ![false, true] ++ oldWord τ (pairSlotSorts n)))).symm (oldPoint F G M false a,
      (wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl true)
        (oldWord τ ![false, true] ++ oldWord τ (pairSlotSorts n))).symm (oldPoint F G M true b,
        (wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ ![false, true])
          (oldWord τ (pairSlotSorts n))).symm ((tupWord F G M ![false, true]).symm ((pairTupEquiv' F).symm (f 0)),
            (tupWord F G M (pairSlotSorts n)).symm ((pairSlotTupEquiv F n).symm (Fin.tail f))))) :=
  rfl

include G M in
/-- **The merge into the first pair** is the left multiplication of the first pair, the other pairs unchanged. -/
theorem pairMerge_zero (n : ℕ) (f' f : Fin (n + 1) → F.X false × F.X true) (p : F.X false × F.X true) :
    pairMerge F (n + 1) 0 f' (p, f) =
      pairLeftMul F p (f' 0) (f 0) * (if Fin.tail f' = Fin.tail f then 1 else 0) := by
  obtain ⟨a, b⟩ := p
  have hq : 2 * ((0 : Fin (n + 1)) : ℕ) + 1 < (oldWord τ (pairSlotSorts (n + 1))).length := by
    rw [sortWord_length, Fin.val_zero]
    omega
  obtain ⟨hc, hd⟩ := pairSlot_get (τ := τ) (n + 1) ((0 : Fin (n + 1)) : ℕ) hq
  rw [← pairMerge_eq_mat F G M (n + 1) 0 hq hc hd f' f a b]
  have hu : 0 + 1 < (oldWord τ ![false, true]).length := by
    rw [sortWord_length]
    omega
  have hu' : 0 + 1 < (oldWord τ ![false, true] ++ oldWord τ (pairSlotSorts n)).length := by
    rw [List.length_append, sortWord_length]
    omega
  have e := (F.toFrob.sum G M).leftAt2_append_left (oldWord τ ![false, true]) (oldWord τ (pairSlotSorts n)) 0 hu hu'
    (Sum.inl false) (Sum.inl true) rfl rfl rfl rfl
  have e' : mat ((F.toFrob.sum G M).leftAt2 (oldWord τ (pairSlotSorts (n + 1))) (2 * ((0 : Fin (n + 1)) : ℕ)) hq
      (Sum.inl false) (Sum.inl true) hc hd) =
      mat ((F.toFrob.sum G M).idRight ((F.toFrob.sum G M).leftAt2 (oldWord τ ![false, true]) 0 hu (Sum.inl false)
        (Sum.inl true) rfl rfl) (oldWord τ (pairSlotSorts n))) := congrArg mat e
  rw [e', pairs_front_succ_symm, tupWord_pairs_succ_symm, (F.toFrob.sum G M).mat_idRight_cons2_apply,
    pairLeftMul_eq_mat F G M hu rfl rfl (f' 0) (f 0) a b, wordProj_oldWord F G M, Matrix.one_apply]
  simp only [Equiv.apply_eq_iff_eq]

include G M in
/-- **The merge into a later pair**: the pair passes the first pair, then merges into the later pairs. -/
theorem pairMerge_succ (n : ℕ) (j : Fin n) (f' f : Fin (n + 1) → F.X false × F.X true)
    (p : F.X false × F.X true) :
    pairMerge F (n + 1) j.succ f' (p, f) =
      ∑ p₁, (pairPassPair F)ᴴ (f' 0, p₁) (p, f 0) * pairMerge F n j (Fin.tail f') (p₁, Fin.tail f) := by
  obtain ⟨a, b⟩ := p
  have hq1 : 2 * (j.succ : ℕ) + 1 < (oldWord τ (pairSlotSorts (n + 1))).length := by
    rw [sortWord_length, Fin.val_succ]
    omega
  obtain ⟨hc1, hd1⟩ := pairSlot_get (τ := τ) (n + 1) (j.succ : ℕ) hq1
  have hq0 : 2 * (j : ℕ) + 1 < (oldWord τ (pairSlotSorts n)).length := by
    rw [sortWord_length]
    omega
  obtain ⟨hc0, hd0⟩ := pairSlot_get (τ := τ) n (j : ℕ) hq0
  rw [← pairMerge_eq_mat F G M (n + 1) j.succ hq1 hc1 hd1 f' f a b]
  have hq' : 2 * (j : ℕ) + (oldWord τ ![false, true]).length + 1 <
      (oldWord τ ![false, true] ++ oldWord τ (pairSlotSorts n)).length := by
    rw [List.length_append, sortWord_length, sortWord_length]
    omega
  have e := (F.toFrob.sum G M).leftAt2_append_right (oldWord τ ![false, true]) (oldWord τ (pairSlotSorts n)) (2 * j)
    hq0 hq' (Sum.inl false) (Sum.inl true) hc0 hd0 hc1 hd1
  have e' : mat ((F.toFrob.sum G M).leftAt2 (oldWord τ (pairSlotSorts (n + 1))) (2 * (j.succ : ℕ)) hq1
      (Sum.inl false) (Sum.inl true) hc1 hd1) =
      mat ((F.toFrob.sum G M).idLeft (oldWord τ ![false, true]) ((F.toFrob.sum G M).leftAt2
        (oldWord τ (pairSlotSorts n)) (2 * j) hq0 (Sum.inl false) (Sum.inl true) hc0 hd0)) *
      mat ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) (oldWord τ ![false, true])
        (oldWord τ (pairSlotSorts n))) := congrArg mat e
  rw [e', pairs_front_succ_symm, tupWord_pairs_succ_symm, Matrix.mul_apply]
  rw [← (wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ ![false, true])
    (Sum.inl false :: Sum.inl true :: oldWord τ (pairSlotSorts n))).symm.sum_comp, Fintype.sum_prod_type]
  simp only [FrobCodeFamily.mat_idLeft_apply, wordProj_oldWord F G M, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [sum_wordOf_cons (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl false)
    (Sum.inl true :: oldWord τ (pairSlotSorts n)), ← (oldPoint F G M false).sum_comp]
  refine (Finset.sum_congr rfl fun a' _ => ?_).trans (Fintype.sum_prod_type _).symm
  rw [sum_wordOf_cons (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl true) (oldWord τ (pairSlotSorts n)),
    ← (oldPoint F G M true).sum_comp]
  refine Finset.sum_congr rfl fun b' _ => ?_
  simp only [mat_crossFwd2_old F G M, wordProj_oldWord F G M, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [pairMerge_eq_mat F G M n j hq0 hc0 hd0, pairPass_pair, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ring

end MergeRec

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
