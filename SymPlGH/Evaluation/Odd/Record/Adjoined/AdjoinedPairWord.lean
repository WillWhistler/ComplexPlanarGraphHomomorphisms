module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairRelations
public import SymPlGH.Evaluation.Odd.Codes.FrobCrossFwd

/-!
# The pairs of the adjoined frame as places of its word (Lemma 15.17 and Section 13)

Lemma 15.17 and Section 13.

In the coordinates of the old word of the opening followed by the old word of the pairs:

* `FrameChain.pairSlot_get`: the slots of a pair are of sort `false`, then `true`;
* `FrameChain.mat_insertAt2_pairs`, `FrameChain.mat_insertAt2_append`: the slot embedding of the two codes of a pair is
  the indicator of the tuples with that point at the pair, the units elsewhere;
* `FrameChain.leftMulM_adjoined_pair`: the left multiplication of the frame with pairs adjoined by a function of the
  points of one pair (constant in the other slots) is the left multiplication of the word by the function at the two
  places of the pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

/-- The letter of an appended word at a place of its second part. -/
theorem get_append_add {α : Type} : ∀ (u r : List α) (j : ℕ) (h : j + u.length < (u ++ r).length)
    (h' : j < r.length), (u ++ r).get ⟨j + u.length, h⟩ = r.get ⟨j, h'⟩
  | [], _, _, _, _ => rfl
  | _ :: u, r, j, h, h' =>
    get_append_add u r j (by simp only [List.length_append, List.length_cons] at h ⊢; omega) h'

namespace FrameChain

section Pairs

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G)

/-- **A function of the points of a pair, on the points of the codes of the pair** in the family of both. -/
def pairVec (ζ : F.X false × F.X true → ℂ) :
    ((F.toFrob.sum G M).code (Sum.inl false)).H × ((F.toFrob.sum G M).code (Sum.inl true)).H → ℂ :=
  fun p => ζ ((oldPoint F G M false).symm p.1, (oldPoint F G M true).symm p.2)

/-- The slots of a pair are of sort `false`, then `true`. -/
theorem pairSlot_get : ∀ (n j : ℕ) (hj : 2 * j + 1 < (oldWord τ (pairSlotSorts n)).length),
    (oldWord τ (pairSlotSorts n)).get ⟨2 * j, Nat.lt_of_succ_lt hj⟩ = Sum.inl false ∧
      (oldWord τ (pairSlotSorts n)).get ⟨2 * j + 1, hj⟩ = Sum.inl true
  | 0, _, hj => absurd hj (by rw [sortWord_length]; omega)
  | _ + 1, 0, _ => ⟨rfl, rfl⟩
  | n + 1, j + 1, hj => pairSlot_get n j (by
      have h2 : 2 * (j + 1) + 1 < (oldWord τ (pairSlotSorts n)).length + 2 := hj
      omega)

/-- **The slot embedding of the two codes of a pair** is the indicator of the tuples of the pairs with that point at
the pair. -/
theorem mat_insertAt2_pairs : ∀ (n : ℕ) (j : Fin n) (hq : 2 * (j : ℕ) + 1 < (oldWord τ (pairSlotSorts n)).length)
    (hc : (oldWord τ (pairSlotSorts n)).get ⟨2 * j, Nat.lt_of_succ_lt hq⟩ = Sum.inl false)
    (hd : (oldWord τ (pairSlotSorts n)).get ⟨2 * j + 1, hq⟩ = Sum.inl true) (f : Fin n → F.X false × F.X true)
    (a : F.X false) (b : F.X true),
    mat ((F.toFrob.sum G M).insertAt2 (2 * j) (oldWord τ (pairSlotSorts n)) hq (Sum.inl false) (Sum.inl true) hc hd)
        ((tupWord F G M (pairSlotSorts n)).symm ((pairSlotTupEquiv F n).symm f))
        ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl false) [Sum.inl true]).symm
          (oldPoint F G M false a, (wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl true) []).symm
            (oldPoint F G M true b, ()))) = if f j = (a, b) then 1 else 0
  | 0, j, _, _, _, _, _, _ => j.elim0
  | n + 1, ⟨0, h0⟩, _, _, _, f, a, b => by
    show (if (f 0).1 = a then (1 : ℂ) else 0) * ((if (f 0).2 = b then (1 : ℂ) else 0) * 1) *
      mat ((F.toFrob.sum G M).wordUnit (oldWord τ (pairSlotSorts n)))
        ((tupWord F G M (pairSlotSorts n)).symm ((pairSlotTupEquiv F n).symm fun j => f j.succ)) (ept F G M) = _
    rw [mat_wordUnit, mul_one, mul_one]
    have e0 : (⟨0, h0⟩ : Fin (n + 1)) = 0 := rfl
    rw [e0]
    by_cases h1 : (f 0).1 = a <;> by_cases h2 : (f 0).2 = b <;> simp [h1, h2, Prod.ext_iff]
  | n + 1, ⟨j + 1, hj⟩, hq, hc, hd, f, a, b => by
    show mat ((F.toFrob.sum G M).unitFront (Sum.inl false) ((F.toFrob.sum G M).unitFront (Sum.inl true)
        ((F.toFrob.sum G M).insertAt2 (2 * j) (oldWord τ (pairSlotSorts n)) (by
          have h2 : 2 * (j + 1) + 1 < (oldWord τ (pairSlotSorts n)).length + 2 := hq
          omega) (Sum.inl false) (Sum.inl true) hc hd)))
      (cpt F G M false _ (f 0).1 (cpt F G M true _ (f 0).2
        ((tupWord F G M (pairSlotSorts n)).symm ((pairSlotTupEquiv F n).symm fun j => f j.succ))))
      ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl false) [Sum.inl true]).symm
          (oldPoint F G M false a, (wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl true) []).symm
            (oldPoint F G M true b, ()))) = _
    rw [mat_unitFront, mat_unitFront]
    exact mat_insertAt2_pairs n ⟨j, by omega⟩ _ hc hd (fun j => f j.succ) a b

/-- **The slot embedding of two codes at places of the second part of a word whose first part is old** does not
see the first part. -/
theorem mat_insertAt2_append : ∀ {N : ℕ} (s : Fin N → Bool) (r : List (Bool ⊕ τ)) (q : ℕ) (hq : q + 1 < r.length)
    (hq' : q + (oldWord τ s).length + 1 < (oldWord τ s ++ r).length) (c d : Bool ⊕ τ)
    (hc : r.get ⟨q, Nat.lt_of_succ_lt hq⟩ = c) (hd : r.get ⟨q + 1, hq⟩ = d)
    (hc' : (oldWord τ s ++ r).get ⟨q + (oldWord τ s).length, Nat.lt_of_succ_lt hq'⟩ = c)
    (hd' : (oldWord τ s ++ r).get ⟨q + (oldWord τ s).length + 1, hq'⟩ = d)
    (x : (F.toFrob.sum G M).word (oldWord τ s)) (y : (F.toFrob.sum G M).word r)
    (yy : (F.toFrob.sum G M).word [c, d]),
    mat ((F.toFrob.sum G M).insertAt2 (q + (oldWord τ s).length) (oldWord τ s ++ r) hq' c d hc' hd')
        ((wordAppend _ (oldWord τ s) r).symm (x, y)) yy =
      mat ((F.toFrob.sum G M).insertAt2 q r hq c d hc hd) y yy
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | N + 1, s, r, q, hq, hq', c, d, hc, hd, hc', hd', x, y, yy => by
    show mat ((F.toFrob.sum G M).unitFront (Sum.inl (s 0)) ((F.toFrob.sum G M).insertAt2
        (q + (oldWord τ fun i => s i.succ).length) ((oldWord τ fun i => s i.succ) ++ r) (by
          simp only [List.length_append, List.length_cons] at hq' ⊢; omega) c d hc' hd'))
      (cpt F G M (s 0) _ x.1 ((wordAppend _ (oldWord τ fun i => s i.succ) r).symm (x.2, y))) yy = _
    exact (mat_unitFront F G M (s 0) _ x.1 _ yy).trans
      (mat_insertAt2_append (fun i => s i.succ) r q hq _ c d hc hd hc' hd' x.2 y yy)

variable (O : OuterOpening F)

/-- **The left multiplication of the frame with pairs adjoined by a function of the points of a pair** is the left
multiplication of the word of the opening and the pairs by the function at the two places of the pair. -/
theorem leftMulM_adjoined_pair (n : ℕ) (j : Fin n)
    (hq : 2 * (j : ℕ) + (oldWord τ O.sort).length + 1 < (oldWord τ O.sort ++ oldWord τ (pairSlotSorts n)).length)
    (hc : (oldWord τ O.sort ++ oldWord τ (pairSlotSorts n)).get
      ⟨2 * j + (oldWord τ O.sort).length, Nat.lt_of_succ_lt hq⟩ = Sum.inl false)
    (hd : (oldWord τ O.sort ++ oldWord τ (pairSlotSorts n)).get ⟨2 * j + (oldWord τ O.sort).length + 1, hq⟩ =
      Sum.inl true) (ζ : F.X false × F.X true → ℂ) :
    leftMulM (F.frameMul (adjoinedSort F O n)) (fun z => ζ ((adjoinedTupEquiv F O n z).2 j)) =
      ((F.toFrob.sum G M).placeMul2 (oldWord τ O.sort ++ oldWord τ (pairSlotSorts n))
        (2 * j + (oldWord τ O.sort).length) hq (Sum.inl false) (Sum.inl true) hc hd (pairVec F G M ζ)).submatrix
        (adjoinedWordEquiv F G M O n) (adjoinedWordEquiv F G M O n) := by
  have hq0 : 2 * (j : ℕ) + 1 < (oldWord τ (pairSlotSorts n)).length := by
    rw [sortWord_length]
    omega
  obtain ⟨hc0, hd0⟩ := pairSlot_get n j hq0
  ext z w
  rw [submatrix_apply, placeMul2_eq_leftMulM, wordProj_oldWord_append, Matrix.mul_one]
  simp only [leftMulM, of_apply, wordPairMul, submatrix_apply, id]
  rw [← (adjoinedWordEquiv F G M O n).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [frameMul_adjoined_eq F G M O n z x w]
  refine congrArg₂ (· * ·) rfl ?_
  rw [adjoinedWordEquiv_eq F G M O n x]
  simp only [mat_insertAt2_append F G M O.sort (oldWord τ (pairSlotSorts n)) (2 * j) hq0 hq _ _ hc0 hd0 hc hd]
  rw [← (oldPoint F G M false).sum_comp]
  simp only [← (oldPoint F G M true).sum_comp]
  simp only [mat_insertAt2_pairs F G M n j hq0 hc0 hd0, pairVec, Equiv.symm_apply_apply, Prod.ext_iff, ite_and,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Prod.mk.eta]

end Pairs

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
