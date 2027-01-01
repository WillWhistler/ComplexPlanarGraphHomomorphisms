module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairNew

/-!
# The pairs of the adjoined frame are carried by the presentation; the lift commutes with the frame (Section 15)

Lemma 15.17 (`A` is presented by all the old slots, one old pair for every factor that is a bundle,
with `K'` the product of the old slots; with independent slots, `A` is the underlying algebra of the
relative product over `K'` of the lifts of the extra code factors, with the old regular units in the other places, `K'`
embedded by their old units), Lemma 13.19 and Section 15.

For maps `rel t` from the points of a pair to the new codes satisfying `RelLeft`, `RelMix` and `RelCross`:

* `FrameChain.leftMulM_adjoined_pairElem`: the left multiplication of the adjoined frame by a function of the pair at
  `j`, on the old tuples and the pairs: the pair passes the old tuple, then merges into the pairs;
* `FrameChain.placeMul_old_append_inr`: at a new letter after an old word, the left multiplication by the image of a
  function of a pair is the pair passing the old tuple, then the left multiplication at the place of the new letter by
  its image;
* `FrameChain.presMid_carried`: with `FrameChain.pair_new`, the presentation before the permutation of the places
  carries the functions of a pair to these left multiplications;
* `FrameChain.presentPre_pairElem`, `FrameChain.adjoinedPresentProd_pairElem`, `FrameChain.presentCarried_pairElem`:
  the functions of a pair of the adjoined frame are carried by the presentation, by the left multiplications of the
  frame word at the place of the new point of the pair by the image of the function;
* `FrameChain.slotPoint_pair`: the point at a slot of a pair is a function of the pair;
* `FrameChain.adjoinedLift_comm_leftMulM`: the lift `(i ⊗ 1) G (i ⊗ 1)ᴴ` of a full-power representative commutes with
  the left multiplications of the adjoined frame beside the cell word and `Y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_mul mul_ofEquiv)
open scoped Matrix Kronecker

/-- The entries of the Kronecker product of two maps of words at appended points. -/
theorem wordKron_wordAppend_apply {σ : Type} {X : σ → Type} {u u' v v' : List σ}
    (A : Matrix (wordOf X u) (wordOf X u') ℂ) (B : Matrix (wordOf X v) (wordOf X v') ℂ)
    (a : wordOf X u) (b : wordOf X v) (c : wordOf X u') (d : wordOf X v') :
    wordKron A B ((wordAppend X u v).symm (a, b)) ((wordAppend X u' v').symm (c, d)) = A a c * B b d := by
  rw [wordKron, submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, kroneckerMap_apply]

namespace FrameChain

section Assembly

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G)

/-- **The two codes of a pair at the places of a pair of the second part of an old word followed by the pairs**: the
pair passes the old tuple, then merges into the pairs. -/
theorem mat_leftAt2_old_append {N : ℕ} (s : Fin N → Bool) (n : ℕ) (jj : Fin n)
    (hq0 : 2 * (jj : ℕ) + 1 < (oldWord τ (pairSlotSorts n)).length)
    (hc0 : (oldWord τ (pairSlotSorts n)).get ⟨2 * jj, Nat.lt_of_succ_lt hq0⟩ = Sum.inl false)
    (hd0 : (oldWord τ (pairSlotSorts n)).get ⟨2 * jj + 1, hq0⟩ = Sum.inl true)
    (hq : 2 * (jj : ℕ) + (oldWord τ s).length + 1 < (oldWord τ s ++ oldWord τ (pairSlotSorts n)).length)
    (hc : (oldWord τ s ++ oldWord τ (pairSlotSorts n)).get ⟨2 * jj + (oldWord τ s).length, Nat.lt_of_succ_lt hq⟩ =
      Sum.inl false)
    (hd : (oldWord τ s ++ oldWord τ (pairSlotSorts n)).get ⟨2 * jj + (oldWord τ s).length + 1, hq⟩ = Sum.inl true)
    (x' x : F.Tup s) (f' f : Fin n → F.X false × F.X true) (a : F.X false) (b : F.X true) :
    mat ((F.toFrob.sum G M).leftAt2 (oldWord τ s ++ oldWord τ (pairSlotSorts n)) (2 * jj + (oldWord τ s).length) hq
        (Sum.inl false) (Sum.inl true) hc hd)
        ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ s) (oldWord τ (pairSlotSorts n))).symm
          ((tupWord F G M s).symm x', (tupWord F G M (pairSlotSorts n)).symm ((pairSlotTupEquiv F n).symm f')))
        ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl false)
          (Sum.inl true :: (oldWord τ s ++ oldWord τ (pairSlotSorts n)))).symm (oldPoint F G M false a,
          (wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl true)
            (oldWord τ s ++ oldWord τ (pairSlotSorts n))).symm (oldPoint F G M true b,
            (wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ s) (oldWord τ (pairSlotSorts n))).symm
              ((tupWord F G M s).symm x, (tupWord F G M (pairSlotSorts n)).symm ((pairSlotTupEquiv F n).symm f))))) =
      ∑ p₁, pairPass F s (x', p₁) ((a, b), x) * pairMerge F n jj f' (p₁, f) := by
  rw [(F.toFrob.sum G M).leftAt2_append_right (oldWord τ s) (oldWord τ (pairSlotSorts n)) (2 * jj) hq0 hq _ _ hc0
    hd0 hc hd, mat_comp, Matrix.mul_apply]
  rw [← (wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ s)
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
  rw [pairMerge_eq_mat F G M n jj hq0 hc0 hd0]
  ring

variable (O : OuterOpening F)

include G M in
/-- **The left multiplication of the frame with pairs adjoined by a function of the points of a pair**, on the old
tuples and the pairs: the pair passes the old tuple, then merges into the pairs. -/
theorem leftMulM_adjoined_pairElem (n : ℕ) (jj : Fin n) (ζ : F.X false × F.X true → ℂ) (o o' : F.Tup O.sort)
    (f f' : Fin n → F.X false × F.X true) :
    leftMulM (F.frameMul (adjoinedSort F O n)) (fun z => ζ ((adjoinedTupEquiv F O n z).2 jj))
        ((adjoinedTupEquiv F O n).symm (o, f)) ((adjoinedTupEquiv F O n).symm (o', f')) =
      ∑ q, ζ q * ∑ p₁, pairPass F O.sort (o, p₁) (q, o') * pairMerge F n jj f (p₁, f') := by
  have hq0 : 2 * (jj : ℕ) + 1 < (oldWord τ (pairSlotSorts n)).length := by
    rw [sortWord_length]
    omega
  obtain ⟨hc0, hd0⟩ := pairSlot_get (τ := τ) n (jj : ℕ) hq0
  have hq : 2 * (jj : ℕ) + (oldWord τ O.sort).length + 1 <
      (oldWord τ O.sort ++ oldWord τ (pairSlotSorts n)).length := by
    rw [List.length_append, sortWord_length, sortWord_length]
    omega
  have hc : (oldWord τ O.sort ++ oldWord τ (pairSlotSorts n)).get
      ⟨2 * jj + (oldWord τ O.sort).length, Nat.lt_of_succ_lt hq⟩ = Sum.inl false :=
    (get_append_add _ _ _ _ (Nat.lt_of_succ_lt hq0)).trans hc0
  have hd : (oldWord τ O.sort ++ oldWord τ (pairSlotSorts n)).get
      ⟨2 * jj + (oldWord τ O.sort).length + 1, hq⟩ = Sum.inl true := by
    have e := get_append_add (oldWord τ O.sort) (oldWord τ (pairSlotSorts n)) (2 * jj + 1) (by omega) hq0
    rw [← hd0, ← e]
    exact congrArg _ (Fin.ext (by simp only; omega))
  rw [leftMulM_adjoined_pair F G M O n jj hq hc hd ζ, submatrix_apply, adjoinedWordEquiv_eq, adjoinedWordEquiv_eq]
  simp only [Equiv.apply_symm_apply]
  rw [FrobCodeFamily.placeMul2_apply, ← (oldPoint F G M false).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (oldPoint F G M true).sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mat_leftAt2_old_append F G M O.sort n jj hq0 hc0 hd0 hq hc hd, pairVec]
  simp only [Equiv.symm_apply_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  ring

variable (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)

/-- **The image of a function of a pair in front of a word, as the pair in front**: after a code diagram, the vector
of a new code in front is the image of the pair in front. -/
theorem crossFwd_frontCol (t : τ) (u r : List (Bool ⊕ τ)) (ζ : F.X false × F.X true → ℂ) :
    mat ((F.toFrob.sum G M).crossFwd (Sum.inr t) u r) *
        (F.toFrob.sum G M).frontCol (Sum.inr t) (u ++ r) (fun a => (rel t *ᵥ ζ) ((newCodePt F G M t).symm a)) =
      mat ((F.toFrob.sum G M).crossFwd (Sum.inr t) u r) * (relFront F G M rel t (u ++ r) *
        (F.toFrob.sum G M).frontCol2 (Sum.inl false) (Sum.inl true) (u ++ r) (pairVec F G M ζ)) := by
  have hR : ∀ (h₁ : ((F.toFrob.sum G M).code (Sum.inr t)).H) (z v : (F.toFrob.sum G M).word (u ++ r)),
      (relFront F G M rel t (u ++ r) *
        (F.toFrob.sum G M).frontCol2 (Sum.inl false) (Sum.inl true) (u ++ r) (pairVec F G M ζ))
        ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t) (u ++ r)).symm (h₁, z)) v =
      (rel t *ᵥ ζ) ((newCodePt F G M t).symm h₁) * (F.toFrob.sum G M).wordProj (u ++ r) z v := by
    intro h₁ z v
    rw [Matrix.mul_apply, sum_wordOf_cons, ← (oldPoint F G M false).sum_comp]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_wordOf_cons, ← (oldPoint F G M true).sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [relFront, Matrix.of_apply, FrobCodeFamily.frontCol2_apply, pairVec, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  ext m v
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_wordOf_cons, sum_wordOf_cons]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  simp only [FrobCodeFamily.frontCol_apply, hR, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [← (F.toFrob.sum G M).mat_wordProj_rest ((F.toFrob.sum G M).crossFwd (Sum.inr t) u r) m h₁ v, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- The left multiplication of the second part of a word after the image of the pair in front, on the points. -/
theorem idLeft_midRel_apply (t : τ) (u r : List (Bool ⊕ τ)) (q : Fin r.length) (h' : r.get q = Sum.inr t)
    (x' : (F.toFrob.sum G M).word u) (y' : (F.toFrob.sum G M).word r) (x₂ : (F.toFrob.sum G M).word u)
    (a : F.X false) (b : F.X true) (y₂ : (F.toFrob.sum G M).word r) :
    (mat ((F.toFrob.sum G M).idLeft u ((F.toFrob.sum G M).leftAt r q (Sum.inr t) h')) * midRel F G M rel t u r)
        ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H) u r).symm (x', y'))
        ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H) u (Sum.inl false :: Sum.inl true :: r)).symm
          (x₂, (wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl false) (Sum.inl true :: r)).symm
            (oldPoint F G M false a, (wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl true) r).symm
              (oldPoint F G M true b, y₂)))) =
      (F.toFrob.sum G M).wordProj u x' x₂ * ∑ h₁, mat ((F.toFrob.sum G M).leftAt r q (Sum.inr t) h') y'
        ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t) r).symm (newCodePt F G M t h₁, y₂)) *
        rel t h₁ (a, b) := by
  rw [Matrix.mul_apply, ← (wordAppend (fun y => ((F.toFrob.sum G M).code y).H) u (Sum.inr t :: r)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [FrobCodeFamily.mat_idLeft_apply, midRel, wordKron_wordAppend_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [sum_wordOf_cons, ← (newCodePt F G M t).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  simp only [relFront, Matrix.of_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rw [← (F.toFrob.sum G M).mat_wordProj_rest ((F.toFrob.sum G M).leftAt r q (Sum.inr t) h') y'
    (newCodePt F G M t h₁) y₂, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- The two old letters of a pair crossing an old word, with a function of the pair in front, on the points. -/
theorem crossFwd2_frontCol2_apply {N : ℕ} (s : Fin N → Bool) (r : List (Bool ⊕ τ)) (ζ : F.X false × F.X true → ℂ)
    (x'' x : F.Tup s) (a : F.X false) (b : F.X true) (y'' y : (F.toFrob.sum G M).word r) :
    (mat ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) (oldWord τ s) r) *
        (F.toFrob.sum G M).frontCol2 (Sum.inl false) (Sum.inl true) (oldWord τ s ++ r) (pairVec F G M ζ))
        ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ s) (Sum.inl false :: Sum.inl true :: r)).symm
          ((tupWord F G M s).symm x'',
            (wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl false) (Sum.inl true :: r)).symm
              (oldPoint F G M false a, (wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl true) r).symm
                (oldPoint F G M true b, y''))))
        ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ s) r).symm ((tupWord F G M s).symm x, y)) =
      ∑ q, ζ q * (pairPass F s (x'', (a, b)) (q, x) * (F.toFrob.sum G M).wordProj r y'' y) := by
  rw [Matrix.mul_apply, sum_wordOf_cons, ← (oldPoint F G M false).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₄ _ => ?_
  rw [sum_wordOf_cons, ← (oldPoint F G M true).sum_comp]
  refine Finset.sum_congr rfl fun b₄ _ => ?_
  simp only [FrobCodeFamily.frontCol2_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    mat_crossFwd2_old F G M, pairVec, Equiv.symm_apply_apply]
  ring

/-- Nested sums of a product of a matrix entry, a relation, and a passage. -/
theorem sum_shape5 {A B Yt Hh Qq : Type} [Fintype A] [Fintype B] [Fintype Yt] [Fintype Hh] [Fintype Qq]
    (L : Hh → Yt → ℂ) (R : Hh → A → B → ℂ) (Z : Qq → ℂ) (S : A → B → Qq → ℂ) (W : Yt → ℂ) :
    ∑ a, ∑ b, ∑ y, (∑ h, L h y * R h a b) * ∑ q, Z q * (S a b q * W y) =
      ∑ q, Z q * ∑ a, ∑ b, S a b q * ∑ h, (∑ y, L h y * W y) * R h a b :=
  calc ∑ a, ∑ b, ∑ y, (∑ h, L h y * R h a b) * ∑ q, Z q * (S a b q * W y)
      = ∑ a, ∑ b, ∑ y, ∑ q, ∑ h, L h y * R h a b * (Z q * (S a b q * W y)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ a, ∑ b, ∑ q, ∑ h, ∑ y, L h y * R h a b * (Z q * (S a b q * W y)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ => Finset.sum_comm)
    _ = ∑ q, ∑ a, ∑ b, ∑ h, ∑ y, L h y * R h a b * (Z q * (S a b q * W y)) :=
        (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ q, Z q * ∑ a, ∑ b, S a b q * ∑ h, (∑ y, L h y * W y) * R h a b := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun y _ => ?_
        ring

/-- **The left multiplication at a place of the second part of an old word followed by a word of new letters, by the
image of a function of a pair**, on the points: the pair passes the old tuple, then its image multiplies at the place
of the second part. -/
theorem placeMul_old_append_inr (hP : ∀ t, (G.code t).P * rel t = rel t) (hRM : RelMix F G M rel) {N : ℕ}
    (s : Fin N → Bool) (r : List (Bool ⊕ τ)) (jj : ℕ) (hq' : jj < r.length)
    (hq : jj + (oldWord τ s).length < (oldWord τ s ++ r).length) (t : τ) (h' : r.get ⟨jj, hq'⟩ = Sum.inr t)
    (h : (oldWord τ s ++ r).get ⟨jj + (oldWord τ s).length, hq⟩ = Sum.inr t) (ζ : F.X false × F.X true → ℂ)
    (x' x : F.Tup s) (y' y : (F.toFrob.sum G M).word r) :
    (F.toFrob.sum G M).placeMul ((oldWord τ s) ++ r) ⟨jj + (oldWord τ s).length, hq⟩ (Sum.inr t) h (fun a =>
        (rel t *ᵥ ζ) ((newCodePt F G M t).symm a)) ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H)
        (oldWord τ s) r).symm ((tupWord F G M s).symm x', y')) ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H)
        (oldWord τ s) r).symm ((tupWord F G M s).symm x, y)) =
      ∑ q, ζ q * ∑ p', pairPass F s (x', p') (q, x) * (F.toFrob.sum G M).placeMul r ⟨jj, hq'⟩ (Sum.inr t) h'
        (fun a => rel t ((newCodePt F G M t).symm a) p') y' y := by
  have hmat : (F.toFrob.sum G M).placeMul ((oldWord τ s) ++ r) ⟨jj + (oldWord τ s).length, hq⟩ (Sum.inr t) h (fun a =>
      (rel t *ᵥ ζ) ((newCodePt F G M t).symm a)) = (mat ((F.toFrob.sum G M).idLeft (oldWord τ s)
      ((F.toFrob.sum G M).leftAt r ⟨jj, hq'⟩ (Sum.inr t) h')) * midRel F G M rel t (oldWord τ s) r) * (mat
      ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) (oldWord τ s) r) * (F.toFrob.sum G M).frontCol2
      (Sum.inl false) (Sum.inl true) ((oldWord τ s) ++ r) (pairVec F G M ζ)) := by
    rw [FrobCodeFamily.placeMul, (F.toFrob.sum G M).leftAt_append_right (oldWord τ s) r jj hq' hq (Sum.inr t) h' h,
      mat_comp, Matrix.mul_assoc, crossFwd_frontCol F G M rel t,
      ← Matrix.mul_assoc (mat ((F.toFrob.sum G M).crossFwd (Sum.inr t) (oldWord τ s) r)),
      crossFwd_relFront F G M rel hP hRM t s r]
    simp only [Matrix.mul_assoc]
  calc (F.toFrob.sum G M).placeMul ((oldWord τ s) ++ r) ⟨jj + (oldWord τ s).length, hq⟩ (Sum.inr t) h (fun a =>
      (rel t *ᵥ ζ) ((newCodePt F G M t).symm a)) ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H)
      (oldWord τ s) r).symm ((tupWord F G M s).symm x', y')) ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H)
      (oldWord τ s) r).symm ((tupWord F G M s).symm x, y)) = ∑ x₂, ∑ a, ∑ b, ∑ y₂, (mat
      ((F.toFrob.sum G M).idLeft (oldWord τ s) ((F.toFrob.sum G M).leftAt r ⟨jj, hq'⟩ (Sum.inr t) h')) * midRel F G M
      rel t (oldWord τ s) r) ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ s) r).symm
      ((tupWord F G M s).symm x', y')) ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ s)
      (Sum.inl false :: Sum.inl true :: r)).symm ((tupWord F G M s).symm x₂,
      (wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl false) (Sum.inl true :: r)).symm
      (oldPoint F G M false a, (wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl true) r).symm
      (oldPoint F G M true b, y₂)))) * (mat ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true)
      (oldWord τ s) r) * (F.toFrob.sum G M).frontCol2 (Sum.inl false) (Sum.inl true) ((oldWord τ s) ++ r)
      (pairVec F G M ζ)) ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ s)
      (Sum.inl false :: Sum.inl true :: r)).symm ((tupWord F G M s).symm x₂,
      (wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl false) (Sum.inl true :: r)).symm
      (oldPoint F G M false a, (wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl true) r).symm
      (oldPoint F G M true b, y₂)))) ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ s) r).symm
      ((tupWord F G M s).symm x, y)) := by
        rw [hmat, Matrix.mul_apply, ← (wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ s)
            (Sum.inl false :: Sum.inl true :: r)).symm.sum_comp, Fintype.sum_prod_type, sum_tup F G M s]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [sum_wordOf_cons, ← (oldPoint F G M false).sum_comp]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sum_wordOf_cons, ← (oldPoint F G M true).sum_comp]
    _ = ∑ x₂, ∑ a, ∑ b, ∑ y₂, ((F.toFrob.sum G M).wordProj (oldWord τ s) ((tupWord F G M s).symm x')
        ((tupWord F G M s).symm x₂) * ∑ h₁, mat ((F.toFrob.sum G M).leftAt r ⟨jj, hq'⟩ (Sum.inr t) h') y'
        ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t) r).symm (newCodePt F G M t h₁, y₂)) * rel t
        h₁ (a, b)) * ∑ q, ζ q * (pairPass F s (x₂, (a, b)) (q, x) * (F.toFrob.sum G M).wordProj r y₂ y) := by
        simp only [idLeft_midRel_apply F G M rel, crossFwd2_frontCol2_apply F G M]
    _ = ∑ a, ∑ b, ∑ y₂, (∑ h₁, mat ((F.toFrob.sum G M).leftAt r ⟨jj, hq'⟩ (Sum.inr t) h') y'
        ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t) r).symm (newCodePt F G M t h₁, y₂)) * rel t
        h₁ (a, b)) * ∑ q, ζ q * (pairPass F s (x', (a, b)) (q, x) * (F.toFrob.sum G M).wordProj r y₂ y) := by
        simp only [wordProj_oldWord F G M, Matrix.one_apply, Equiv.apply_eq_iff_eq, one_mul, zero_mul, ite_mul,
          Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = ∑ q, ζ q * ∑ a, ∑ b, pairPass F s (x', (a, b)) (q, x) * ∑ h₁, (∑ y₂, mat
        ((F.toFrob.sum G M).leftAt r ⟨jj, hq'⟩ (Sum.inr t) h') y' ((wordHeadEquiv
        (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t) r).symm (newCodePt F G M t h₁, y₂)) *
        (F.toFrob.sum G M).wordProj r y₂ y) * rel t h₁ (a, b) :=
        sum_shape5 (fun h₁ y₂ => mat ((F.toFrob.sum G M).leftAt r ⟨jj, hq'⟩ (Sum.inr t) h') y'
            ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t) r).symm
            (newCodePt F G M t h₁, y₂))) (fun h₁ a b => rel t h₁ (a, b)) (fun q => ζ q)
          (fun a b q => pairPass F s (x', (a, b)) (q, x)) (fun y₂ => (F.toFrob.sum G M).wordProj r y₂ y)
    _ = _ := by
        simp only [(F.toFrob.sum G M).mat_wordProj_rest, placeMul_inr_apply, Fintype.sum_prod_type]

/-- Nested sums of a function of the points of a word against a combination. -/
theorem sum_shape6 {Vv Qq Pp : Type} [Fintype Vv] [Fintype Qq] [Fintype Pp] (R : Vv → ℂ) (Z : Qq → ℂ)
    (S : Qq → Pp → ℂ) (A : Pp → Vv → ℂ) :
    ∑ y, R y * ∑ q, Z q * ∑ p, S q p * A p y = ∑ q, Z q * ∑ p, S q p * ∑ y, R y * A p y := by
  simp only [Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y _ => ?_))
  ring

/-- Nested sums of a combination against a function of the pairs. -/
theorem sum_shape7 {Ff Qq Pp : Type} [Fintype Ff] [Fintype Qq] [Fintype Pp] (Z : Qq → ℂ) (S : Qq → Pp → ℂ)
    (B : Pp → Ff → ℂ) (R : Ff → ℂ) :
    ∑ f, (∑ q, Z q * ∑ p, S q p * B p f) * R f = ∑ q, Z q * ∑ p, S q p * ∑ f, B p f * R f := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun f _ => ?_))
  ring

end Assembly

section PresMid

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)

/-- **The presentation before the permutation of the places, on the pairs of a list of new letters**: the tuples of
the opening beside the regrouping of the opened codes, read on a word equal to the word of the list. -/
def presMid (ts : List τ) (nw : List (Bool ⊕ τ)) (hnw : nw = ts.map Sum.inr) :
    Matrix (F.Tup O.sort × ((Fin ts.length → F.X false × F.X true) × Fine.wordTy Yl (regroupWord lw ts)))
      ((F.toFrob.sum G M).word (oldWord τ O.sort ++ nw)) ℂ :=
  ((1 : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) ⊗ₖ (regroupMat Pcar I lw eI ts * listEmb emb ts)) *
    ofEquiv ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ O.sort) nw).trans
      ((tupWord F G M O.sort).prodCongr ((Equiv.cast (congrArg (F.toFrob.sum G M).word hnw)).trans
        (wordMapInr F G M ts))))

/-- Entrywise formula for the middle factor of the presentation at a list of new codes. -/
theorem presMid_apply (ts : List τ) (o : F.Tup O.sort) (f : Fin ts.length → F.X false × F.X true)
    (w : Fine.wordTy Yl (regroupWord lw ts)) (x : F.Tup O.sort) (y : (F.toFrob.sum G M).word
        (ts.map (Sum.inr : τ → Bool ⊕ τ))) :
    presMid F G M O Pcar emb lw eI ts (ts.map (Sum.inr : τ → Bool ⊕ τ)) rfl (o, (f, w))
        ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ O.sort) (ts.map (Sum.inr : τ → Bool ⊕ τ))).symm
            ((tupWord F G M O.sort).symm x, y)) =
      (if o = x then 1 else 0) * (regroupMat Pcar I lw eI ts * listEmb emb ts) (f, w) (wordMapInr F G M ts y) := by
  rw [presMid, mul_ofEquiv, submatrix_apply]
  simp only [id, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.cast_refl, Equiv.refl_apply, kroneckerMap_apply, Matrix.one_apply]

/-- Entrywise formula for the middle factor of the presentation followed by the word projection. -/
theorem presMid_wordProj_apply (ts : List τ) (o : F.Tup O.sort) (f : Fin ts.length → F.X false × F.X true)
    (w : Fine.wordTy Yl (regroupWord lw ts)) (x : F.Tup O.sort) (y : (F.toFrob.sum G M).word
        (ts.map (Sum.inr : τ → Bool ⊕ τ))) :
    (presMid F G M O Pcar emb lw eI ts (ts.map (Sum.inr : τ → Bool ⊕ τ)) rfl *
        (F.toFrob.sum G M).wordProj (oldWord τ O.sort ++ ts.map (Sum.inr : τ → Bool ⊕ τ))) (o, (f, w))
        ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ O.sort) (ts.map (Sum.inr : τ → Bool ⊕ τ))).symm
            ((tupWord F G M O.sort).symm x, y)) =
      (if o = x then 1 else 0) * regPres F G M Pcar emb lw eI ts (f, w) y := by
  rw [Matrix.mul_apply, ← (wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ O.sort)
      (ts.map (Sum.inr : τ → Bool ⊕ τ))).symm.sum_comp,
    Fintype.sum_prod_type, sum_tup F G M O.sort, regPres_apply]
  simp only [presMid_apply, (F.toFrob.sum G M).wordProj_append, wordKron_wordAppend_apply,
    wordProj_oldWord F G M, Matrix.one_apply, Equiv.apply_eq_iff_eq, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum]

/-- The regrouped presentation followed by a place multiplication at a new code `t`, entrywise. -/
theorem regPres_mul_placeMul (ts : List τ) (q : Fin (ts.map Sum.inr).length) (t : τ)
    (h : (ts.map Sum.inr).get q = Sum.inr t) (ξ : ((F.toFrob.sum G M).code (Sum.inr t)).H → ℂ)
    (r : (Fin ts.length → F.X false × F.X true) × Fine.wordTy Yl (regroupWord lw ts))
    (y : (F.toFrob.sum G M).word (ts.map Sum.inr)) :
    ∑ z, regPres F G M Pcar emb lw eI ts r z * (F.toFrob.sum G M).placeMul (ts.map Sum.inr) q (Sum.inr t) h ξ z y =
      ∑ y', (regroupMat Pcar I lw eI ts * listEmb emb ts) r (wordMapInr F G M ts y') *
        (F.toFrob.sum G M).placeMul (ts.map Sum.inr) q (Sum.inr t) h ξ y' y := by
  have e : ∀ y', ∑ z, (F.toFrob.sum G M).wordProj (ts.map Sum.inr) y' z *
      (F.toFrob.sum G M).placeMul (ts.map Sum.inr) q (Sum.inr t) h ξ z y =
      (F.toFrob.sum G M).placeMul (ts.map Sum.inr) q (Sum.inr t) h ξ y' y := fun y' => by
    rw [← Matrix.mul_apply, FrobCodeFamily.wordProj_mul_placeMul]
  simp only [regPres_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [← e y', Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- **The presentation before the permutation of the places carries the pair elements**, on the points: a function of
the pair at `jj` of the adjoined frame is carried to the left multiplication of the word at the place of the new letter
by the image of the function. -/
theorem presMid_carried {B : τ → Prop} (hRL : RelLeftOn F G emb lw eI rel B)
    (hRC : RelCross F G Pcar emb lw eI rel)
    (hRM : RelMix F G M rel) (hP : ∀ t, (G.code t).P * rel t = rel t) (ts : List τ) (nw : List (Bool ⊕ τ))
    (hnw : nw = ts.map Sum.inr) (jj : ℕ) (hjj : jj < ts.length) (hjn : jj < nw.length)
    (hq : jj + (oldWord τ O.sort).length < (oldWord τ O.sort ++ nw).length) (t : τ) (hB : B t)
    (h : (oldWord τ O.sort ++ nw).get ⟨jj + (oldWord τ O.sort).length, hq⟩ = Sum.inr t)
    (hn : nw.get ⟨jj, hjn⟩ = Sum.inr t) (ζ : F.X false × F.X true → ℂ) (o : F.Tup O.sort)
    (f : Fin ts.length → F.X false × F.X true) (w : Fine.wordTy Yl (regroupWord lw ts)) (x : F.Tup O.sort)
    (y : (F.toFrob.sum G M).word nw) :
    ∑ o', ∑ f', (∑ q, ζ q * ∑ p₁, pairPass F O.sort (o, p₁) (q, o') * pairMerge F ts.length ⟨jj, hjj⟩ f (p₁, f')) *
        (presMid F G M O Pcar emb lw eI ts nw hnw * (F.toFrob.sum G M).wordProj (oldWord τ O.sort ++ nw)) (o', (f', w))
        ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ O.sort) nw).symm
            ((tupWord F G M O.sort).symm x, y)) =
      ∑ m', presMid F G M O Pcar emb lw eI ts nw hnw (o, (f, w)) m' *
        (F.toFrob.sum G M).placeMul (oldWord τ O.sort ++ nw) ⟨jj + (oldWord τ O.sort).length, hq⟩ (Sum.inr t) h
          (fun a => (rel t *ᵥ ζ) ((newCodePt F G M t).symm a)) m'
          ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ O.sort) nw).symm
              ((tupWord F G M O.sort).symm x, y)) := by
  subst hnw
  simp only [presMid_wordProj_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← (wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ O.sort) (ts.map Sum.inr)).symm.sum_comp,
      Fintype.sum_prod_type,
    sum_tup F G M O.sort]
  simp only [presMid_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [placeMul_old_append_inr F G M rel hP hRM O.sort (ts.map Sum.inr) jj hjn hq t hn h ζ o x]
  rw [sum_shape6, sum_shape7]
  refine Finset.sum_congr rfl fun q _ => congrArg (ζ q * ·) (Finset.sum_congr rfl fun p₁ _ => ?_)
  rw [← regPres_mul_placeMul F G M Pcar emb lw eI ts ⟨jj, hjn⟩ t hn,
    pair_new F G M Pcar emb lw eI rel hRL hRC hP ts jj hjj hjn t hn hB f w p₁ y]

end PresMid

/-- **A matrix times a permutation matrix** is the permutation matrix times the matrix reindexed on both sides. -/
theorem mul_ofEquiv_eq_ofEquiv_mul {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (N : Matrix B B ℂ)
    (e : A ≃ B) : N * ofEquiv e = ofEquiv e * N.submatrix e e := by
  rw [mul_ofEquiv, ofEquiv_mul]
  ext i j
  simp only [submatrix_apply, id, Equiv.apply_symm_apply]

/-- A matrix is the reindexing back of its reindexing along an equivalence. -/
theorem eq_submatrix_symm_submatrix {A B : Type} (N : Matrix A A ℂ) (e : A ≃ B) :
    N = (N.submatrix e.symm e.symm).submatrix e e := by
  rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]

section PairSlots

variable (F : CodeFamily Bool)

/-- **The merge into a pair along an equality of the numbers of pairs.** -/
theorem pairMerge_cast {m n : ℕ} (h : m = n) (jj : Fin n) (hjj : (jj : ℕ) < m)
    (f f' : Fin m → F.X false × F.X true) {g g' : Fin n → F.X false × F.X true}
    (hg : ∀ i, g i = f (Fin.cast h.symm i)) (hg' : ∀ i, g' i = f' (Fin.cast h.symm i)) (p : F.X false × F.X true) :
    pairMerge F n jj g (p, g') = pairMerge F m ⟨jj, hjj⟩ f (p, f') := by
  subst h
  obtain rfl : g = f := funext hg
  obtain rfl : g' = f' := funext hg'
  rfl

variable (O : OuterOpening F)

/-- **The point at a slot of a pair is a function of the pair.** -/
theorem slotPoint_pair (n : ℕ) (k : Fin (O.n + 2 * n + 2)) (hk : ¬ (k : ℕ) < O.n + 2)
    (a : F.X (adjoinedSort F O n k)) :
    ∃ (j : Fin n) (ζ : F.X false × F.X true → ℂ), (j : ℕ) = ((k : ℕ) - (O.n + 2)) / 2 ∧
      slotPoint F (adjoinedSort F O n) k a = fun z => ζ ((adjoinedTupEquiv F O n z).2 j) := by
  have hkn := k.isLt
  obtain ⟨j, hjv⟩ : ∃ j : Fin n, (j : ℕ) = ((k : ℕ) - (O.n + 2)) / 2 := ⟨⟨((k : ℕ) - (O.n + 2)) / 2, by omega⟩, rfl⟩
  have hj : (k : ℕ) = O.n + 2 + 2 * j ∨ (k : ℕ) = O.n + 2 + 2 * j + 1 := by
    omega
  rcases hj with hj | hj
  · have e : ∀ z : F.Tup (adjoinedSort F O n),
        (⟨false, ((adjoinedTupEquiv F O n z).2 j).1⟩ : Σ c, F.X c) = ⟨adjoinedSort F O n k, z k⟩ := fun z =>
      (adjoinedTupEquiv_pair F O n z j).1.trans
        (congrArg (fun i => (⟨adjoinedSort F O n i, z i⟩ : Σ c, F.X c)) (Fin.ext hj.symm))
    refine ⟨j, fun p => if (⟨false, p.1⟩ : Σ c, F.X c) = ⟨adjoinedSort F O n k, a⟩ then 1 else 0, hjv,
      funext fun z => ?_⟩
    simp only [slotPoint, e z, Sigma.mk.inj_iff, heq_iff_eq, eq_self_iff_true, true_and]
  · have e : ∀ z : F.Tup (adjoinedSort F O n),
        (⟨true, ((adjoinedTupEquiv F O n z).2 j).2⟩ : Σ c, F.X c) = ⟨adjoinedSort F O n k, z k⟩ := fun z =>
      (adjoinedTupEquiv_pair F O n z j).2.trans
        (congrArg (fun i => (⟨adjoinedSort F O n i, z i⟩ : Σ c, F.X c)) (Fin.ext hj.symm))
    refine ⟨j, fun p => if (⟨true, p.2⟩ : Σ c, F.X c) = ⟨adjoinedSort F O n k, a⟩ then 1 else 0, hjv,
      funext fun z => ?_⟩
    simp only [slotPoint, e z, Sigma.mk.inj_iff, heq_iff_eq, eq_self_iff_true, true_and]

end PairSlots

section PairCarried

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)

/-- The place of a new point, read back through the numbering of the new points. -/
theorem newPlaces_symm_val (i : Fin (Fintype.card (Σ t, C.X (Sum.inr t)))) :
    ((newPlaces F G M C).symm (C.newEnum.symm i) : ℕ) = i := by
  have hlen : (newSorts F G M C).length = Fintype.card (Σ t, C.X (Sum.inr t)) := List.length_ofFn
  rw [(Equiv.symm_apply_eq _).mpr (show C.newEnum.symm i =
    newPlaces F G M C (Fin.cast hlen.symm i) from rfl)]
  rfl

/-- **The permutation of the places carries the left multiplication of the frame word by a vector of a new code at a
place** to that of the word with the old points first, at the image place. -/
theorem permDiag_pair_comm (jj : ℕ)
    (hq : jj + (oldWord τ O.sort).length < (oldWord τ O.sort ++ newWord F G M C).length) (t : τ)
    (h : (oldWord τ O.sort ++ newWord F G M C).get ⟨jj + (oldWord τ O.sort).length, hq⟩ = Sum.inr t)
    (hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩) = Sum.inr t)
    (ξ : ((F.toFrob.sum G M).code (Sum.inr t)).H → ℂ) (hξ : ((F.toFrob.sum G M).code (Sum.inr t)).P *ᵥ ξ = ξ) :
    mat (framePermDiag F G M C O) * (F.toFrob.sum G M).placeMul C.frameWord
        ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩) (Sum.inr t) hfw ξ =
      (F.toFrob.sum G M).placeMul (oldWord τ O.sort ++ newWord F G M C) ⟨jj + (oldWord τ O.sort).length, hq⟩
        (Sum.inr t) h ξ * mat (framePermDiag F G M C O) := by
  have hv : (oldWord τ O.sort ++ newWord F G M C).get ((placesOld F G M C O).symm.symm
      ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩)) = Sum.inr t := by
    rw [Equiv.symm_symm, Equiv.apply_symm_apply]
    exact h
  rw [framePermDiag, (F.toFrob.sum G M).placeMul_permDiag _ _ _ _ _ _ hfw hv, hξ,
    placeMul_congr_place _ _ (show (placesOld F G M C O).symm.symm ((placesOld F G M C O).symm
      ⟨jj + (oldWord τ O.sort).length, hq⟩) = ⟨jj + (oldWord τ O.sort).length, hq⟩ by
        rw [Equiv.symm_symm, Equiv.apply_symm_apply]) _ hv h]

/-- The presentation before the permutation of the places is the regrouping of the rows of the presentation on the
pairs of the new word. -/
theorem presentPre_eq_presMid :
    presentPre F G M C O Pcar emb lw eI =
      ofEquiv (((Equiv.refl (F.Tup O.sort)).prodCongr (((newPlaces F G M C).arrowCongr
        (Equiv.refl (F.X false × F.X true))).prodCongr (Equiv.refl (Fine.wordTy Yl (newCellWord F G M C lw))))).trans
        (Equiv.prodAssoc _ _ _).symm) *
      presMid F G M O Pcar emb lw eI (newSorts F G M C) (newWord F G M C) (newWord_eq_map F G M C) := by
  rw [presentPre, Matrix.mul_assoc]
  rfl

/-- **The presentation before the permutation of the places carries a function of a pair of the adjoined frame** to the
left multiplication of the word with the old points first, at the place of the new point of the pair, by the image of
the function. -/
theorem presentPre_pairElem {B : τ → Prop} (hRL : RelLeftOn F G emb lw eI rel B)
    (hRC : RelCross F G Pcar emb lw eI rel)
    (hRM : RelMix F G M rel) (hP : ∀ t, (G.code t).P * rel t = rel t)
    (jj : Fin (Fintype.card (Σ t, C.X (Sum.inr t)))) (hB : B (newPoint F G M C jj).1) (ζ : F.X false × F.X true → ℂ)
    (hq : (jj : ℕ) + (oldWord τ O.sort).length < (oldWord τ O.sort ++ newWord F G M C).length)
    (h : (oldWord τ O.sort ++ newWord F G M C).get ⟨jj + (oldWord τ O.sort).length, hq⟩ =
      Sum.inr (newPoint F G M C jj).1) :
    (((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
        (fun z => ζ ((adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t))) z).2 jj))).submatrix
        (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum).symm (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t))
            C.newEnum).symm) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        presentPre F G M C O Pcar emb lw eI * (F.toFrob.sum G M).wordProj (oldWord τ O.sort ++ newWord F G M C) =
      presentPre F G M C O Pcar emb lw eI * (F.toFrob.sum G M).placeMul (oldWord τ O.sort ++ newWord F G M C)
        ⟨jj + (oldWord τ O.sort).length, hq⟩ (Sum.inr (newPoint F G M C jj).1) h
        (fun a => (rel (newPoint F G M C jj).1 *ᵥ ζ) ((newCodePt F G M (newPoint F G M C jj).1).symm a)) := by
  have hlen : (newSorts F G M C).length = Fintype.card (Σ t, C.X (Sum.inr t)) := List.length_ofFn
  have hjj : (jj : ℕ) < (newSorts F G M C).length := by
    rw [hlen]
    exact jj.isLt
  have hjn : (jj : ℕ) < (newWord F G M C).length := by
    rw [List.length_ofFn]
    exact jj.isLt
  have hn : (newWord F G M C).get ⟨jj, hjn⟩ = Sum.inr (newPoint F G M C jj).1 := by
    rw [List.get_ofFn]
    rfl
  rw [presentPre_eq_presMid]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc, mul_ofEquiv_eq_ofEquiv_mul, Matrix.mul_assoc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  ext ⟨o, f, w⟩ m
  obtain ⟨x₁, y, rfl⟩ : ∃ a b, m = (wordAppend (fun c => ((F.toFrob.sum G M).code c).H) (oldWord τ O.sort)
      (newWord F G M C)).symm (a, b) := ⟨_, _, (Equiv.symm_apply_apply _ m).symm⟩
  obtain ⟨x, rfl⟩ : ∃ x, x₁ = (tupWord F G M O.sort).symm x := ⟨_, (Equiv.symm_apply_apply _ x₁).symm⟩
  have hE : ∀ (o' : F.Tup O.sort) (f' : Fin (newSorts F G M C).length → F.X false × F.X true)
      (w' : Fine.wordTy Yl (newCellWord F G M C lw)),
      (((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
        (fun z => ζ ((adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t))) z).2 jj))).submatrix
        (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum).symm (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t))
            C.newEnum).symm) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)).submatrix
        (((Equiv.refl (F.Tup O.sort)).prodCongr (((newPlaces F G M C).arrowCongr
          (Equiv.refl (F.X false × F.X true))).prodCongr (Equiv.refl (Fine.wordTy Yl (newCellWord F G M C lw))))).trans
          (Equiv.prodAssoc _ _ _).symm)
        (((Equiv.refl (F.Tup O.sort)).prodCongr (((newPlaces F G M C).arrowCongr
          (Equiv.refl (F.X false × F.X true))).prodCongr (Equiv.refl (Fine.wordTy Yl (newCellWord F G M C lw))))).trans
          (Equiv.prodAssoc _ _ _).symm) (o, (f, w)) (o', (f', w')) =
        (∑ q, ζ q * ∑ p₁, pairPass F O.sort (o, p₁) (q, o') *
          pairMerge F (newSorts F G M C).length ⟨jj, hjj⟩ f (p₁, f')) * (if w = w' then 1 else 0) := by
    intro o' f' w'
    show leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
        (fun z => ζ ((adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t))) z).2 jj))
        ((adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t)))).symm
          (o, fun i => f ((newPlaces F G M C).symm (C.newEnum.symm i))))
        ((adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t)))).symm
          (o', fun i => f' ((newPlaces F G M C).symm (C.newEnum.symm i)))) *
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) w w' = _
    rw [leftMulM_adjoined_pairElem F G M O, Matrix.one_apply]
    have hg : ∀ i, f ((newPlaces F G M C).symm (C.newEnum.symm i)) =
        f (Fin.cast hlen.symm i) := fun i => congrArg f (Fin.ext (newPlaces_symm_val F G M C i))
    have hg' : ∀ i, f' ((newPlaces F G M C).symm (C.newEnum.symm i)) =
        f' (Fin.cast hlen.symm i) := fun i => congrArg f' (Fin.ext (newPlaces_symm_val F G M C i))
    refine congrArg (· * _) (Finset.sum_congr rfl fun q _ => congrArg (ζ q * ·)
      (Finset.sum_congr rfl fun p₁ _ => congrArg (_ * ·) ?_))
    exact pairMerge_cast F hlen jj hjj f f' hg hg' p₁
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type]
  simp only [hE, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact presMid_carried F G M O Pcar emb lw eI rel hRL hRC hRM hP (newSorts F G M C) (newWord F G M C)
    (newWord_eq_map F G M C) jj hjj hjn hq _ hB h hn ζ o f w x y

/-- **The presentation in product form carries a function of a pair of the adjoined frame** to the left
multiplication of the frame word at the place of the new point of the pair by the image of the function. -/
theorem adjoinedPresentProd_pairElem {B : τ → Prop} (hRL : RelLeftOn F G emb lw eI rel B)
    (hRC : RelCross F G Pcar emb lw eI rel)
    (hRM : RelMix F G M rel) (hP : ∀ t, (G.code t).P * rel t = rel t)
    (jj : Fin (Fintype.card (Σ t, C.X (Sum.inr t)))) (hB : B (newPoint F G M C jj).1) (ζ : F.X false × F.X true → ℂ)
    (hq : (jj : ℕ) + (oldWord τ O.sort).length < (oldWord τ O.sort ++ newWord F G M C).length)
    (h : (oldWord τ O.sort ++ newWord F G M C).get ⟨jj + (oldWord τ O.sort).length, hq⟩ =
      Sum.inr (newPoint F G M C jj).1)
    (hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩) =
      Sum.inr (newPoint F G M C jj).1) :
    (((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
        (fun z => ζ ((adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t))) z).2 jj))).submatrix
        (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum).symm (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t))
            C.newEnum).symm) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresentProd F G M C O Pcar emb lw eI =
      adjoinedPresentProd F G M C O Pcar emb lw eI * (F.toFrob.sum G M).placeMul C.frameWord
        ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩) (Sum.inr (newPoint F G M C jj).1) hfw
        (fun a => (rel (newPoint F G M C jj).1 *ᵥ ζ) ((newCodePt F G M (newPoint F G M C jj).1).symm a)) := by
  have hξ : ((F.toFrob.sum G M).code (Sum.inr (newPoint F G M C jj).1)).P *ᵥ
      (fun a => (rel (newPoint F G M C jj).1 *ᵥ ζ) ((newCodePt F G M (newPoint F G M C jj).1).symm a)) =
      fun a => (rel (newPoint F G M C jj).1 *ᵥ ζ) ((newCodePt F G M (newPoint F G M C jj).1).symm a) := by
    show (G.code (newPoint F G M C jj).1).P *ᵥ (rel (newPoint F G M C jj).1 *ᵥ ζ) =
      rel (newPoint F G M C jj).1 *ᵥ ζ
    rw [Matrix.mulVec_mulVec, hP]
  rw [adjoinedPresentProd_eq_pre, Matrix.mul_assoc (presentPre F G M C O Pcar emb lw eI),
    permDiag_pair_comm F G M C O jj hq _ h hfw _ hξ, ← Matrix.mul_assoc (presentPre F G M C O Pcar emb lw eI),
    ← presentPre_pairElem F G M C O Pcar emb lw eI rel hRL hRC hRM hP jj hB ζ hq h,
    Matrix.mul_assoc _ ((F.toFrob.sum G M).wordProj _), (F.toFrob.sum G M).wordProj_mul (mat_isDiagram _),
    Matrix.mul_assoc]

variable {Y : Type} [Fintype Y] [DecidableEq Y] {k' : ℕ} (R'' : C.FrameResolution k')
  {c : Matrix (Y × C.frameCode.H) (C.frameCode.H × Y) ℂ} {Jp : Matrix (Fin k' × Y) (Fin k' × Y) ℂ}
  {Gm : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ}

/-- **The functions of a pair of the adjoined frame are carried by the presentation**, by the left multiplications of
the frame word at the places of the new points by the images of the functions. -/
theorem presentCarried_pairElem (hG : Record.FullPowerRep C.fullMul c R''.ι Jp Gm)
    {B : τ → Prop} (hRL : RelLeftOn F G emb lw eI rel B) (hRC : RelCross F G Pcar emb lw eI rel)
    (hRM : RelMix F G M rel) (hP : ∀ t, (G.code t).P * rel t = rel t)
    (jj : Fin (Fintype.card (Σ t, C.X (Sum.inr t)))) (hB : B (newPoint F G M C jj).1) (ζ : F.X false × F.X true → ℂ) :
    PresentCarried F G M C O Pcar emb lw eI Gm
      (fun z => ζ ((adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t))) z).2 jj)) := by
  have hjn : (jj : ℕ) < (newWord F G M C).length := by
    rw [List.length_ofFn]
    exact jj.isLt
  have hq : (jj : ℕ) + (oldWord τ O.sort).length < (oldWord τ O.sort ++ newWord F G M C).length := by
    rw [List.length_append]
    omega
  have hn : (newWord F G M C).get ⟨jj, hjn⟩ = Sum.inr (newPoint F G M C jj).1 := by
    rw [List.get_ofFn]
    rfl
  have h : (oldWord τ O.sort ++ newWord F G M C).get ⟨jj + (oldWord τ O.sort).length, hq⟩ =
      Sum.inr (newPoint F G M C jj).1 := (get_append_add _ _ _ hq hjn).trans hn
  have hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩) =
      Sum.inr (newPoint F G M C jj).1 := (placesOld_symm_get F G M C O _).trans h
  obtain ⟨x, hX⟩ : ∃ x, (F.toFrob.sum G M).placeMul C.frameWord
      ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩) _ hfw
      (fun a => (rel (newPoint F G M C jj).1 *ᵥ ζ) ((newCodePt F G M (newPoint F G M C jj).1).symm a)) =
        leftMulM C.fullMul x * frameDiagMat C (𝟙 _) :=
    ⟨_, (F.toFrob.sum G M).placeMul_eq_leftMulM _ _ _ _ _⟩
  refine ⟨(F.toFrob.sum G M).placeMul C.frameWord
      ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩) _ hfw
      (fun a => (rel (newPoint F G M C jj).1 *ᵥ ζ) ((newCodePt F G M (newPoint F G M C jj).1).symm a)), ?_,
    (F.toFrob.sum G M).wordProj_mul_placeMul _ _ _ _ _, ?_⟩
  · rw [eq_submatrix_symm_submatrix (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
      (fun z => ζ ((adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t))) z).2 jj)))
      (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum)]
    unfold presentFrame adjoinedPresent
    refine (kron_submatrix_mul _ _ _).trans (Eq.trans ?_ (submatrix_id_mul_right _ _ _).symm)
    congr 1
    exact adjoinedPresentProd_pairElem F G M C O Pcar emb lw eI rel hRL hRC hRM hP jj hB ζ hq h hfw
  · rw [hX]
    exact leftMulM_proj_comm_rep F G M C R'' hG x

end PairCarried

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
