module

public import SymPlGH.Paper.Section15StepsBundlesStrings
public import SymPlGH.Paper.Section15StepsLiftsLetterString

/-!
# Section 15.11, group D10: elements of `𝒩` that pass the further lists

For the proof of Lemma 15.56: an element of `𝒩` that is central in the list algebra with further numbers
`𝒩' = 𝒩 ⊗ ℛ` passes the further lists by the exchange (`PassesTail`), which is what `Γ` needs to carry its right
action (`longOut_adjRight`).

* `long_sum_tailCross`: the crossing of the further lists, summed over the lists, is the identity.
* `tailVec`: an element `1 ⊗ ρ` on the further numbers only.
* `passesTail_of_central`: an element of `𝒩` central in `𝒩'` passes the further lists by the exchange.
* `longPos`, `appendSort_longPos`, `tupJoin_longPos`, `slotPoint_longPos`, `frameProd_appendedConst`,
  `place_longPos`: the numbers, points and places of `𝒩` read in `𝒩'`.
* `isPlace_appended`, `passesTail_place`: a place of `𝒩` is a place of `𝒩'`, and it passes the further lists by the
  exchange.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid


/-- Nested sums in another order. -/
theorem longSum_reorder_d {A0 : Type} {A1 : Type} {A2 : Type} {A3 : Type} {A4 : Type} [Fintype A0] [Fintype A1] [Fintype A2] [Fintype A3] [Fintype A4] (f : A0 → A1 → A2 → A3 → A4 → ℂ) :
    ∑ a0, ∑ a1, ∑ a2, ∑ a3, ∑ a4, f a0 a1 a2 a3 a4 = ∑ a1, ∑ a3, ∑ a4, ∑ a0, ∑ a2, f a0 a1 a2 a3 a4 := by
  have h1 : ∑ a0, ∑ a1, ∑ a2, ∑ a3, ∑ a4, f a0 a1 a2 a3 a4 = ∑ p : A0 × A1 × A2 × A3 × A4, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by simp only [Fintype.sum_prod_type]
  have h2 : ∑ a1, ∑ a3, ∑ a4, ∑ a0, ∑ a2, f a0 a1 a2 a3 a4 = ∑ p : A1 × A3 × A4 × A0 × A2, f p.2.2.2.1 p.1 p.2.2.2.2 p.2.1 p.2.2.1 := by simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.2.1, p.2.2.2.2, p.1, p.2.2.1)
      invFun := fun p => (p.2.2.2.1, p.1, p.2.2.2.2, p.2.1, p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

section Places

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)

/-- **The crossing of the further lists, summed over the lists**, is the identity. -/
theorem long_sum_tailCross (w : F.Tup s) (A xt : F.Tup t) :
    ∑ y, F.tailCross t s w y A xt = if A = xt then 1 else 0 := by
  have hq : ∀ y, F.tailCross t s w y A xt =
      star (cableBlocks (fun i => (longTailCarrier F t).pass (s i)) y w xt A) := fun y =>
    (F.star_cableBlocks_of_cross (longTailCarrier F t) t (Equiv.refl _) (longTailCarrier_cross F t) s y w xt A).symm
  simp only [hq, ← star_sum]
  have hc := CodeFamily.cableBlocks_colSum_of (fun i => (longTailCarrier F t).pass (s i))
    (fun i c => ((longTailCarrier F t).magic (s i)).columnSum c) w
  have e := congrFun (congrFun hc xt) A
  rw [Matrix.sum_apply] at e
  rw [e, Matrix.one_apply]
  by_cases h : xt = A
  · subst h; simp
  · simp [h, Ne.symm h]

/-- An element on the further numbers only, `1 ⊗ ρ`. -/
def tailVec (ρ : F.Tup t → ℂ) : F.Tup (CodeFamily.appendSort t s) → ℂ := fun z => ρ (F.tupSplit t s z).2

/-- **An element of `𝒩` central in the longer list algebra passes the further lists by the exchange.** -/
theorem passesTail_of_central (η : F.Tup s → ℂ)
    (hη : ∀ η' : F.Tup (CodeFamily.appendSort t s) → ℂ,
      F.frameProd (CodeFamily.appendSort t s) (F.appendedConst t s η) η' =
        F.frameProd (CodeFamily.appendSort t s) η' (F.appendedConst t s η)) :
    PassesTail F s t η := by
  intro h A C
  have e := congrFun (hη (tailVec F s t (fun r => if r = C then 1 else 0))) (F.tupJoin t s h A)
  simp only [CodeFamily.frameProd, CodeFamily.appendedConst, tailVec] at e
  rw [F.sum_tupJoin t s, F.sum_tupJoin t s] at e
  simp only [F.sum_tupJoin t s, F.tupSplit_tupJoin, F.frameMul_appendSort t s] at e
  -- left side: η h δ(A, C); right side: the crossing applied to η
  have hl : ∑ x : F.Tup s, ∑ xt : F.Tup t, ∑ y : F.Tup s, ∑ yt : F.Tup t,
      (∑ w, ∑ A', F.frameMul s h (x, w) * F.tailCross t s w y A' xt * F.frameMul t A (A', yt)) * η x *
        (if yt = C then 1 else 0) = η h * (if A = C then 1 else 0) := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
    have s1 : ∀ x xt w A', ∑ y, F.frameMul s h (x, w) * F.tailCross t s w y A' xt * F.frameMul t A (A', C) * η x =
        F.frameMul s h (x, w) * (if A' = xt then 1 else 0) * F.frameMul t A (A', C) * η x := by
      intro x xt w A'
      simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [long_sum_tailCross F s t w A' xt]
    have s1' : ∀ x xt, ∑ y, ∑ w, ∑ A', F.frameMul s h (x, w) * F.tailCross t s w y A' xt * F.frameMul t A (A', C) *
        η x = ∑ w, ∑ A', F.frameMul s h (x, w) * (if A' = xt then 1 else 0) * F.frameMul t A (A', C) * η x := by
      intro x xt
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun A' _ => s1 x xt w A'
    simp only [s1']
    simp only [mul_ite, ite_mul, mul_one, one_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have s2 : ∀ x xt, ∑ w, F.frameMul s h (x, w) * F.frameMul t A (xt, C) * η x =
        (if h = x then 1 else 0) * F.frameMul t A (xt, C) * η x := by
      intro x xt
      rw [← Finset.sum_mul, ← Finset.sum_mul, F.frame_mul_unit s h x]
    simp only [s2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Fintype.sum_eq_single h (fun x hx => by simp [Ne.symm hx])]
    simp only [if_true]
    rw [← Finset.sum_mul, F.frame_unit_mul t A C]
    split_ifs <;> simp
  have hr : ∑ x : F.Tup s, ∑ xt : F.Tup t, ∑ y : F.Tup s, ∑ yt : F.Tup t,
      (∑ w, ∑ A', F.frameMul s h (x, w) * F.tailCross t s w y A' xt * F.frameMul t A (A', yt)) *
        (if xt = C then 1 else 0) * η y = ∑ b, F.tailCross t s h b A C * η b := by
    simp only [mul_ite, ite_mul, mul_one, one_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [longSum_reorder_d]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e1 : ∀ w A', ∑ x, ∑ yt, F.frameMul s h (x, w) * F.tailCross t s w y A' C * F.frameMul t A (A', yt) * η y =
        (if h = w then 1 else 0) * F.tailCross t s w y A' C * (if A = A' then 1 else 0) * η y := by
      intro w A'
      rw [← F.frame_unit_mul s h w, ← F.frame_mul_unit t A A']
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    simp only [e1, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [hl, hr] at e
  rw [← e]
  split_ifs <;> simp

end Places

section LongPlaces

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)

/-- The number of `𝒩'` that is the number `i` of `𝒩`. -/
def longPos (i : Fin N) : Fin (P + N) := ⟨i.val, by omega⟩

theorem appendSort_longPos (i : Fin N) : CodeFamily.appendSort t s (longPos (P := P) i) = s i := by
  rw [CodeFamily.appendSort_apply, dif_pos (show (longPos (P := P) i).val < N from i.isLt)]
  rfl

/-- The entry of a join at a number of `𝒩` is the entry of the tuple on `𝒩`. -/
theorem tupJoin_longPos : ∀ {N : ℕ} (s : Fin N → Bool) (x : F.Tup s) (y : F.Tup t) (i : Fin N),
    HEq (F.tupJoin t s x y (longPos (P := P) i)) (x i)
  | 0, _, _, _, i => i.elim0
  | N + 1, s, x, y, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact HEq.rfl
    · have ih := tupJoin_longPos (Fin.tail s) (Fin.tail x) y j
      have e : (longPos (P := P) j.succ : Fin (P + (N + 1))) = (longPos (P := P) j).succ := Fin.ext rfl
      rw [e]
      exact ih

theorem heq_eq_iff_of {α β : Type} (h : α = β) {u a' : α} {x a : β} (hu : HEq u x) (ha : HEq a' a) :
    u = a' ↔ x = a := by
  subst h
  rw [heq_iff_eq] at hu ha
  subst hu ha
  rfl

/-- The point of a number of `𝒩`, read in `𝒩'`, is constant on the further numbers. -/
theorem slotPoint_longPos (i : Fin N) (a : F.X (s i)) (a' : F.X (CodeFamily.appendSort t s (longPos (P := P) i)))
    (ha : HEq a' a) :
    listGamma F (CodeFamily.appendSort t s) (longPos i) a' = F.appendedConst t s (listGamma F s i a) := by
  funext z
  rw [← F.tupJoin_tupSplit t s z]
  simp only [listGamma, SymPlGH.Evaluation.Odd.Codes.slotPoint, CodeFamily.appendedConst, F.tupSplit_tupJoin]
  have hiff := heq_eq_iff_of (congrArg F.X (appendSort_longPos s t i))
    (tupJoin_longPos F t s (F.tupSplit t s z).1 (F.tupSplit t s z).2 i) ha
  by_cases h1 : (F.tupSplit t s z).1 i = a
  · rw [if_pos (hiff.2 h1), if_pos h1]
  · rw [if_neg (fun h => h1 (hiff.1 h)), if_neg h1]

/-- **Elements constant on the further numbers multiply like their restrictions.** -/
theorem frameProd_appendedConst (v w : F.Tup s → ℂ) :
    F.frameProd (CodeFamily.appendSort t s) (F.appendedConst t s v) (F.appendedConst t s w) =
      F.appendedConst t s (F.frameProd s v w) := by
  have hL := F.leftMulM_appendedConst_eq t s v
  funext z
  have e1 : ∀ (S : ℕ) (u : Fin S → Bool) (v' w' : F.Tup u → ℂ) (z' : F.Tup u),
      F.frameProd u v' w' z' = ∑ y, leftMulM (F.frameMul u) v' z' y * w' y := by
    intro S u v' w' z'
    simp only [CodeFamily.frameProd, leftMulM, of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [← F.tupJoin_tupSplit t s z]
  simp only [CodeFamily.appendedConst, F.tupSplit_tupJoin]
  rw [e1, e1, hL, F.sum_tupJoin t s]
  simp only [submatrix_apply, kroneckerMap_apply, Matrix.one_apply, CodeFamily.appendedConst, F.tupSplit_tupJoin]
  have e : ∀ w : F.Tup (CodeFamily.appendSort t s), (F.tupJoinEquiv t s).symm w = F.tupSplit t s w := fun _ => rfl
  simp only [e, F.tupSplit_tupJoin, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **A place of `𝒩`, read in `𝒩'`**, is the place of the same numbers. -/
theorem place_longPos (l r : Fin N) (a : F.X (s l)) (b : F.X (s r))
    (a' : F.X (CodeFamily.appendSort t s (longPos (P := P) l))) (b' : F.X (CodeFamily.appendSort t s (longPos (P := P) r)))
    (ha : HEq a' a) (hb : HEq b' b) :
    place F (CodeFamily.appendSort t s) (longPos l) (longPos r) a' b' = F.appendedConst t s (place F s l r a b) := by
  unfold place
  rw [slotPoint_longPos F s t l a a' ha, slotPoint_longPos F s t r b b' hb, frameProd_appendedConst]

end LongPlaces

section LongPlacesShores

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)

/-- **A place of `𝒩` is a place of the list algebra with further numbers.** -/
theorem isPlace_appended {pc : (shoreFamily M).Tup s → ℂ} (hpc : IsPlace M s pc) :
    IsPlace M (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) := by
  obtain ⟨l, r, hl, hr, a, b, ha, hb, rfl⟩ := hpc
  have el := congrArg (shoreFamily M).X (appendSort_longPos (P := P) s t l)
  have er := congrArg (shoreFamily M).X (appendSort_longPos (P := P) s t r)
  refine ⟨longPos l, longPos r, by rw [appendSort_longPos]; exact hl, by rw [appendSort_longPos]; exact hr,
    cast el.symm a, cast er.symm b, (cast_heq _ _).trans ha, (cast_heq _ _).trans hb, ?_⟩
  exact (place_longPos (shoreFamily M) s t l r a b _ _ (cast_heq _ _) (cast_heq _ _)).symm

/-- **A place passes the further lists by the exchange.** -/
theorem passesTail_place {pc : (shoreFamily M).Tup s → ℂ} (hpc : IsPlace M s pc) : PassesTail (shoreFamily M) s t pc :=
  passesTail_of_central (shoreFamily M) s t pc
    (isPlace_letterFacts M (CodeFamily.appendSort t s) _ (isPlace_appended M s t hpc)).2.1

end LongPlacesShores

end SymPlGH.Paper.Section15Steps
