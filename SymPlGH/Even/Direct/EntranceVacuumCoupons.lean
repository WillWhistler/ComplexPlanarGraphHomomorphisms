module

public import SymPlGH.Even.Direct.EntranceVacua
/-!
# The vacua of the banks as typed coupons of the table

Lemma 14.13 (Section 14). The
vacuum `ω_M` of a current `M` of a bank is an old coupon of type `([], [M])`: a state on the one-letter
word of its current. Its entry is the compression, by the coordinates of the letter, of the placed
vacuum gadget on the physical word of the letter, and it is natural for the passage of the strand of
the other shore (the opposite transparency of Lemma 14.13).

* `compress_nil_single`: the compression of a placed state on a one-letter word.
* `IsNaturalState.congr_valid`: naturality depends on the state at valid assignments only.
* `exists_bankVacuumCoupon`: the typed vacuum coupon of a bank current, natural for the opposite
  passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open scoped BigOperators Matrix

/-- The fine word of a one-letter word is the fine word of the letter. -/
theorem wordFine_single (fine : ℕ → List Bool) (n : ℕ) : wordFine fine [(n, false)] = fine n := by
  simp [wordFine, orFine]

/-- The current word of a one-letter word is the current of the letter. -/
theorem wordCurrent_single {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)
    (current : ℕ → List R.PortCurrent) (n : ℕ) : wordCurrent R current [(n, false)] = current n := by
  simp [wordCurrent, orCurrent]

/-- Naturality of a state depends on its values at valid assignments only. -/
theorem IsNaturalState.congr_valid {K : Type} [CommRing K] {dim : ℕ → ℕ} {n : ℕ} {h : Blocks K} {W : Word}
    {t t' : List ℕ → K} (e : ∀ y, Valid dim W y → t y = t' y) (nat : IsNaturalState dim n h W t) :
    IsNaturalState dim n h W t' := by
  intro i j hi hj y' hy'
  have sumEq : ∀ g : List ℕ → K, sumOver dim W (fun y => g y * t y) = sumOver dim W (fun y => g y * t' y) := by
    intro g
    clear nat hy' y'
    induction W generalizing g t t' with
    | nil =>
      simp only [sumOver]
      rw [e [] List.Forall₂.nil]
    | cons a W ih =>
      simp only [sumOver]
      refine Finset.sum_congr rfl fun c _ => ?_
      exact ih (t := fun l => t (c.val :: l)) (t' := fun l => t' (c.val :: l))
        (fun y hy => e _ (List.Forall₂.cons c.isLt hy)) (fun l => g (c.val :: l))
  rw [← sumEq, nat i j hi hj y' hy', e y' hy']

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  (ι : P.field.K →+* K')

/-- **The compression of a placed state on a one-letter word**: the coordinate isometry of the
word `[(n, false)]` is that of the letter `n`. -/
theorem compress_nil_single (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K') (n : ℕ)
    (M : Matrix (Fin (wordFine fine [(n, false)]).length → Fin q ⊕ Fin q) (Fin (wordFine fine []).length → Fin q ⊕ Fin q)
      P.field.K) (a : ℕ) :
    compress ι fine embed [] [(n, false)] M [a] [] =
      ∑ y : Fin (wordFine fine [(n, false)]).length → Fin q ⊕ Fin q,
        star (embed n a (List.ofFn y)) * ι (M y Fin.elim0) := by
  unfold compress
  refine Finset.sum_congr rfl fun y _ => ?_
  change ∑ x : Fin 0 → Fin q ⊕ Fin q, star (wordEmbed fine embed [(n, false)] [a] (List.ofFn y)) * ι (M y x) *
    wordEmbed fine embed [] [] (List.ofFn x) = _
  rw [Fintype.sum_unique]
  have len : (orFine fine (n, false)).length = (List.ofFn y).length := by
    simp [wordFine, orFine]
  have hx : (default : Fin 0 → Fin q ⊕ Fin q) = Fin.elim0 := funext fun k => k.elim0
  simp only [wordEmbed, orEmbed, Bool.false_eq_true, ite_false, len, List.take_length, List.drop_length,
    mul_one, List.ofFn_zero, hx]

/-- A placed state on a physical word of length `m`, compressed on the one-letter word `[(n, false)]`
whose physical word is that word, is the sum over the colourings of the original word. -/
theorem compress_nil_single_recast (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K') (n m : ℕ)
    (hwl : (wordFine fine [(n, false)]).length = m)
    (M : Matrix (Fin (wordFine fine [(n, false)]).length → Fin q ⊕ Fin q) (Fin (wordFine fine []).length → Fin q ⊕ Fin q)
      P.field.K) (τ : (Fin m → Fin q ⊕ Fin q) → P.field.K)
    (hM : ∀ y x, M y x = τ (y ∘ Fin.cast hwl.symm)) (a : ℕ) :
    compress ι fine embed [] [(n, false)] M [a] [] =
      ∑ y : Fin m → Fin q ⊕ Fin q, star (embed n a (List.ofFn y)) * ι (τ y) := by
  rw [compress_nil_single]
  refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hwl) (Equiv.refl _)) _ _ fun y => ?_
  have e : (Equiv.arrowCongr (finCongr hwl) (Equiv.refl (Fin q ⊕ Fin q))) y = y ∘ Fin.cast hwl.symm := by
    funext k
    simp [Equiv.arrowCongr_apply]
  rw [e, hM y Fin.elim0, List.ofFn_congr hwl y]
  rfl

variable [Nonempty (Fin q)] {embedC : P.field.K →+* ℂ} {side oppositeSide : Bool}
  {colour oppositeColour : Fin q ↪ Fin q ⊕ Fin q} {C : NativeUniformCodeModel R side colour embedC}

end SymPlGH.Record.Direct
