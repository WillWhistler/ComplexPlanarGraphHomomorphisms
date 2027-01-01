module

public import SymPlGH.Evaluation.Odd.Record.LoopTransport
public import SymPlGH.Evaluation.Odd.Record.ExteriorClasses

/-!
# The loop transport along a word

Section 13 (the loop transport along `ω_p = X_1 ⋯ X_m`, nested loops with the selected pieces of the letters: the
enclosed test is a closed one-output test at `p_κ` whose reading at `ζ_γ` is `c_p > 0` times the reading of the test
at `ζ_(γ')`), Section 12, Section 14 (loops of selected old letters; walks of unselected carriers: the resulting word
reaches exactly `B_f` from `p`, and each nonzero block of the carrier contributes a strictly positive weight).

The nested loops of a word `W` around a closed expression `D` (`LoopCaps.loopS`, `LoopCaps.loopU`), `D` at the left
end of `W` at the inner lift `leftLift T.σ W ρ` and the outer gap at its right end at the lift `ρ`, read at an outer
block `c'`, give the readings of `D` at the inner blocks `c` weighted by the products of the letter weights along the
chains of blocks of the word (`LiftedLetters.selWeight`, `LiftedLetters.unselWeight`):

* `LoopCaps.twReadAt_loopS`, `LoopCaps.twReadAt_loopU`: when the list at the root of `D` is `1`, the reading of the
  loops at `c'` is `∑_c w(c, c') ·` the reading of `D` at `c`; `LoopCaps.twReadAt_loopS_eq_zero`,
  `LoopCaps.twReadAt_loopU_eq_zero`: for a nonempty word and another list at the root of `D` it is zero
  (together: `LoopCaps.twReadAt_loopS_ite`, `LoopCaps.twReadAt_loopU_ite`);
* the weights are real and nonnegative (`selWeight_nonneg`, `unselWeight_nonneg`), nonzero exactly along a chain of
  blocks joined by the readers at their slots (`selWeight_ne_zero_iff`, `LiftedLetters.selLinks`) or by some reader of
  every letter (`unselWeight_ne_zero_iff`, `LiftedLetters.wordLinks`);
* on a word of line letters a chain is the partial bijection of the selected word (`selLinks_iff_leftOf`), so the
  reading of the loops at `c'` is the single positive multiple of the reading of `D` at the block
  `M.leftOf (selectedAt (T.word W l) pos) c'` (`LoopCaps.twReadAt_loopS_line`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker ComplexOrder

/-! ## Sums of real nonnegative elements -/

section Nonneg

variable {L : ExactFieldPresentation}

/-- Products of elements with nonnegative complex images have nonnegative images. -/
theorem emb_mul_nonneg {x y : L.K} (hx : 0 ≤ L.complexEmbedding x) (hy : 0 ≤ L.complexEmbedding y) :
    0 ≤ L.complexEmbedding (x * y) := by
  rw [map_mul]
  exact mul_nonneg hx hy

/-- Finite sums of elements with nonnegative complex images have nonnegative images. -/
theorem emb_sum_nonneg {ι : Type} (s : Finset ι) (f : ι → L.K) (hf : ∀ i ∈ s, 0 ≤ L.complexEmbedding (f i)) :
    0 ≤ L.complexEmbedding (∑ i ∈ s, f i) := by
  rw [map_sum]
  exact Finset.sum_nonneg hf

/-- **A sum of real nonnegative elements is nonzero exactly when one of them is.** -/
theorem emb_sum_ne_zero_iff {ι : Type} (s : Finset ι) (f : ι → L.K)
    (hf : ∀ i ∈ s, 0 ≤ L.complexEmbedding (f i)) : ∑ i ∈ s, f i ≠ 0 ↔ ∃ i ∈ s, f i ≠ 0 := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    exact h (Finset.sum_eq_zero hcon)
  · rintro ⟨i, hi, hne⟩ h0
    have hpos : 0 < L.complexEmbedding (f i) := by
      refine lt_of_le_of_ne (hf i hi) fun e => hne ?_
      exact L.complexEmbedding.injective (e.symm.trans (map_zero _).symm)
    have hsum : 0 < L.complexEmbedding (∑ i ∈ s, f i) := by
      rw [map_sum]
      exact Finset.sum_pos' hf ⟨i, hi, hpos⟩
    rw [h0, map_zero] at hsum
    exact lt_irrefl _ hsum

end Nonneg

/-! ## The weights along a word -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) (M : MoritaLines R laws)

/-- **The weight of the nested selected loops of a word** starting at the left lift `l`, with the reader slots `pos`
of its typed letters: `w(c, c') = ∑_b κ_(pos 0)(c, b) w'(b, c')`, the first letter from its left block `c` to its
right block `b`, then the rest of the word. -/
def selWeight : ∀ (W : List (Fin n)) (l : H), ((i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i)))
    → Fin M.blocks → Fin M.blocks → L.K
  | [], _, _, c, c' => if c = c' then 1 else 0
  | a :: W, l, pos, c, c' => ∑ b, M.loopWeight (T.lo l a) {T.posHead pos} c b *
      selWeight W (T.σ a * l) (T.posTail pos) b c'

/-- **A chain of blocks along a selected word**: every typed letter joins its left block to its right block through
its reader slot. -/
def selLinks : ∀ (W : List (Fin n)) (l : H), ((i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i)))
    → Fin M.blocks → Fin M.blocks → Prop
  | [], _, _, c, c' => c = c'
  | a :: W, l, pos, c, c' => ∃ b, 0 < M.mult (T.lo l a) (T.posHead pos) c b ∧
      selLinks W (T.σ a * l) (T.posTail pos) b c'

/-- **The weight of the nested unselected loops of a word** ending at the right lift `ρ`: every letter at its left
lift, all its readers summed. -/
def unselWeight : List (Fin n) → H → Fin M.blocks → Fin M.blocks → L.K
  | [], _, c, c' => if c = c' then 1 else 0
  | a :: W, ρ, c, c' => ∑ b, M.loopWeight (T.lo (leftLift T.σ (a :: W) ρ) a) Finset.univ c b *
      unselWeight W ρ b c'

/-- The selected weight of a word has a nonnegative complex image. -/
theorem selWeight_nonneg : ∀ (W : List (Fin n)) (l : H)
    (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))) (c c' : Fin M.blocks),
    0 ≤ L.complexEmbedding (T.selWeight M W l pos c c')
  | [], _, _, c, c' => by
      unfold selWeight
      split_ifs <;> simp
  | a :: W, l, pos, c, c' => emb_sum_nonneg _ _ fun b _ =>
      emb_mul_nonneg (M.loopWeight_nonneg _ _ _ _) (selWeight_nonneg W (T.σ a * l) _ b c')

/-- The selected weight of a word is nonzero exactly when the selected links join the two blocks. -/
theorem selWeight_ne_zero_iff : ∀ (W : List (Fin n)) (l : H)
    (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))) (c c' : Fin M.blocks),
    T.selWeight M W l pos c c' ≠ 0 ↔ T.selLinks M W l pos c c'
  | [], _, _, c, c' => by
      unfold selWeight selLinks
      split_ifs with h <;> simp [h]
  | a :: W, l, pos, c, c' => by
      unfold selWeight selLinks
      rw [emb_sum_ne_zero_iff _ _ fun b _ =>
        emb_mul_nonneg (M.loopWeight_nonneg _ _ _ _) (T.selWeight_nonneg M W (T.σ a * l) _ b c')]
      simp only [Finset.mem_univ, true_and, mul_ne_zero_iff, M.loopWeight_ne_zero_iff, Finset.mem_singleton,
        exists_eq_left, selWeight_ne_zero_iff W (T.σ a * l)]

/-- The unselected weight of a word has a nonnegative complex image. -/
theorem unselWeight_nonneg : ∀ (W : List (Fin n)) (ρ : H) (c c' : Fin M.blocks),
    0 ≤ L.complexEmbedding (T.unselWeight M W ρ c c')
  | [], _, c, c' => by
      unfold unselWeight
      split_ifs <;> simp
  | a :: W, ρ, c, c' => emb_sum_nonneg _ _ fun b _ =>
      emb_mul_nonneg (M.loopWeight_nonneg _ _ _ _) (unselWeight_nonneg W ρ b c')

/-- The unselected weight of a word is nonzero exactly when the word links join the two blocks. -/
theorem unselWeight_ne_zero_iff : ∀ (W : List (Fin n)) (ρ : H) (c c' : Fin M.blocks),
    T.unselWeight M W ρ c c' ≠ 0 ↔ T.wordLinks M W ρ c c'
  | [], _, c, c' => by
      unfold unselWeight wordLinks
      split_ifs with h <;> simp [h]
  | a :: W, ρ, c, c' => by
      unfold unselWeight wordLinks
      rw [emb_sum_ne_zero_iff _ _ fun b _ =>
        emb_mul_nonneg (M.loopWeight_nonneg _ _ _ _) (T.unselWeight_nonneg M W ρ b c')]
      simp only [Finset.mem_univ, true_and, mul_ne_zero_iff, M.loopWeight_ne_zero_iff, MoritaLines.letterLinks,
        unselWeight_ne_zero_iff W ρ]

end LiftedLetters

/-! ## The selected words of line letters -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) (M : MoritaLines R laws)

/-- The selected letters of the empty word are empty. -/
theorem selectedAt_nil (l : H) (pos : (i : Fin (T.word [] l).length) → Fin (R.readerCount ((T.word [] l).get i))) :
    selectedAt (T.word [] l) pos = [] := rfl

/-- The selected letters of `a :: W` start with the typed letter of `a` at its reader position. -/
theorem selectedAt_cons (a : Fin n) (W : List (Fin n)) (l : H)
    (pos : (i : Fin (T.word (a :: W) l).length) → Fin (R.readerCount ((T.word (a :: W) l).get i))) :
    selectedAt (T.word (a :: W) l) pos =
      ⟨T.lo l a, T.posHead pos⟩ :: selectedAt (T.word W (T.σ a * l)) (T.posTail pos) := by
  show List.ofFn (fun i : Fin ((T.word W (T.σ a * l)).length + 1) =>
    (⟨(T.word (a :: W) l).get i, pos i⟩ : Σ x : Fin R.letters, Fin (R.readerCount x))) = _
  rw [List.ofFn_succ]
  rfl

/-- **On a word of line letters a chain of blocks is the partial bijection of the selected word** (Lemma 13.23): the
chains from `c` to `c'` are the pairs with `c` the left block of `c'`. -/
theorem selLinks_iff_leftOf : ∀ (W : List (Fin n)) (l : H)
    (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))),
    (∀ x ∈ T.word W l, M.isLine x) → ∀ c c' : Fin M.blocks,
      T.selLinks M W l pos c c' ↔ M.leftOf (selectedAt (T.word W l) pos) c' = some c
  | [], l, pos, _, c, c' => by
      rw [selectedAt_nil]
      simp only [selLinks, MoritaLines.leftOf, Option.some.injEq]
      exact eq_comm
  | a :: W, l, pos, hline, c, c' => by
      classical
      have hl : M.isLine (T.lo l a) := hline _ List.mem_cons_self
      have ht : ∀ x ∈ T.word W (T.σ a * l), M.isLine x := fun x hx => hline x (List.mem_cons_of_mem _ hx)
      rw [selectedAt_cons]
      simp only [selLinks, MoritaLines.leftOf]
      constructor
      · rintro ⟨b, hm, hb⟩
        rw [(selLinks_iff_leftOf W (T.σ a * l) (T.posTail pos) ht b c').mp hb, Option.bind_some]
        have hex : ∃ b', 0 < M.mult (T.lo l a) (T.posHead pos) b' b := ⟨c, hm⟩
        rw [dite_eq_left hex]
        exact congrArg some (M.line_partial _ hl _ _ _ _ (Classical.choose_spec hex) hm)
      · intro h
        obtain ⟨b, hb, hstep⟩ := Option.bind_eq_some_iff.mp h
        refine ⟨b, ?_, (selLinks_iff_leftOf W (T.σ a * l) (T.posTail pos) ht b c').mpr hb⟩
        split_ifs at hstep with hex
        rw [← Option.some.inj hstep]
        exact Classical.choose_spec hex

end LiftedLetters

/-! ## The readings of the loops of a word -/

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}
  (M : MoritaLines R laws)

/-- The reading of the loop of a selected letter at its typed reader slot, with the inner lift given. -/
theorem twReadAt_loop1S_at (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ l : H) (a : Fin n)
    (hl : leftLift T.σ [a] ρ = l) (D : Expr S [] []) (i : Fin (R.readerCount (T.lo l a)))
    (ℓ : Expr.Labels R.Perms readers D) (c' : Fin M.blocks) (htop : Expr.top D ℓ = 1) :
    twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loop1S a D)
        (K.loop1LS a (Fin.cast (hreaders l a) i) ℓ) =
      ∑ b, M.loopWeight (T.lo l a) {i} b c' *
        twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M b l D ℓ := by
  subst hl
  rw [K.twReadAt_loop1S M hA hT, ite_eq_left htop]
  simp

/-- The reading of the loop of an unselected letter, with the inner lift given. -/
theorem twReadAt_loop1U_at (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ l : H) (a : Fin n)
    (hl : leftLift T.σ [a] ρ = l) (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D) (c' : Fin M.blocks)
    (htop : Expr.top D ℓ = 1) :
    twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loop1U a D) (K.loop1LU a ℓ) =
      ∑ b, M.loopWeight (T.lo l a) Finset.univ b c' *
        twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M b l D ℓ := by
  subst hl
  rw [K.twReadAt_loop1U M hA hT, ite_eq_left htop]

/-- **The loop transport along a selected word** (Sections 13 and 14): when the list at the root of `D` is `1`, the
nested loops of a word `W` around `D`, with the reader slots `pos` of its typed letters from the inner lift
`l = leftLift T.σ W ρ`, read at the outer block `c'`, give `∑_c w(c, c') ·` the readings of `D` at the inner blocks
`c`, `w = T.selWeight M W l pos`. -/
theorem twReadAt_loopS (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) :
    ∀ (W : List (Fin n)) (ρ l : H), leftLift T.σ W ρ = l →
      ∀ (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))) (D : Expr S [] [])
        (ℓ : Expr.Labels R.Perms readers D), Expr.top D ℓ = 1 → ∀ c' : Fin M.blocks,
      twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loopS W D)
          (K.loopLS hreaders W l pos ℓ) =
        ∑ c, T.selWeight M W l pos c c' *
          twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c l D ℓ
  | [], ρ, l, hl, pos, D, ℓ, _, c' => by
      rw [leftLift_nil] at hl
      subst hl
      simp only [LiftedLetters.selWeight, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
  | a :: W, ρ, l, hl, pos, D, ℓ, htop, c' => by
      have hl' : leftLift T.σ W ρ = T.σ a * l := by
        rw [← hl, ← T.σ_mul_leftLift_cons a W ρ]
      have hl1 : leftLift T.σ [a] (T.σ a * l) = l := by
        simp [leftLift]
      change twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loopS W (K.loop1S a D))
          (K.loopLS hreaders W (T.σ a * l) (T.posTail pos) (K.loop1LS a (Fin.cast (hreaders l a) (T.posHead pos)) ℓ)) =
        _
      rw [twReadAt_loopS hA hT W ρ (T.σ a * l) hl' (T.posTail pos) (K.loop1S a D) _ rfl c']
      simp only [K.twReadAt_loop1S_at M hA hT (T.σ a * l) l a hl1 D (T.posHead pos) ℓ _ htop,
        LiftedLetters.selWeight, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring

/-- **The loop transport along a word of unselected carriers** (Section 14): when the list at the root of `D` is `1`,
the nested loops of `W` around `D`, read at the outer block `c'`, give `∑_c w(c, c') ·` the readings of `D` at the
inner
blocks `c` at the inner lift `leftLift T.σ W ρ`, `w = T.unselWeight M W ρ`. -/
theorem twReadAt_loopU (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) :
    ∀ (W : List (Fin n)) (ρ : H) (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D), Expr.top D ℓ = 1 →
      ∀ c' : Fin M.blocks,
      twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loopU W D) (K.loopLU W ℓ) =
        ∑ c, T.unselWeight M W ρ c c' *
          twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c (leftLift T.σ W ρ) D ℓ
  | [], ρ, D, ℓ, _, c' => by
      simp only [LiftedLetters.unselWeight, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        leftLift_nil]
      rfl
  | a :: W, ρ, D, ℓ, htop, c' => by
      have hl1 : leftLift T.σ [a] (leftLift T.σ W ρ) = leftLift T.σ (a :: W) ρ := (leftLift_append T.σ [a] W ρ).symm
      change twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loopU W (K.loop1U a D))
          (K.loopLU W (K.loop1LU a ℓ)) = _
      rw [twReadAt_loopU hA hT W ρ (K.loop1U a D) _ rfl c']
      simp only [K.twReadAt_loop1U_at M hA hT (leftLift T.σ W ρ) (leftLift T.σ (a :: W) ρ) a hl1 D ℓ _ htop,
        LiftedLetters.unselWeight, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring

/-- **The nested unselected loops of a nonempty word vanish on another list at the root of `D`.** -/
theorem twReadAt_loopU_eq_zero (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (W : List (Fin n))
    (hW : W ≠ []) (ρ : H) (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D) (htop : Expr.top D ℓ ≠ 1)
    (c' : Fin M.blocks) :
    twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loopU W D) (K.loopLU W ℓ) = 0 := by
  obtain ⟨a, W, rfl⟩ := List.exists_cons_of_ne_nil hW
  change twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loopU W (K.loop1U a D))
      (K.loopLU W (K.loop1LU a ℓ)) = 0
  rw [K.twReadAt_loopU M hA hT W ρ (K.loop1U a D) _ rfl c']
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [K.twReadAt_loop1U M hA hT, ite_eq_right htop, mul_zero]

/-- **The loop transport along a word of selected line letters** (Section 13 in the form of the
support witness): when the
list at the root of `D` is `1`, the reading of the loops at the outer block `c'` is the positive multiple
`T.selWeight M W l pos c c'` of the reading of `D` at the block `c` of the partial bijection of the selected word over
`c'`, and zero when there is none. -/
theorem twReadAt_loopS_line (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (W : List (Fin n)) (ρ : H)
    (pos : (i : Fin (T.word W (leftLift T.σ W ρ)).length) →
      Fin (R.readerCount ((T.word W (leftLift T.σ W ρ)).get i)))
    (hline : ∀ x ∈ T.word W (leftLift T.σ W ρ), M.isLine x) (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D)
    (htop : Expr.top D ℓ = 1) (c' : Fin M.blocks) :
    twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loopS W D)
        (K.loopLS hreaders W (leftLift T.σ W ρ) pos ℓ) =
      ∑ c, (if M.leftOf (selectedAt (T.word W (leftLift T.σ W ρ)) pos) c' = some c then
          T.selWeight M W (leftLift T.σ W ρ) pos c c' else 0) *
        twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c (leftLift T.σ W ρ) D ℓ := by
  rw [K.twReadAt_loopS M hA hT W ρ _ rfl pos D ℓ htop c']
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  · rfl
  · have hz : T.selWeight M W (leftLift T.σ W ρ) pos c c' = 0 := by
      by_contra hne
      exact h ((T.selLinks_iff_leftOf M W _ pos hline c c').mp ((T.selWeight_ne_zero_iff M W _ pos c c').mp hne))
    rw [hz]

/-- **The weight of the line word at its block is positive.** -/
theorem selWeight_pos_line (W : List (Fin n)) (l : H)
    (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i)))
    (hline : ∀ x ∈ T.word W l, M.isLine x) {c c' : Fin M.blocks}
    (h : M.leftOf (selectedAt (T.word W l) pos) c' = some c) :
    0 < L.complexEmbedding (T.selWeight M W l pos c c') := by
  refine lt_of_le_of_ne (T.selWeight_nonneg M W l pos c c') fun e => ?_
  have hne : T.selWeight M W l pos c c' ≠ 0 :=
    (T.selWeight_ne_zero_iff M W l pos c c').mpr ((T.selLinks_iff_leftOf M W l pos hline c c').mpr h)
  exact hne (L.complexEmbedding.injective (e.symm.trans (map_zero _).symm))

end LoopCaps

end SymPlGH.Evaluation.Odd.Record
