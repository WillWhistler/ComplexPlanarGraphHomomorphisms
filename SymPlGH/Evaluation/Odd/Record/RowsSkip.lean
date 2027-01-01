module

public import SymPlGH.Evaluation.Odd.Record.RowsExpr

/-!
# Selected parts kept away from one bounded letter

Lemma 14.24 (a transport `β_{X,M} : XM → NX` has a separate position at each of
`M, N`, where the two strands terminate), Lemma 14.37, Section 14 (independent selections are placed on
them; the long update uses the unselected current as the bounded port and performs the second bounded
projection only at the end).

The selection of a word at its letters other than `j` (`selAtSkip`) is the sum of its selections at all positions of
`j` (`sum_selAt_update`: the readers of a letter sum to the identity); it does not depend on the position at `j`
(`selAtSkip_congr`). A map keeps the selected parts away from the output letter `j` (`SelMapSkip`) when this selection
of its output fixes the image of its selected input. So do the coupons with a bounded output port (`CouponSelSkip`)
and the nodes (`KeepsSelSkip`):

* a tensor product with a node keeping the selected parts, at the letter of the bounded factor
  (`keepsSelSkip_tensor_left`, `keepsSelSkip_tensor_right`);
* a composite, when the second node keeps them whatever position its input has at the bounded letter of the first
  (`keepsSelSkip_comp`, and `keepsSel_comp_skip` when the second node keeps them at every letter): summing over the
  slots of the bounded letter reads it nowhere (`sel_comp_skip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The selection at a word with one letter left unread -/

section Summed

/-- The readers of a letter at all its slots sum to the identity (`reader_sum`). -/
theorem sum_readerAt (laws : R.Laws) (a : Fin R.letters) :
    ∑ i : Fin (R.readerCount a), R.readerAt a i.val = 1 := by
  have h := laws.reader_sum a
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [RecordDatum.readerAt, i.isLt]

/-- **The selection at a word with one letter left unread.** -/
def selAtSkip (laws : R.Laws) : (u : List (Fin R.letters)) → (ℕ → ℕ) → ℕ →
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K
  | [], _, _ => 1
  | a :: u, p, 0 => passOn (R.refPassage laws a) (R.selAt laws u fun k => p (k + 1))
  | a :: u, p, j + 1 => firstOn (R.readerAt a (p 0)) (WordIdx R.letterDim u) *
      passOn (R.refPassage laws a) (selAtSkip laws u (fun k => p (k + 1)) j)

/-- The first-factor extension commutes with finite sums. -/
theorem firstOn_sum {ι Y : Type} (s : Finset ι) (T : ι → Matrix (R.Reg × Y) (R.Reg × Y) L.K) (W : Type)
    [DecidableEq W] : firstOn (∑ i ∈ s, T i) W = ∑ i ∈ s, firstOn (T i) W := by
  ext p q
  simp [firstOn, Matrix.sum_apply]

/-- The first-factor extension of the identity is the identity. -/
theorem firstOn_one' {Y : Type} [DecidableEq Y] (W : Type) [DecidableEq W] :
    firstOn (1 : Matrix (R.Reg × Y) (R.Reg × Y) L.K) W = 1 := by
  ext ⟨a, y, w⟩ ⟨b, z, x⟩
  simp only [firstOn, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = b <;> by_cases h2 : y = z <;> by_cases h3 : w = x <;> simp [h1, h2, h3]

/-- The passage of a map commutes with finite sums. -/
theorem passOn_sum {ι : Type} {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    (P : RefPassage R.Reg Y L.K) (s : Finset ι) (S : ι → Matrix (R.Reg × W) (R.Reg × W) L.K) :
    passOn P (∑ i ∈ s, S i) = ∑ i ∈ s, passOn P (S i) := by
  have h : onSecond Y (∑ i ∈ s, S i) = ∑ i ∈ s, onSecond Y (S i) := by
    ext p q
    simp [onSecond, Matrix.sum_apply]
  unfold passOn
  rw [h, Matrix.mul_sum, Matrix.sum_mul]

/-- **Summing one slot of a selection leaves its letter unread** (the readers sum to the identity). -/
theorem sum_selAt_update (laws : R.Laws) : ∀ (u : List (Fin R.letters)) (p : ℕ → ℕ) (j : ℕ) (hj : j < u.length),
    ∑ i : Fin (R.readerCount (u.get ⟨j, hj⟩)), R.selAt laws u (Function.update p j i.val) = selAtSkip laws u p j
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | a :: u, p, 0, _ => by
      simp only [RecordDatum.selAt, selAtSkip, Function.update_self]
      have hrest : ∀ i : ℕ, (fun k => Function.update p 0 i (k + 1)) = fun k => p (k + 1) := fun i => by
        funext k; simp
      simp only [hrest, List.get_eq_getElem, List.getElem_cons_zero]
      rw [← Matrix.sum_mul, ← firstOn_sum, sum_readerAt laws a, firstOn_one', Matrix.one_mul]
  | a :: u, p, j + 1, hj => by
      simp only [RecordDatum.selAt, selAtSkip]
      have h0 : ∀ i : ℕ, Function.update p (j + 1) i 0 = p 0 := fun i => by simp
      have hrest : ∀ i : ℕ, (fun k => Function.update p (j + 1) i (k + 1)) = Function.update (fun k => p (k + 1)) j i :=
        fun i => by
          funext k
          by_cases hk : k = j
          · subst hk; simp
          · simp [Function.update_of_ne hk, Function.update_of_ne (show k + 1 ≠ j + 1 by omega)]
      simp only [h0, hrest, ← Finset.mul_sum]
      rw [← passOn_sum]
      congr 2
      exact sum_selAt_update laws u (fun k => p (k + 1)) j (by simpa using hj)

end Summed

/-- **The selection with a letter left unread does not depend on the position at that letter.** -/
theorem selAtSkip_congr (laws : R.Laws) : ∀ (u : List (Fin R.letters)) (p p' : ℕ → ℕ) (j : ℕ),
    (∀ k, k ≠ j → p k = p' k) → selAtSkip laws u p j = selAtSkip laws u p' j
  | [], _, _, _, _ => rfl
  | _ :: u, p, p', 0, h => by
      have e : (fun k => p (k + 1)) = fun k => p' (k + 1) := funext fun k => h (k + 1) (by omega)
      simp only [selAtSkip, e]
  | _ :: u, p, p', j + 1, h => by
      simp only [selAtSkip]
      rw [h 0 (by omega), selAtSkip_congr laws u (fun k => p (k + 1)) (fun k => p' (k + 1)) j
        fun k hk => h (k + 1) (by omega)]

/-- The selection of a one-letter word with its letter left unread is the identity. -/
theorem selAtSkip_single (laws : R.Laws) (a : Fin R.letters) (p : ℕ → ℕ) : selAtSkip laws [a] p 0 = 1 := by
  change passOn (R.refPassage laws a) (1 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K) = 1
  exact passOn_one _

/-- The selection with a letter left unread commutes with the left multiplications of the regular range. -/
theorem selAtSkip_leftLinear (laws : R.Laws) (u : List (Fin R.letters)) (p : ℕ → ℕ) (j : ℕ) (hj : j < u.length)
    (x : R.Reg → L.K) :
    (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
      selAtSkip laws u p j = selAtSkip laws u p j *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) := by
  rw [← sum_selAt_update laws u p j hj, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => R.selAt_leftLinear laws u _ x

/-- Updating the left part of an appended position function updates the left function. -/
theorem update_appendPos_left (u : List (Fin R.letters)) (p p' : ℕ → ℕ) (j : ℕ) (hj : j < u.length) (i : ℕ) :
    Function.update (R.appendPos u p p') j i = R.appendPos u (Function.update p j i) p' := by
  funext k
  unfold RecordDatum.appendPos
  by_cases hk : k = j
  · subst hk
    simp [hj]
  · by_cases hk' : k < u.length
    · simp [hk, hk']
    · simp [hk, hk']

/-- Updating the right part of an appended position function updates the right function. -/
theorem update_appendPos_right (u : List (Fin R.letters)) (p p' : ℕ → ℕ) (j i : ℕ) :
    Function.update (R.appendPos u p p') (j + u.length) i = R.appendPos u p (Function.update p' j i) := by
  funext k
  unfold RecordDatum.appendPos
  by_cases hk : k < u.length
  · have hne : k ≠ j + u.length := by omega
    simp [hk, hne]
  · by_cases hkj : k = j + u.length
    · subst hkj
      simp
    · have hne : k - u.length ≠ j := by omega
      simp [hk, hkj, hne]

/-- Reindexing commutes with finite sums. -/
theorem submatrix_sum_equiv {ι A B A' B' : Type} (s : Finset ι) (M : ι → Matrix A B L.K) (e : A' ≃ A) (f : B' ≃ B) :
    (∑ i ∈ s, M i).submatrix e f = ∑ i ∈ s, (M i).submatrix e f := by
  ext a b
  simp [Matrix.submatrix_apply, Matrix.sum_apply]

/-- **The selection of a concatenation with a letter of the first word left unread.** -/
theorem selAtSkip_append_left (laws : R.Laws) (u u' : List (Fin R.letters)) (p p' : ℕ → ℕ) (j : ℕ)
    (hj : j < u.length) :
    selAtSkip laws (u ++ u') (R.appendPos u p p') j =
      (firstOn (selAtSkip laws u p j) (WordIdx R.letterDim u') *
        passOn (wordPassage (R.refPassage laws) u) (R.selAt laws u' p')).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u')) := by
  have hj' : j < (u ++ u').length := by rw [List.length_append]; omega
  have hget : R.readerCount ((u ++ u').get ⟨j, hj'⟩) = R.readerCount (u.get ⟨j, hj⟩) := by
    simp [List.getElem_append_left hj]
  rw [← sum_selAt_update laws (u ++ u') _ j hj', ← sum_selAt_update laws u p j hj, firstOn_sum, Matrix.sum_mul,
    submatrix_sum_equiv]
  refine Fintype.sum_equiv (finCongr hget) _ _ fun i => ?_
  rw [update_appendPos_left u p p' j hj, R.selAt_append laws]
  rfl

/-- **The selection of a concatenation with a letter of the second word left unread.** -/
theorem selAtSkip_append_right (laws : R.Laws) (u u' : List (Fin R.letters)) (p p' : ℕ → ℕ) (j : ℕ)
    (hj : j < u'.length) :
    selAtSkip laws (u ++ u') (R.appendPos u p p') (j + u.length) =
      (firstOn (R.selAt laws u p) (WordIdx R.letterDim u') *
        passOn (wordPassage (R.refPassage laws) u) (selAtSkip laws u' p' j)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u')) := by
  have hj' : j + u.length < (u ++ u').length := by rw [List.length_append]; omega
  have hget : R.readerCount ((u ++ u').get ⟨j + u.length, hj'⟩) = R.readerCount (u'.get ⟨j, hj⟩) := by
    simp [List.getElem_append_right (show u.length ≤ j + u.length by omega)]
  rw [← sum_selAt_update laws (u ++ u') _ (j + u.length) hj', ← sum_selAt_update laws u' p' j hj, passOn_sum,
    Matrix.mul_sum, submatrix_sum_equiv]
  refine Fintype.sum_equiv (finCongr hget) _ _ fun i => ?_
  rw [update_appendPos_right u p p' j, R.selAt_append laws]
  rfl

/-! ## Maps and nodes keeping the selected parts away from a letter -/

variable {laws : R.Laws}

variable (laws) in
/-- **A map keeps the selected parts away from the output letter `j`** (Lemmas 14.24 and 14.36): the selection
of its output at the letters other than `j` fixes the image of its selected input. -/
def SelMapSkip {u v : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (p q : ℕ → ℕ) (j : ℕ) : Prop :=
  selAtSkip laws v q j * (X * R.selAt laws u p) = X * R.selAt laws u p

/-- **Summing the slots of the bounded letter reads it nowhere**: if a map keeps the selected parts away from the
letter `j` and a second map is fixed by `T` after the selection at every position of `j`, their composite is fixed
by `T`. -/
theorem sel_comp_skip {u v w : List (Fin R.letters)} (q : ℕ → ℕ) (j : ℕ) (hj : j < v.length)
    (F : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (G : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim v) L.K)
    (S : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K)
    (T : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (hF : selAtSkip laws v q j * (F * S) = F * S)
    (hG : ∀ i : Fin (R.readerCount (v.get ⟨j, hj⟩)),
      T * (G * R.selAt laws v (Function.update q j i.val)) = G * R.selAt laws v (Function.update q j i.val)) :
    T * (G * F * S) = G * F * S := by
  have e : G * F * S = ∑ i : Fin (R.readerCount (v.get ⟨j, hj⟩)),
      G * R.selAt laws v (Function.update q j i.val) * (F * S) := by
    calc G * F * S = G * (selAtSkip laws v q j * (F * S)) := by rw [hF, Matrix.mul_assoc]
      _ = _ := by
          rw [← sum_selAt_update laws v q j hj, Matrix.sum_mul, Matrix.mul_sum]
          simp only [Matrix.mul_assoc]
  rw [e, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc, hG i]

/-- **The tensor rule keeps the selected parts away from a letter of the first output word.** -/
theorem selMapSkip_tensor_left {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v)
    (g : Expr R.signature u' v') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g))
    (hc : R.ConsistentNode laws (Expr.tensor f g) ℓ) {p q p' q' : ℕ → ℕ} {j : ℕ} (hj : j < v.length)
    (hf : SelMapSkip laws (R.unitOf laws f ℓ.2.1) (R.movePos (R.topLabel g ℓ.2.2) u p) q j)
    (hg : R.SelMap laws (R.unitOf laws g ℓ.2.2) p' q') :
    SelMapSkip laws (R.unitOf laws (Expr.tensor f g) ℓ) (R.appendPos u p p') (R.appendPos v q q') j := by
  have key := R.tensorConj_sel laws (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v)
    (R.slotNatural_wordPassage laws u) (h := R.topLabel g ℓ.2.2)
    (Z := R.termOf laws f ℓ.2.1) (X := R.termOf laws g ℓ.2.2)
    (Ts := R.selAt laws u p) (Ths := R.selAt laws u (R.movePos (R.topLabel g ℓ.2.2) u p))
    (Tq := selAtSkip laws v q j) (St := R.selAt laws u' p') (Sq := R.selAt laws v' q')
    (R.selAt_rightLin laws u p) (R.selAt_rightLin laws u _) (R.selAt_slotAction laws _ u p)
    (R.term_rightLin laws f ℓ.2.1) (fun x => R.term_twistedLeft laws g ℓ.2.2 x)
    (fun x => R.selAt_leftLinear laws v' q' x) hf hg
  unfold SelMapSkip
  rw [R.unitOf_tensor laws f g ℓ hc, selAtSkip_append_left laws v v' q q' j hj, R.selAt_append laws,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, key]

/-- **The tensor rule keeps the selected parts away from a letter of the second output word.** -/
theorem selMapSkip_tensor_right {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v)
    (g : Expr R.signature u' v') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g))
    (hc : R.ConsistentNode laws (Expr.tensor f g) ℓ) {p q p' q' : ℕ → ℕ} {j : ℕ} (hj : j < v'.length)
    (hf : R.SelMap laws (R.unitOf laws f ℓ.2.1) (R.movePos (R.topLabel g ℓ.2.2) u p) q)
    (hg : SelMapSkip laws (R.unitOf laws g ℓ.2.2) p' q' j) :
    SelMapSkip laws (R.unitOf laws (Expr.tensor f g) ℓ) (R.appendPos u p p') (R.appendPos v q q') (j + v.length) := by
  have key := R.tensorConj_sel laws (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v)
    (R.slotNatural_wordPassage laws u) (h := R.topLabel g ℓ.2.2)
    (Z := R.termOf laws f ℓ.2.1) (X := R.termOf laws g ℓ.2.2)
    (Ts := R.selAt laws u p) (Ths := R.selAt laws u (R.movePos (R.topLabel g ℓ.2.2) u p))
    (Tq := R.selAt laws v q) (St := R.selAt laws u' p') (Sq := selAtSkip laws v' q' j)
    (R.selAt_rightLin laws u p) (R.selAt_rightLin laws u _) (R.selAt_slotAction laws _ u p)
    (R.term_rightLin laws f ℓ.2.1) (fun x => R.term_twistedLeft laws g ℓ.2.2 x)
    (fun x => selAtSkip_leftLinear laws v' q' j hj x) hf hg
  unfold SelMapSkip
  rw [R.unitOf_tensor laws f g ℓ hc, selAtSkip_append_right laws v v' q q' j hj, R.selAt_append laws,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, key]

/-- The selected word with the slot `i` at the letter `j`. -/
theorem exists_setSlot (sw : SelWord R) {u : List (Fin R.letters)} (h : sw.letters = u) (j : ℕ) (hj : j < u.length)
    (i : Fin (R.readerCount (u.get ⟨j, hj⟩))) :
    ∃ sw' : SelWord R, sw'.letters = u ∧ R.posOf sw' = Function.update (R.posOf sw) j i.val := by
  have hl : sw.length = u.length := by rw [← h, SelWord.letters, List.length_map]
  have hjs : j < sw.length := by omega
  refine ⟨sw.set j ⟨u.get ⟨j, hj⟩, i⟩, ?_, ?_⟩
  · rw [SelWord.letters, List.map_set]
    change (SelWord.letters sw).set j (u.get ⟨j, hj⟩) = u
    rw [h]
    simp
  · funext k
    by_cases hk : k = j
    · subst hk
      simp [RecordDatum.posOf, List.getElem?_set_self hjs]
    · simp [RecordDatum.posOf, Function.update_of_ne hk, List.getElem?_set_ne (Ne.symm hk)]

variable (laws) (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)

/-- **The coupons with a bounded output port keep the selected parts at their other ports**
(Lemmas 14.24 and 14.36): `bounded k = some j` names the bounded output port `j` of the coupon `k`. -/
def CouponSelSkip (bounded : Fin R.signature.coupons → Option ℕ) : Prop :=
  ∀ k j, bounded k = some j → ∀ (g : R.Perms) (su : SelWord R), su.letters = R.signature.input k →
    R.ConsistentNode laws (Expr.coupon k) g →
    SelMapSkip laws (R.unitOf laws (Expr.coupon k) g) (R.posOf su) (R.posOf (couponOut k g su)) j

/-- **A node keeps the selected parts away from its output letter `j`**: at every consistent label and input
selected word. -/
def KeepsSelSkip {u v : List (Fin R.letters)} (e : Expr R.signature u v) (j : ℕ) : Prop :=
  ∀ (ℓ : Expr.Labels R.Perms R.readerCount e) (su : SelWord R), su.letters = u → R.ConsistentNode laws e ℓ →
    SelMapSkip laws (R.unitOf laws e ℓ) (R.posOf su) (R.posOf (outSel couponOut e ℓ su)) j

variable {laws couponOut}

/-- A coupon with a bounded output port keeps the selected parts away from it. -/
theorem keepsSelSkip_coupon {bounded : Fin R.signature.coupons → Option ℕ}
    (skip : CouponSelSkip laws couponOut bounded) {k : Fin R.signature.coupons} {j : ℕ} (hk : bounded k = some j) :
    KeepsSelSkip laws couponOut (Expr.coupon k) j :=
  fun g su h hc => skip k j hk g su h hc

/-- The identity of a one-letter word keeps the selected parts away from its letter. -/
theorem keepsSelSkip_id_single (a : Fin R.letters) : KeepsSelSkip laws couponOut (Expr.id (S := R.signature) [a]) 0 :=
  fun g su _ hc => by
    unfold SelMapSkip
    rw [R.unitOf_id laws [a] g hc, selAtSkip_single, Matrix.one_mul]

variable (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
  (couponOut k g su).letters = R.signature.output k)

include couponLetters in
/-- **A tensor product keeps the selected parts away from a letter of its first factor** when the second factor
keeps them. -/
theorem keepsSelSkip_tensor_left {u v u' v' : List (Fin R.letters)} {f : Expr R.signature u v}
    {g : Expr R.signature u' v'} {j : ℕ} (hj : j < v.length) (hsf : KeepsSelSkip laws couponOut f j)
    (hsg : KeepsSel laws couponOut g) : KeepsSelSkip laws couponOut (Expr.tensor f g) j := by
  intro ℓ su h hc
  have h₀ : SelWord.letters (su.take u.length) = u := by
    rw [SelWord.letters_take, h, List.take_left' rfl]
  have h₁ : (SelWord.move (R.topLabel g ℓ.2.2) (su.take u.length)).letters = u := by
    rw [SelWord.letters_move, h₀]
  have h₂ : SelWord.letters (su.drop u.length) = u' := by
    rw [SelWord.letters_drop, h, List.drop_left' rfl]
  have hf := hsf ℓ.2.1 _ h₁ hc.1
  have hg := hsg ℓ.2.2 _ h₂ hc.2.1
  rw [posOf_move, h₀] at hf
  have key := selMapSkip_tensor_left f g ℓ hc hj hf hg
  rw [posOf_split su h, posOf_outSel_tensor couponLetters f g ℓ su h]
  exact key

include couponLetters in
/-- **A tensor product keeps the selected parts away from a letter of its second factor** when the first factor
keeps them: at the letter shifted by the first output word. -/
theorem keepsSelSkip_tensor_right {u v u' v' : List (Fin R.letters)} {f : Expr R.signature u v}
    {g : Expr R.signature u' v'} {j : ℕ} (hj : j < v'.length) (hsf : KeepsSel laws couponOut f)
    (hsg : KeepsSelSkip laws couponOut g j) : KeepsSelSkip laws couponOut (Expr.tensor f g) (j + v.length) := by
  intro ℓ su h hc
  have h₀ : SelWord.letters (su.take u.length) = u := by
    rw [SelWord.letters_take, h, List.take_left' rfl]
  have h₁ : (SelWord.move (R.topLabel g ℓ.2.2) (su.take u.length)).letters = u := by
    rw [SelWord.letters_move, h₀]
  have h₂ : SelWord.letters (su.drop u.length) = u' := by
    rw [SelWord.letters_drop, h, List.drop_left' rfl]
  have hf := hsf ℓ.2.1 _ h₁ hc.1
  have hg := hsg ℓ.2.2 _ h₂ hc.2.1
  rw [posOf_move, h₀] at hf
  have key := selMapSkip_tensor_right f g ℓ hc hj hf hg
  rw [posOf_split su h, posOf_outSel_tensor couponLetters f g ℓ su h]
  exact key

include couponLetters in
/-- **A composite keeps the selected parts away from a letter** when its first node keeps them away from the letter
`j` of its output and its second node keeps them away from `j'` whatever position its input has at `j`. -/
theorem keepsSelSkip_comp {u v w : List (Fin R.letters)} {f : Expr R.signature u v} {g : Expr R.signature v w}
    {j j' : ℕ} (hj : j < v.length) (hsf : KeepsSelSkip laws couponOut f j) (hsg : KeepsSelSkip laws couponOut g j')
    (indep : ∀ ℓ, R.ConsistentNode laws g ℓ → ∀ su su' : SelWord R, su.letters = v → su'.letters = v →
      (∀ k, k ≠ j → R.posOf su k = R.posOf su' k) → ∀ k, k ≠ j' →
        R.posOf (outSel couponOut g ℓ su) k = R.posOf (outSel couponOut g ℓ su') k) :
    KeepsSelSkip laws couponOut (Expr.comp f g) j' := by
  intro ℓ su h hc
  have hv := letters_outSel couponLetters f ℓ.2.1 su h
  unfold SelMapSkip
  rw [R.unitOf_comp laws f g ℓ hc]
  refine sel_comp_skip (R.posOf (outSel couponOut f ℓ.2.1 su)) j hj _ _ _ _ (hsf ℓ.2.1 su h hc.1) fun i => ?_
  obtain ⟨sv, hsv, hpos⟩ := exists_setSlot (outSel couponOut f ℓ.2.1 su) hv j hj i
  have hg := hsg ℓ.2.2 sv hsv hc.2.1
  unfold SelMapSkip at hg
  have agree : ∀ k, k ≠ j → R.posOf sv k = R.posOf (outSel couponOut f ℓ.2.1 su) k := by
    intro k hk
    rw [hpos, Function.update_of_ne hk]
  rw [selAtSkip_congr laws w _ (R.posOf (outSel couponOut g ℓ.2.2 (outSel couponOut f ℓ.2.1 su))) j'
    (indep ℓ.2.2 hc.2.1 sv _ hsv hv agree), hpos] at hg
  exact hg

include couponLetters in
/-- **A composite keeps the selected parts** when its first node keeps them away from the letter `j` of its output
and its second node keeps them, with output positions not depending on the position of its input at `j`. -/
theorem keepsSel_comp_skip {u v w : List (Fin R.letters)} {f : Expr R.signature u v} {g : Expr R.signature v w}
    {j : ℕ} (hj : j < v.length) (hsf : KeepsSelSkip laws couponOut f j) (hsg : KeepsSel laws couponOut g)
    (indep : ∀ ℓ, R.ConsistentNode laws g ℓ → ∀ su su' : SelWord R, su.letters = v → su'.letters = v →
      (∀ k, k ≠ j → R.posOf su k = R.posOf su' k) →
        R.posOf (outSel couponOut g ℓ su) = R.posOf (outSel couponOut g ℓ su')) :
    KeepsSel laws couponOut (Expr.comp f g) := by
  intro ℓ su h hc
  have hv := letters_outSel couponLetters f ℓ.2.1 su h
  unfold RecordDatum.SelMap
  rw [R.unitOf_comp laws f g ℓ hc]
  refine sel_comp_skip (R.posOf (outSel couponOut f ℓ.2.1 su)) j hj _ _ _ _ (hsf ℓ.2.1 su h hc.1) fun i => ?_
  obtain ⟨sv, hsv, hpos⟩ := exists_setSlot (outSel couponOut f ℓ.2.1 su) hv j hj i
  have hg := hsg ℓ.2.2 sv hsv hc.2.1
  unfold RecordDatum.SelMap at hg
  have agree : ∀ k, k ≠ j → R.posOf sv k = R.posOf (outSel couponOut f ℓ.2.1 su) k := by
    intro k hk
    rw [hpos, Function.update_of_ne hk]
  rw [indep ℓ.2.2 hc.2.1 sv _ hsv hv agree, hpos] at hg
  exact hg

end SymPlGH.Evaluation.Odd.Record
