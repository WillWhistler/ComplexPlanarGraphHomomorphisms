module

public import SymPlGH.Evaluation.Odd.Record.RowsSkip

/-!
# Selected parts kept off the summed letters

Lemma 14.37 (inside an island the recursion retains every coordinate in
both physical rails; the rails are never selected at a block and are not reader-line
letters), Lemma 14.23 (the wiring record erases the physical strands), Lemma 14.34.

The physical letters of the island cores (the two rails and the leg of an enlarged port) are summed and never
selected: the selection laws hold at the other letters. Two position functions agree off the summed letters of a word
(`AgreeS`) when they agree at each of its other letters. A map keeps the selected parts off the summed letters
(`SelMapS`) when the image of its selected input vanishes under every selection of its output that differs from the
given positions at a letter that is not summed. A map keeping the selected parts keeps them off the summed letters
(`selMapS_of_selMap`), and on an output word without summed letters the two agree (`selMap_of_selMapS`). The tensor
rule keeps them (`selMapS_tensor`).

A node keeps the selected parts off the summed letters (`KeepsSelS`) when it does so at every consistent label and
input selected word:

* every node keeping the selected parts (`keepsSelS_of_keepsSel`), and every tensor product of such nodes
  (`keepsSelS_tensor`);
* a composite whose second node carries the positions off the summed letters (`FlowRespS`, `keepsSelS_comp`): the
  image of the first node splits over the slot assignments of its output (`sum_selAt_mul`), and the second node keeps
  each assignment agreeing with the output positions off the summed letters;
* a composite whose second node fixes its output positions off the summed letters whatever its input (`FlowConstS`,
  `keepsSelS_comp_const`), whatever its first node; in particular a composite followed by readers on two outer words
  beside the identity of summed letters (`keepsSelS_comp_gateReads`), as a read gate;
* an expression whose coupons carry positions or are occurrences read at their output (`keepsSelS_of_selNodes`), when
  the coupons carrying positions keep the selected parts off the summed letters (`CouponSelS`) and every coupon carries
  the positions off the summed letters (`flowRespS_of_coupons`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Positions agreeing off the summed letters -/

section Agree

variable (sm : Fin R.letters → Bool)

/-- **Two position functions agree off the summed letters** of a word: at each of its letters that is not summed. -/
def AgreeS (u : List (Fin R.letters)) (p q : ℕ → ℕ) : Prop :=
  ∀ k (hk : k < u.length), sm u[k] = false → p k = q k

variable {sm}

/-- Summed agreement is reflexive. -/
theorem agreeS_refl (u : List (Fin R.letters)) (p : ℕ → ℕ) : AgreeS sm u p p := fun _ _ _ => rfl

/-- Summed agreement is symmetric. -/
theorem AgreeS.symm {u : List (Fin R.letters)} {p q : ℕ → ℕ} (h : AgreeS sm u p q) : AgreeS sm u q p :=
  fun k hk hs => (h k hk hs).symm

/-- Summed agreement is transitive. -/
theorem AgreeS.trans {u : List (Fin R.letters)} {p q r : ℕ → ℕ} (h : AgreeS sm u p q) (h' : AgreeS sm u q r) :
    AgreeS sm u p r :=
  fun k hk hs => (h k hk hs).trans (h' k hk hs)

/-- Agreement implies summed agreement. -/
theorem agreeS_of_agree {u : List (Fin R.letters)} {p q : ℕ → ℕ} (h : R.Agree u p q) : AgreeS sm u p q :=
  fun k hk _ => h k hk

/-- On words with no summed letters, summed agreement is agreement. -/
theorem agree_of_agreeS {u : List (Fin R.letters)} (hn : ∀ a ∈ u, sm a = false) {p q : ℕ → ℕ}
    (h : AgreeS sm u p q) : R.Agree u p q :=
  fun k hk => h k hk (hn _ (List.getElem_mem hk))

/-- Any two position functions agree off the summed letters of a word of summed letters. -/
theorem agreeS_of_summed {u : List (Fin R.letters)} (hs : ∀ a ∈ u, sm a = true) (p q : ℕ → ℕ) : AgreeS sm u p q :=
  fun k hk h => by
    have e := hs _ (List.getElem_mem hk)
    rw [h] at e
    exact absurd e Bool.false_ne_true

/-- Positions of a concatenation agreeing off the summed letters on both words. -/
theorem agreeS_appendPos {v v' : List (Fin R.letters)} {q₁ r₁ q₂ r₂ : ℕ → ℕ} (h₁ : AgreeS sm v q₁ r₁)
    (h₂ : AgreeS sm v' q₂ r₂) : AgreeS sm (v ++ v') (R.appendPos v q₁ q₂) (R.appendPos v r₁ r₂) := by
  intro k hk hs
  unfold RecordDatum.appendPos
  by_cases hkv : k < v.length
  · simp only [hkv, ↓reduceIte]
    rw [List.getElem_append_left hkv] at hs
    exact h₁ k hkv hs
  · simp only [hkv, ↓reduceIte]
    have hk' : k - v.length < v'.length := by rw [List.length_append] at hk; omega
    rw [List.getElem_append_right (Nat.le_of_not_lt hkv)] at hs
    exact h₂ (k - v.length) hk' hs

/-- The two parts of positions of a concatenation agreeing off the summed letters. -/
theorem AgreeS.of_appendPos {v v' : List (Fin R.letters)} {q₁ r₁ q₂ r₂ : ℕ → ℕ}
    (h : AgreeS sm (v ++ v') (R.appendPos v q₁ q₂) (R.appendPos v r₁ r₂)) :
    AgreeS sm v q₁ r₁ ∧ AgreeS sm v' q₂ r₂ := by
  constructor
  · intro k hk hs
    have hk' : k < (v ++ v').length := by rw [List.length_append]; omega
    have e := h k hk' (by rw [List.getElem_append_left hk]; exact hs)
    simpa [RecordDatum.appendPos, hk] using e
  · intro k hk hs
    have hk' : k + v.length < (v ++ v').length := by rw [List.length_append]; omega
    have e := h (k + v.length) hk' (by
      rw [List.getElem_append_right (Nat.le_add_left _ _)]
      simpa using hs)
    simpa [RecordDatum.appendPos] using e

/-- The positions of a word split at a prefix: the positions of the prefix, then the shifted positions. -/
theorem appendPos_self (u : List (Fin R.letters)) (p : ℕ → ℕ) : R.appendPos u p (fun k => p (k + u.length)) = p := by
  funext k
  unfold RecordDatum.appendPos
  split_ifs with hk
  · rfl
  · show p (k - u.length + u.length) = p k
    rw [Nat.sub_add_cancel (Nat.le_of_not_lt hk)]

/-- The positions moved by a list, letter by letter. -/
theorem movePos_getElem (h : R.Perms) : ∀ (u : List (Fin R.letters)) (p : ℕ → ℕ) (k : ℕ) (hk : k < u.length),
    R.movePos h u p k = R.moveAt h u[k] (p k)
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: u, p, k + 1, hk => by
      show R.movePos h u (fun j => p (j + 1)) k = _
      rw [movePos_getElem h u _ k (by simpa using hk)]
      rfl

/-- Moving by a list keeps the agreement off the summed letters. -/
theorem agreeS_movePos (h : R.Perms) {u : List (Fin R.letters)} {p q : ℕ → ℕ} (hpq : AgreeS sm u p q) :
    AgreeS sm u (R.movePos h u p) (R.movePos h u q) := by
  intro k hk hs
  rw [movePos_getElem h u p k hk, movePos_getElem h u q k hk, hpq k hk hs]

end Agree

/-! ## Slot assignments as selected words -/

namespace RecordDatum

/-- **The selected word of a slot assignment.** -/
def SlotChoice.toSel {u : List (Fin R.letters)} (c : R.SlotChoice u) : SelWord R :=
  List.ofFn fun k : Fin u.length => (⟨u.get k, c k⟩ : Σ a : Fin R.letters, Fin (R.readerCount a))

/-- The letters of the selection of a slot choice are its word. -/
theorem SlotChoice.letters_toSel {u : List (Fin R.letters)} (c : R.SlotChoice u) : SelWord.letters c.toSel = u := by
  show (List.ofFn _).map Sigma.fst = u
  rw [List.map_ofFn]
  exact List.ofFn_get u

/-- The positions of the selection of a slot choice are its positions. -/
theorem SlotChoice.posOf_toSel {u : List (Fin R.letters)} (c : R.SlotChoice u) : R.posOf c.toSel = c.pos := by
  funext k
  by_cases hk : k < u.length
  · simp [RecordDatum.posOf, SlotChoice.toSel, SlotChoice.pos, hk]
  · simp [RecordDatum.posOf, SlotChoice.toSel, SlotChoice.pos, hk]

/-- Two slot assignments with agreeing positions are equal. -/
theorem SlotChoice.eq_of_agree {u : List (Fin R.letters)} {c c' : R.SlotChoice u} (h : R.Agree u c.pos c'.pos) :
    c = c' := by
  funext k
  apply Fin.ext
  have e := h k.val k.isLt
  simpa [SlotChoice.pos, k.isLt] using e

end RecordDatum

/-- The selection of a word depends only on the positions at its letters. -/
theorem selAt_eq_of_agree (laws : R.Laws) : ∀ (u : List (Fin R.letters)) {p q : ℕ → ℕ}, R.Agree u p q →
    R.selAt laws u p = R.selAt laws u q
  | [], _, _, _ => rfl
  | _ :: u, _, _, h => by
      simp only [RecordDatum.selAt]
      rw [h 0 (by simp), selAt_eq_of_agree laws u (fun k hk => h (k + 1) (by simp; omega))]

/-- **A map out of a word splits over the slot assignments of the word** (the selections sum to the identity). -/
theorem sum_selAt_mul (laws : R.Laws) (v : List (Fin R.letters)) {Y : Type}
    (X : Matrix (R.Reg × WordIdx R.letterDim v) Y L.K) :
    X = ∑ c : R.SlotChoice v, R.selAt laws v c.pos * X := by
  rw [← Matrix.sum_mul, R.sum_selAt laws v, Matrix.one_mul]

/-! ## Linearity of the factors of a selection -/

section Linear

variable {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

omit [Fintype Y] [DecidableEq Y] [Fintype W] in
/-- The first-factor extension is additive under subtraction. -/
theorem firstOn_sub' (T T' : Matrix (R.Reg × Y) (R.Reg × Y) L.K) :
    firstOn (T - T') W = firstOn T W - firstOn T' W := by
  ext p q
  simp only [firstOn, Matrix.of_apply, Matrix.sub_apply, sub_mul]

omit [Fintype Y] [Fintype W] [DecidableEq W] in
/-- The second-factor action is additive under subtraction. -/
theorem onSecond_sub' (S S' : Matrix (R.Reg × W) (R.Reg × W) L.K) :
    onSecond Y (S - S') = onSecond Y S - onSecond Y S' := by
  ext p q
  simp only [onSecond, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> simp

/-- The passage of a map is additive under subtraction. -/
theorem passOn_sub' (P : RefPassage R.Reg Y L.K) (S S' : Matrix (R.Reg × W) (R.Reg × W) L.K) :
    passOn P (S - S') = passOn P S - passOn P S' := by
  unfold passOn
  rw [onSecond_sub', Matrix.mul_sub, Matrix.sub_mul]

end Linear

/-! ## Maps keeping the selected parts off the summed letters -/

section Maps

variable (laws : R.Laws) (sm : Fin R.letters → Bool)

/-- **A map keeps the selected parts off the summed letters** (Lemma 14.37): the image of its input selected at `p`
vanishes under every selection of its output that differs from `q` at a letter that is not summed. -/
def SelMapS {u v : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (p q : ℕ → ℕ) : Prop :=
  ∀ r : ℕ → ℕ, ¬ AgreeS sm v q r → R.selAt laws v r * (X * R.selAt laws u p) = 0

variable {laws sm}

/-- **A map keeping the selected parts keeps them off the summed letters.** -/
theorem selMapS_of_selMap {u v : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} {p q : ℕ → ℕ}
    (h : R.SelMap laws X p q) : SelMapS laws sm X p q := by
  intro r hr
  have hn : ¬ R.Agree v r q := fun h' => hr (agreeS_of_agree h').symm
  unfold RecordDatum.SelMap at h
  rw [← h, ← Matrix.mul_assoc, R.selAt_mul laws v r q]
  simp [hn]

/-- **On an output word without summed letters, a map keeping the selected parts off them keeps them.** -/
theorem selMap_of_selMapS {u v : List (Fin R.letters)} (hn : ∀ a ∈ v, sm a = false)
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} {p q : ℕ → ℕ}
    (h : SelMapS laws sm X p q) : R.SelMap laws X p q := by
  unfold RecordDatum.SelMap
  have hsplit := sum_selAt_mul laws v (X * R.selAt laws u p)
  by_cases hex : ∃ c : R.SlotChoice v, R.Agree v q c.pos
  · obtain ⟨c₀, hc₀⟩ := hex
    rw [Finset.sum_eq_single c₀ (fun c _ hc => h c.pos fun hq => hc (RecordDatum.SlotChoice.eq_of_agree
        fun k hk => ((agree_of_agreeS hn hq) k hk).symm.trans (hc₀ k hk)))
      (fun h₀ => absurd (Finset.mem_univ c₀) h₀)] at hsplit
    rw [selAt_eq_of_agree laws v hc₀]
    exact hsplit.symm
  · have hz : X * R.selAt laws u p = 0 := by
      rw [hsplit]
      exact Finset.sum_eq_zero fun c _ => h c.pos fun hq => hex ⟨c, agree_of_agreeS hn hq⟩
    rw [hz, Matrix.mul_zero]

/-- **The tensor rule keeps the selected parts off the summed letters** (Lemma 13.27): the input positions of the first
map are moved by the list of the second branch. A selection of the output differing at a letter of the first output
word is killed by the first map, one differing at a letter of the second output word by the second map
(`tensorConj_sel` with the complementary selections). -/
theorem selMapS_tensor {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature u' v')
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g)) (hc : R.ConsistentNode laws (Expr.tensor f g) ℓ)
    {p q p' q' : ℕ → ℕ}
    (hf : SelMapS laws sm (R.unitOf laws f ℓ.2.1) (R.movePos (R.topLabel g ℓ.2.2) u p) q)
    (hg : SelMapS laws sm (R.unitOf laws g ℓ.2.2) p' q') :
    SelMapS laws sm (R.unitOf laws (Expr.tensor f g) ℓ) (R.appendPos u p p') (R.appendPos v q q') := by
  intro r hr
  have hsplit : R.appendPos v r (fun k => r (k + v.length)) = r := appendPos_self v r
  have hsel : R.selAt laws (v ++ v') r = (firstOn (R.selAt laws v r) (WordIdx R.letterDim v') *
      passOn (wordPassage (R.refPassage laws) v) (R.selAt laws v' (fun k => r (k + v.length)))).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim v v'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim v v')) := by
    rw [← R.selAt_append laws v v' r (fun k => r (k + v.length)), hsplit]
  rw [hsel, R.unitOf_tensor laws f g ℓ hc, R.selAt_append laws, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  have hcase : ¬ AgreeS sm v q r ∨ ¬ AgreeS sm v' q' (fun k => r (k + v.length)) := by
    by_cases hA : AgreeS sm v q r
    · refine Or.inr fun hB => hr ?_
      have e := agreeS_appendPos hA hB
      rwa [hsplit] at e
    · exact Or.inl hA
  suffices hz : firstOn (R.selAt laws v r) (WordIdx R.letterDim v') *
      passOn (wordPassage (R.refPassage laws) v) (R.selAt laws v' (fun k => r (k + v.length))) *
      (tensorConj (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (R.termOf laws f ℓ.2.1)
        (R.termOf laws g ℓ.2.2) *
        (firstOn (R.selAt laws u p) (WordIdx R.letterDim u') *
          passOn (wordPassage (R.refPassage laws) u) (R.selAt laws u' p'))) = 0 by
    rw [hz]
    ext i j
    simp
  rcases hcase with hA | hB
  · -- a letter of the first output word: the first map kills the selection
    have hz₁ : R.selAt laws v r * (R.unitOf laws f ℓ.2.1 * R.selAt laws u (R.movePos (R.topLabel g ℓ.2.2) u p)) = 0 :=
      hf r hA
    have key := R.tensorConj_sel laws (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v)
      (R.slotNatural_wordPassage laws u) (h := R.topLabel g ℓ.2.2)
      (Z := R.termOf laws f ℓ.2.1) (X := R.termOf laws g ℓ.2.2)
      (Ts := R.selAt laws u p) (Ths := R.selAt laws u (R.movePos (R.topLabel g ℓ.2.2) u p))
      (Tq := 1 - R.selAt laws v r) (St := R.selAt laws u' p') (Sq := 1)
      (R.selAt_rightLin laws u p) (R.selAt_rightLin laws u _) (R.selAt_slotAction laws _ u p)
      (R.term_rightLin laws f ℓ.2.1) (fun x => R.term_twistedLeft laws g ℓ.2.2 x)
      (fun x => by rw [Matrix.mul_one, Matrix.one_mul])
      (by rw [Matrix.sub_mul, Matrix.one_mul]; erw [hz₁]; rw [sub_zero])
      (by rw [Matrix.one_mul])
    rw [passOn_one, Matrix.mul_one, firstOn_sub', firstOn_one', Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at key
    rw [R.firstOn_passOn_comm _ (R.selAt_rightLin laws v r) (fun x => R.selAt_leftLinear laws v' _ x),
      Matrix.mul_assoc, key, Matrix.mul_zero]
  · -- a letter of the second output word: the second map kills the selection
    have hz₂ : R.selAt laws v' (fun k => r (k + v.length)) * (R.unitOf laws g ℓ.2.2 * R.selAt laws u' p') = 0 :=
      hg _ hB
    have key := R.tensorConj_sel laws (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v)
      (R.slotNatural_wordPassage laws u) (h := R.topLabel g ℓ.2.2)
      (Z := R.termOf laws f ℓ.2.1) (X := R.termOf laws g ℓ.2.2)
      (Ts := R.selAt laws u p) (Ths := R.selAt laws u (R.movePos (R.topLabel g ℓ.2.2) u p))
      (Tq := 1) (St := R.selAt laws u' p') (Sq := 1 - R.selAt laws v' (fun k => r (k + v.length)))
      (R.selAt_rightLin laws u p) (R.selAt_rightLin laws u _) (R.selAt_slotAction laws _ u p)
      (R.term_rightLin laws f ℓ.2.1) (fun x => R.term_twistedLeft laws g ℓ.2.2 x)
      (fun x => by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, R.selAt_leftLinear laws v' _ x])
      (by rw [Matrix.one_mul])
      (by rw [Matrix.sub_mul, Matrix.one_mul]; erw [hz₂]; rw [sub_zero])
    rw [firstOn_one', Matrix.one_mul, passOn_sub', passOn_one, Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at key
    rw [Matrix.mul_assoc, key, Matrix.mul_zero]

end Maps

/-! ## Nodes keeping the selected parts off the summed letters -/

section Nodes

variable (laws : R.Laws) (sm : Fin R.letters → Bool)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)

/-- **A node keeps the selected parts off the summed letters**: at every consistent label and input selected word,
from the input positions to those of its output selected word. -/
def KeepsSelS {u v : List (Fin R.letters)} (e : Expr R.signature u v) : Prop :=
  ∀ (ℓ : Expr.Labels R.Perms R.readerCount e) (su : SelWord R), su.letters = u → R.ConsistentNode laws e ℓ →
    SelMapS laws sm (R.unitOf laws e ℓ) (R.posOf su) (R.posOf (outSel couponOut e ℓ su))

/-- **A node carries the positions off the summed letters**: input selected words agreeing off the summed letters
have output selected words agreeing off the summed letters. -/
def FlowRespS {u v : List (Fin R.letters)} (e : Expr R.signature u v) : Prop :=
  ∀ ℓ : Expr.Labels R.Perms R.readerCount e, R.ConsistentNode laws e ℓ → ∀ su su' : SelWord R, su.letters = u →
    su'.letters = u → AgreeS sm u (R.posOf su) (R.posOf su') →
      AgreeS sm v (R.posOf (outSel couponOut e ℓ su)) (R.posOf (outSel couponOut e ℓ su'))

/-- **A node fixes its output positions off the summed letters** whatever its input selected word. -/
def FlowConstS {u v : List (Fin R.letters)} (e : Expr R.signature u v) : Prop :=
  ∀ ℓ : Expr.Labels R.Perms R.readerCount e, R.ConsistentNode laws e ℓ → ∀ su su' : SelWord R, su.letters = u →
    su'.letters = u → AgreeS sm v (R.posOf (outSel couponOut e ℓ su)) (R.posOf (outSel couponOut e ℓ su'))

/-- **The coupons carrying positions keep the selected parts off the summed letters.** -/
def CouponSelS (carries : Fin R.signature.coupons → Bool) : Prop :=
  ∀ k, carries k = true → ∀ (g : R.Perms) (su : SelWord R), su.letters = R.signature.input k →
    R.ConsistentNode laws (Expr.coupon k) g →
    SelMapS laws sm (R.unitOf laws (Expr.coupon k) g) (R.posOf su) (R.posOf (couponOut k g su))

/-- **Every coupon carries the positions off the summed letters.** -/
def CouponFlowS : Prop :=
  ∀ k (g : R.Perms) (su su' : SelWord R), su.letters = R.signature.input k → su'.letters = R.signature.input k →
    AgreeS sm (R.signature.input k) (R.posOf su) (R.posOf su') →
      AgreeS sm (R.signature.output k) (R.posOf (couponOut k g su)) (R.posOf (couponOut k g su'))

variable {laws sm couponOut}

/-- **A node keeping the selected parts keeps them off the summed letters.** -/
theorem keepsSelS_of_keepsSel {u v : List (Fin R.letters)} {e : Expr R.signature u v}
    (h : KeepsSel laws couponOut e) : KeepsSelS laws sm couponOut e :=
  fun ℓ su hu hc => selMapS_of_selMap (h ℓ su hu hc)

variable (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
  (couponOut k g su).letters = R.signature.output k)

include couponLetters in
/-- **A tensor product of nodes keeping the selected parts off the summed letters keeps them.** -/
theorem keepsSelS_tensor {u v u' v' : List (Fin R.letters)} {f : Expr R.signature u v} {g : Expr R.signature u' v'}
    (hsf : KeepsSelS laws sm couponOut f) (hsg : KeepsSelS laws sm couponOut g) :
    KeepsSelS laws sm couponOut (Expr.tensor f g) := by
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
  have key := selMapS_tensor f g ℓ hc hf hg
  rw [posOf_split su h, posOf_outSel_tensor couponLetters f g ℓ su h]
  exact key

include couponLetters in
/-- **A composite keeps the selected parts off the summed letters** when both nodes do and the second node carries the
positions off the summed letters: the image of the first node splits over the slot assignments of its output that
agree with its output positions off the summed letters, and the second node keeps each of them. -/
theorem keepsSelS_comp {u v w : List (Fin R.letters)} {f : Expr R.signature u v} {g : Expr R.signature v w}
    (hsf : KeepsSelS laws sm couponOut f) (hsg : KeepsSelS laws sm couponOut g) (hfl : FlowRespS laws sm couponOut g) :
    KeepsSelS laws sm couponOut (Expr.comp f g) := by
  intro ℓ su h hc r hr
  have hv := letters_outSel couponLetters f ℓ.2.1 su h
  rw [R.unitOf_comp laws f g ℓ hc, Matrix.mul_assoc (R.unitOf laws g ℓ.2.2),
    sum_selAt_mul laws v (R.unitOf laws f ℓ.2.1 * R.selAt laws u (R.posOf su)), Matrix.mul_sum, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hagr : AgreeS sm v (R.posOf (outSel couponOut f ℓ.2.1 su)) c.pos
  · have hcs := hsg ℓ.2.2 c.toSel (RecordDatum.SlotChoice.letters_toSel c) hc.2.1
    rw [RecordDatum.SlotChoice.posOf_toSel] at hcs
    have hflow := hfl ℓ.2.2 hc.2.1 (outSel couponOut f ℓ.2.1 su) c.toSel hv
      (RecordDatum.SlotChoice.letters_toSel c) (by rw [RecordDatum.SlotChoice.posOf_toSel]; exact hagr)
    have hr' : ¬ AgreeS sm w (R.posOf (outSel couponOut g ℓ.2.2 c.toSel)) r := fun h' => hr (hflow.trans h')
    rw [← Matrix.mul_assoc (R.unitOf laws g ℓ.2.2), ← Matrix.mul_assoc (R.selAt laws w r), hcs r hr',
      Matrix.zero_mul]
  · rw [hsf ℓ.2.1 su h hc.1 c.pos hagr, Matrix.mul_zero, Matrix.mul_zero]

include couponLetters in
/-- **A composite keeps the selected parts off the summed letters, whatever its first node,** when its second node
keeps them and fixes its output positions off the summed letters whatever its input. -/
theorem keepsSelS_comp_const {u v w : List (Fin R.letters)} (f : Expr R.signature u v) {g : Expr R.signature v w}
    (hsg : KeepsSelS laws sm couponOut g) (hconst : FlowConstS laws sm couponOut g) :
    KeepsSelS laws sm couponOut (Expr.comp f g) := by
  intro ℓ su h hc r hr
  have hv := letters_outSel couponLetters f ℓ.2.1 su h
  rw [R.unitOf_comp laws f g ℓ hc, Matrix.mul_assoc (R.unitOf laws g ℓ.2.2),
    sum_selAt_mul laws v (R.unitOf laws f ℓ.2.1 * R.selAt laws u (R.posOf su)), Matrix.mul_sum, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  have hcs := hsg ℓ.2.2 c.toSel (RecordDatum.SlotChoice.letters_toSel c) hc.2.1
  rw [RecordDatum.SlotChoice.posOf_toSel] at hcs
  have hflow := hconst ℓ.2.2 hc.2.1 (outSel couponOut f ℓ.2.1 su) c.toSel hv (RecordDatum.SlotChoice.letters_toSel c)
  have hr' : ¬ AgreeS sm w (R.posOf (outSel couponOut g ℓ.2.2 c.toSel)) r := fun h' => hr (hflow.trans h')
  rw [← Matrix.mul_assoc (R.unitOf laws g ℓ.2.2), ← Matrix.mul_assoc (R.selAt laws w r), hcs r hr', Matrix.zero_mul]

/-! ## The flow of the positions off the summed letters -/

include couponLetters in
/-- **The positions off the summed letters are carried by every node** when every coupon carries them: an identity
and a reader keep or fix them, a composite composes, and a tensor product moves its first input by a list letter by
letter. -/
theorem flowRespS_of_coupons (hk : CouponFlowS sm couponOut) :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), FlowRespS laws sm couponOut e
  | _, _, .coupon k => fun g _ su su' h h' ha => hk k g su su' h h' ha
  | _, _, .id _ => fun _ _ _ _ _ _ ha => ha
  | _, _, .read _ => fun _ _ _ _ _ _ _ => agreeS_refl _ _
  | _, _, .comp f g => fun ℓ hc su su' h h' ha =>
      flowRespS_of_coupons hk g ℓ.2.2 hc.2.1 _ _ (letters_outSel couponLetters f ℓ.2.1 su h)
        (letters_outSel couponLetters f ℓ.2.1 su' h') (flowRespS_of_coupons hk f ℓ.2.1 hc.1 su su' h h' ha)
  | _, _, .tensor (u := u) (u' := u') f g => fun ℓ hc su su' h h' ha => by
      have e₀ : SelWord.letters (su.take u.length) = u := by
        rw [SelWord.letters_take, h, List.take_left' rfl]
      have e₀' : SelWord.letters (su'.take u.length) = u := by
        rw [SelWord.letters_take, h', List.take_left' rfl]
      have e₁ : (SelWord.move (R.topLabel g ℓ.2.2) (su.take u.length)).letters = u := by
        rw [SelWord.letters_move, e₀]
      have e₁' : (SelWord.move (R.topLabel g ℓ.2.2) (su'.take u.length)).letters = u := by
        rw [SelWord.letters_move, e₀']
      have e₂ : SelWord.letters (su.drop u.length) = u' := by
        rw [SelWord.letters_drop, h, List.drop_left' rfl]
      have e₂' : SelWord.letters (su'.drop u.length) = u' := by
        rw [SelWord.letters_drop, h', List.drop_left' rfl]
      rw [posOf_split su h, posOf_split su' h'] at ha
      obtain ⟨ha₁, ha₂⟩ := AgreeS.of_appendPos ha
      rw [posOf_outSel_tensor couponLetters f g ℓ su h, posOf_outSel_tensor couponLetters f g ℓ su' h']
      refine agreeS_appendPos (flowRespS_of_coupons hk f ℓ.2.1 hc.1 _ _ e₁ e₁' ?_)
        (flowRespS_of_coupons hk g ℓ.2.2 hc.2.1 _ _ e₂ e₂' ha₂)
      rw [posOf_move, posOf_move, e₀, e₀']
      exact agreeS_movePos _ ha₁

include couponLetters in
/-- **A reader layer fixes its output positions**: its outputs are the slots of its readers. -/
theorem flowConstS_of_isReads :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.IsReads e → FlowConstS laws sm couponOut e
  | _, _, .coupon _, hr => hr.elim
  | _, _, .comp _ _, hr => hr.elim
  | _, _, .id w, hr => fun _ _ _ _ _ _ => by
      have hw : w = [] := hr
      subst hw
      intro k hk
      exact absurd hk (Nat.not_lt_zero _)
  | _, _, .read _, _ => fun _ _ _ _ _ _ => agreeS_refl _ _
  | _, _, .tensor (u := u) (u' := u') f g, hr => fun ℓ hc su su' h h' => by
      have e₀ : SelWord.letters (su.take u.length) = u := by
        rw [SelWord.letters_take, h, List.take_left' rfl]
      have e₀' : SelWord.letters (su'.take u.length) = u := by
        rw [SelWord.letters_take, h', List.take_left' rfl]
      have e₁ : (SelWord.move (R.topLabel g ℓ.2.2) (su.take u.length)).letters = u := by
        rw [SelWord.letters_move, e₀]
      have e₁' : (SelWord.move (R.topLabel g ℓ.2.2) (su'.take u.length)).letters = u := by
        rw [SelWord.letters_move, e₀']
      have e₂ : SelWord.letters (su.drop u.length) = u' := by
        rw [SelWord.letters_drop, h, List.drop_left' rfl]
      have e₂' : SelWord.letters (su'.drop u.length) = u' := by
        rw [SelWord.letters_drop, h', List.drop_left' rfl]
      rw [posOf_outSel_tensor couponLetters f g ℓ su h, posOf_outSel_tensor couponLetters f g ℓ su' h']
      exact agreeS_appendPos (flowConstS_of_isReads f hr.1 ℓ.2.1 hc.1 _ _ e₁ e₁')
        (flowConstS_of_isReads g hr.2 ℓ.2.2 hc.2.1 _ _ e₂ e₂')

/-- **The identity of a word of summed letters fixes its output positions off them.** -/
theorem flowConstS_id_summed {w : List (Fin R.letters)} (hs : ∀ a ∈ w, sm a = true) :
    FlowConstS laws sm couponOut (Expr.id (S := R.signature) w) :=
  fun _ _ _ _ _ _ => agreeS_of_summed hs _ _

include couponLetters in
/-- **A tensor product of nodes fixing their output positions off the summed letters fixes them.** -/
theorem flowConstS_tensor {u v u' v' : List (Fin R.letters)} {f : Expr R.signature u v} {g : Expr R.signature u' v'}
    (hf : FlowConstS laws sm couponOut f) (hg : FlowConstS laws sm couponOut g) :
    FlowConstS laws sm couponOut (Expr.tensor f g) := fun ℓ hc su su' h h' => by
  have e₀ : SelWord.letters (su.take u.length) = u := by
    rw [SelWord.letters_take, h, List.take_left' rfl]
  have e₀' : SelWord.letters (su'.take u.length) = u := by
    rw [SelWord.letters_take, h', List.take_left' rfl]
  have e₁ : (SelWord.move (R.topLabel g ℓ.2.2) (su.take u.length)).letters = u := by
    rw [SelWord.letters_move, e₀]
  have e₁' : (SelWord.move (R.topLabel g ℓ.2.2) (su'.take u.length)).letters = u := by
    rw [SelWord.letters_move, e₀']
  have e₂ : SelWord.letters (su.drop u.length) = u' := by
    rw [SelWord.letters_drop, h, List.drop_left' rfl]
  have e₂' : SelWord.letters (su'.drop u.length) = u' := by
    rw [SelWord.letters_drop, h', List.drop_left' rfl]
  rw [posOf_outSel_tensor couponLetters f g ℓ su h, posOf_outSel_tensor couponLetters f g ℓ su' h']
  exact agreeS_appendPos (hf ℓ.2.1 hc.1 _ _ e₁ e₁') (hg ℓ.2.2 hc.2.1 _ _ e₂ e₂')

include couponLetters in
/-- **A composite followed by readers on two outer words beside the identity of summed letters keeps the selected
parts off the summed letters, whatever its first node** (Lemma 14.37): the readers absorb the selections of
their outputs, and the middle word is summed. This is the read gate of a strip on a port of summed letters. -/
theorem keepsSelS_comp_gateReads {u u₁ v₁ u₂ u₃ v₃ : List (Fin R.letters)}
    (f : Expr R.signature u (u₁ ++ (u₂ ++ u₃))) {g₁ : Expr R.signature u₁ v₁} {g₃ : Expr R.signature u₃ v₃}
    (h₁ : Expr.IsReads g₁) (h₃ : Expr.IsReads g₃) (hs : ∀ a ∈ u₂, sm a = true) :
    KeepsSelS laws sm couponOut (Expr.comp f (Expr.tensor g₁ (Expr.tensor (Expr.id u₂) g₃))) := by
  have k₁ : KeepsSel laws couponOut g₁ := fun ℓ su hu hc => selAll_reads couponLetters g₁ h₁ ℓ hc su hu _
  have k₃ : KeepsSel laws couponOut g₃ := fun ℓ su hu hc => selAll_reads couponLetters g₃ h₃ ℓ hc su hu _
  refine keepsSelS_comp_const couponLetters f (keepsSelS_of_keepsSel
    (keepsSel_tensor couponLetters k₁ (keepsSel_tensor couponLetters (keepsSel_id u₂) k₃))) ?_
  exact flowConstS_tensor couponLetters (flowConstS_of_isReads couponLetters g₁ h₁)
    (flowConstS_tensor couponLetters (flowConstS_id_summed hs) (flowConstS_of_isReads couponLetters g₃ h₃))

include couponLetters in
/-- **An expression whose coupons carry positions or are occurrences read at their output keeps the selected parts
off the summed letters** (Lemmas 14.34 and 14.37), when the coupons carrying positions keep them off the summed letters
and every coupon carries the positions off the summed letters. -/
theorem keepsSelS_of_selNodes {carries : Fin R.signature.coupons → Bool}
    (couponSel : CouponSelS laws sm couponOut carries) (hk : CouponFlowS sm couponOut) :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.SelNodes carries e →
      KeepsSelS laws sm couponOut e
  | _, _, .coupon k, hs => fun g su h hc => couponSel k hs g su h hc
  | _, _, .id w, _ => keepsSelS_of_keepsSel (keepsSel_id w)
  | _, _, .read a, _ => keepsSelS_of_keepsSel fun ℓ su _ hc => by
      rw [R.unitOf_read laws a ℓ hc]
      exact R.selMap_wordReader laws a ℓ.2 _ _ (by simp [outSel, RecordDatum.posOf])
  | _, _, .comp f g, hs => by
      rcases hs with ⟨_, hr⟩ | ⟨hf, hg⟩
      · exact keepsSelS_of_keepsSel (keepsSel_comp_reads couponLetters f g hr)
      · exact keepsSelS_comp couponLetters (keepsSelS_of_selNodes couponSel hk f hf)
          (keepsSelS_of_selNodes couponSel hk g hg) (flowRespS_of_coupons couponLetters hk g)
  | _, _, .tensor f g, hs => keepsSelS_tensor couponLetters (keepsSelS_of_selNodes couponSel hk f hs.1)
      (keepsSelS_of_selNodes couponSel hk g hs.2)

end Nodes

end SymPlGH.Evaluation.Odd.Record
