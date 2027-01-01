module

public import SymPlGH.Evaluation.Odd.Record.LoopTransport

/-!
# The labels of the loops: codes, masks and the forced lists

Section 13 (all anchors of a test are read in its single output frame at `p_κ` after loop transport; the anchors of
the enclosed test cross the loops by the passages of the codes, which keep the frame positions), Sections 12 and 14
(the labels of an expression printed in one alphabet, `Expr.encode`), Lemma 15.23 (masked edges reversed).

For the nested loops of a word `W` around a closed expression `D` (`LoopCaps.loopS`, `LoopCaps.loopU`):

* `LoopCaps.encode_loopS`, `LoopCaps.encode_loopU`: the code of the labels of the loops is the code of the list `1` at
  the `6 |W|` nodes before `D`, the code of the labels of `D`, and after it, letter by letter from the innermost, the
  codes `1`, the reader slot and `1` (`LoopCaps.loopSuffixS`), or `1, 1` for the unselected loops;
  `LoopCaps.arity_loopS`, `LoopCaps.arity_loopU`: `arity D + 9 |W|` and `arity D + 8 |W|` coordinates;
* `LoopCaps.codeTuple_loopS_posE`, `LoopCaps.codeTuple_loopS_posR`, `LoopCaps.codeTuple_loopS_const` and the same for
  `loopU`: coordinatewise, the code of the coordinate `j` of `D` sits at `posE W j = 6 |W| + j`, the reader slot of
  the `i`-th letter at `posR W D i = 6 |W| + arity D + 3 i + 1`, and the code of the list `1` everywhere else;
* `LoopCaps.twInvAt_loopS`, `LoopCaps.twInvAt_loopU`: reversing the masked edges of the loops with the mask of `D` on
  its coordinates (`loopM`) reverses those of `D` at the inner lift and keeps the lists `1` of the loops;
* `LoopCaps.forced_loopS`, `LoopCaps.forced_loopU`: **the lists of the loops are forced**: a labelling of the loops
  with the list `1` at its root and a nonzero value is the labelling of `D` with the lists `1` of the loops and some
  reader slots, the list at the root of `D` being `1` and its value nonzero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-! ## Masks -/

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {G : Type} [Group G] {readers : Fin n → ℕ}

/-- **Reversing the masked edges reads the mask only at the coordinates of the expression.** -/
theorem twInvAt_congr_mask (σ : Fin n → H) (act : H → G → G) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (m m' : ℕ → Bool), (∀ j < arity e, m j = m' j) →
      ∀ ℓ : Labels G readers e, twInvAt σ act ρ e m ℓ = twInvAt σ act ρ e m' ℓ
  | _, _, _, coupon _, m, m', h, g => by
      simp only [twInvAt, h 0 (by simp [arity])]
  | _, _, _, id _, m, m', h, g => by
      simp only [twInvAt, h 0 (by simp [arity])]
  | _, _, _, read _, m, m', h, ℓ => by
      simp only [twInvAt, h 0 (by simp [arity])]
  | ρ, _, _, comp f g, m, m', h, ℓ => by
      change (twInvIf _ (m 0) ℓ.1, twInvAt σ act ρ f (fun j => m (1 + j)) ℓ.2.1,
        twInvAt σ act ρ g (fun j => m (1 + arity f + j)) ℓ.2.2) =
        (twInvIf _ (m' 0) ℓ.1, twInvAt σ act ρ f (fun j => m' (1 + j)) ℓ.2.1,
          twInvAt σ act ρ g (fun j => m' (1 + arity f + j)) ℓ.2.2)
      rw [h 0 (by simp [arity]), twInvAt_congr_mask σ act ρ f _ _ (fun j hj => h _ (by simp [arity]; omega)),
        twInvAt_congr_mask σ act ρ g _ _ (fun j hj => h _ (by simp [arity]; omega))]
  | ρ, _, _, tensor (v' := v') f g, m, m', h, ℓ => by
      change (twInvIf _ (m 0) ℓ.1, twInvAt σ act (leftLift σ v' ρ) f (fun j => m (1 + j)) ℓ.2.1,
        twInvAt σ act ρ g (fun j => m (1 + arity f + j)) ℓ.2.2) =
        (twInvIf _ (m' 0) ℓ.1, twInvAt σ act (leftLift σ v' ρ) f (fun j => m' (1 + j)) ℓ.2.1,
          twInvAt σ act ρ g (fun j => m' (1 + arity f + j)) ℓ.2.2)
      rw [h 0 (by simp [arity]), twInvAt_congr_mask σ act _ f _ _ (fun j hj => h _ (by simp [arity]; omega)),
        twInvAt_congr_mask σ act ρ g _ _ (fun j hj => h _ (by simp [arity]; omega))]

end Expr

/-- The mask of the nested loops of a word with one more letter inside is the mask of the loops of the rest around the
loop of that letter. -/
theorem loopM_cons {n : ℕ} {S : CouponSignature n} (a : Fin n) (W : List (Fin n)) (D D' : Expr S [] [])
    (hD' : Expr.arity D + 6 ≤ Expr.arity D') (m : ℕ → Bool) :
    loopM (a :: W) D m = loopM W D' (loopM [a] D m) := by
  funext k
  simp only [loopM, List.length_cons, List.length_nil]
  by_cases h1 : 6 * W.length ≤ k ∧ k < 6 * W.length + Expr.arity D'
  · rw [ite_eq_left h1]
    by_cases h2 : 6 * (W.length + 1) ≤ k ∧ k < 6 * (W.length + 1) + Expr.arity D
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
      congr 1
    · rw [ite_eq_right h2, ite_eq_right (by omega)]
  · rw [ite_eq_right h1, ite_eq_right (by omega)]

/-- The mask of the loops is not set at the nodes of the loops. -/
theorem loopM_false {n : ℕ} {S : CouponSignature n} {W : List (Fin n)} {D : Expr S [] []} {m : ℕ → Bool} {k : ℕ}
    (h : k < 6 * W.length ∨ 6 * W.length + Expr.arity D ≤ k) : loopM W D m k = false := by
  unfold loopM
  rw [ite_eq_right (by omega)]

/-- The loop mask of one letter is off outside the labels of the inner closed expression. -/
theorem loopM_single_false {n : ℕ} {S : CouponSignature n} {a : Fin n} {D : Expr S [] []} {m : ℕ → Bool} {k : ℕ}
    (h : k < 6 ∨ 6 + Expr.arity D ≤ k) : loopM [a] D m k = false :=
  loopM_false (by simp only [List.length_singleton]; omega)

/-! ## The arities, codes and masks of the loops -/

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}

/-- The encoding of a cast coupon labelled by `g` is the single code of `g`. -/
theorem encode_couponCast (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) (k : Fin S.coupons) {u v : List (Fin n)}
    (hu : S.input k = u) (hv : S.output k = v) (g : G) :
    encode code hr (couponCast k hu hv) (couponCastLabel (readers := readers) k hu hv g) = [code g] := by
  subst hu hv
  rfl

end Expr

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}

/-- The selected loop of one letter around `D` has nine more labels than `D`. -/
theorem arity_loop1S (a : Fin n) (D : Expr S [] []) : Expr.arity (K.loop1S a D) = Expr.arity D + 9 := by
  unfold loop1S cupE capE
  simp only [Expr.arity, Expr.arity_couponCast]
  omega

/-- The unselected loop of one letter around `D` has eight more labels than `D`. -/
theorem arity_loop1U (a : Fin n) (D : Expr S [] []) : Expr.arity (K.loop1U a D) = Expr.arity D + 8 := by
  unfold loop1U cupE capE
  simp only [Expr.arity, Expr.arity_couponCast]
  omega

/-- **The number of labels of the nested selected loops**: `arity D + 9 |W|`. -/
theorem arity_loopS : ∀ (W : List (Fin n)) (D : Expr S [] []),
    Expr.arity (K.loopS W D) = Expr.arity D + 9 * W.length
  | [], _ => rfl
  | a :: W, D => by
      change Expr.arity (K.loopS W (K.loop1S a D)) = _
      rw [arity_loopS W, K.arity_loop1S, List.length_cons]
      ring

/-- **The number of labels of the nested unselected loops**: `arity D + 8 |W|`. -/
theorem arity_loopU : ∀ (W : List (Fin n)) (D : Expr S [] []),
    Expr.arity (K.loopU W D) = Expr.arity D + 8 * W.length
  | [], _ => rfl
  | a :: W, D => by
      change Expr.arity (K.loopU W (K.loop1U a D)) = _
      rw [arity_loopU W, K.arity_loop1U, List.length_cons]
      ring

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- The encoding of the selected loop of one letter: six identity codes, the encoding of `D`, then the identity code,
the code of the reader slot `j` and the identity code. -/
theorem encode_loop1S (a : Fin n) (D : Expr S [] []) (j : Fin (readers a)) (ℓ : Expr.Labels R.Perms readers D) :
    Expr.encode code hr (K.loop1S a D) (K.loop1LS a j ℓ) =
      List.replicate 6 (code 1) ++ Expr.encode code hr D ℓ ++ [code 1, Expr.readerLetter hr j, code 1] := by
  unfold loop1S loop1LS cupE capE
  simp only [Expr.encode, Expr.encode_couponCast]
  simp [List.replicate_succ]

/-- The encoding of the unselected loop of one letter: six identity codes, the encoding of `D`, then two identity
codes. -/
theorem encode_loop1U (a : Fin n) (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D) :
    Expr.encode code hr (K.loop1U a D) (K.loop1LU a ℓ) =
      List.replicate 6 (code 1) ++ Expr.encode code hr D ℓ ++ [code 1, code 1] := by
  unfold loop1U loop1LU cupE capE
  simp only [Expr.encode, Expr.encode_couponCast]
  simp [List.replicate_succ]

variable (T) in
/-- **The codes after `D` in the nested selected loops**: for every letter from the innermost, the codes of the list
`1`, of its reader slot and of the list `1`. -/
def loopSuffixS (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) :
    ∀ (W : List (Fin n)) (l : H), ((i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))) →
      List (Fin d)
  | [], _, _ => []
  | a :: W, l, pos => [code 1, Expr.readerLetter hr (Fin.cast (hreaders l a) (T.posHead pos)), code 1] ++
      loopSuffixS hreaders W (T.σ a * l) (T.posTail pos)

/-- **The code of the labels of the nested selected loops**: the list `1` at the `6 |W|` nodes before `D`, the code of
the labels of `D`, then the codes `loopSuffixS`. -/
theorem encode_loopS : ∀ (W : List (Fin n)) (l : H)
    (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))) (D : Expr S [] [])
    (ℓ : Expr.Labels R.Perms readers D),
    Expr.encode code hr (K.loopS W D) (K.loopLS hreaders W l pos ℓ) =
      List.replicate (6 * W.length) (code 1) ++ Expr.encode code hr D ℓ ++ loopSuffixS T code hr hreaders W l pos
  | [], _, _, _, _ => by simp [loopSuffixS, loopS, loopLS]
  | a :: W, l, pos, D, ℓ => by
      change Expr.encode code hr (K.loopS W (K.loop1S a D))
        (K.loopLS hreaders W (T.σ a * l) (T.posTail pos) (K.loop1LS a (Fin.cast (hreaders l a) (T.posHead pos)) ℓ)) = _
      rw [encode_loopS W, K.encode_loop1S]
      simp only [loopSuffixS, List.length_cons, Nat.mul_succ, List.replicate_add, List.append_assoc]

/-- **The code of the labels of the nested unselected loops**: the list `1` at every node of the loops. -/
theorem encode_loopU : ∀ (W : List (Fin n)) (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D),
    Expr.encode code hr (K.loopU W D) (K.loopLU W ℓ) =
      List.replicate (6 * W.length) (code 1) ++ Expr.encode code hr D ℓ ++ List.replicate (2 * W.length) (code 1)
  | [], _, _ => by simp [loopU, loopLU]
  | a :: W, D, ℓ => by
      change Expr.encode code hr (K.loopU W (K.loop1U a D)) (K.loopLU W (K.loop1LU a ℓ)) = _
      rw [encode_loopU W, K.encode_loop1U, List.length_cons,
        show 6 * (W.length + 1) = 6 * W.length + 6 by ring, show 2 * (W.length + 1) = 2 + 2 * W.length by ring,
        List.replicate_add, List.replicate_add, show [code 1, code 1] = List.replicate 2 (code 1) from rfl]
      simp only [List.append_assoc]

/-- The coordinate of the nested loops of a word `W` at the coordinate `j` of the enclosed expression. -/
def posE (W : List (Fin n)) (j : ℕ) : ℕ := 6 * W.length + j

/-- The coordinate of the reader slot of the `i`-th letter of `W`, from the innermost, in the nested selected loops
of `W` around `D`. -/
def posR (W : List (Fin n)) (D : Expr S [] []) (i : ℕ) : ℕ := 6 * W.length + Expr.arity D + 3 * i + 1

/-- The codes after `D` in the nested selected loops are three for every letter. -/
theorem length_loopSuffixS : ∀ (W : List (Fin n)) (l : H)
    (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))),
    (loopSuffixS T code hr hreaders W l pos).length = 3 * W.length
  | [], _, _ => rfl
  | a :: W, l, pos => by
      simp only [loopSuffixS, List.length_append, List.length_cons, List.length_nil,
        length_loopSuffixS W (T.σ a * l)]
      ring

/-- The code at `3 i + 1` after `D` in the nested selected loops is the reader slot of the `i`-th letter. -/
theorem getElem_loopSuffixS_reader : ∀ (W : List (Fin n)) (l : H)
    (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i)))
    (i : Fin (T.word W l).length) (m : ℕ) (h : m < (loopSuffixS T code hr hreaders W l pos).length),
    m = 3 * i.val + 1 → ((loopSuffixS T code hr hreaders W l pos)[m]'h).val = (pos i).val
  | [], _, _, i, _, _, _ => i.elim0
  | a :: W, l, pos, ⟨0, h0⟩, m, h, hm => by
      subst hm
      simp only [loopSuffixS]
      rfl
  | a :: W, l, pos, ⟨i + 1, hi⟩, m, h, hm => by
      have hw := T.length_word (a :: W) l
      have hw' := T.length_word W (T.σ a * l)
      simp only [List.length_cons] at hw
      have hi' : i < (T.word W (T.σ a * l)).length := by omega
      have h' : m - 3 < (loopSuffixS T code hr hreaders W (T.σ a * l) (T.posTail pos)).length := by
        rw [length_loopSuffixS]
        omega
      have hm' : m = 3 * (i + 1) + 1 := hm
      have e := getElem_loopSuffixS_reader W (T.σ a * l) (T.posTail pos) ⟨i, hi'⟩ (m - 3) h'
        (show m - 3 = 3 * i + 1 by omega)
      simp only [loopSuffixS]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
      exact e

/-- The other codes after `D` in the nested selected loops are the code of the list `1`. -/
theorem getElem_loopSuffixS_const : ∀ (W : List (Fin n)) (l : H)
    (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i)))
    (m : ℕ) (h : m < (loopSuffixS T code hr hreaders W l pos).length), m % 3 ≠ 1 →
    (loopSuffixS T code hr hreaders W l pos)[m]'h = code 1
  | [], _, _, m, h, _ => by simp [loopSuffixS] at h
  | a :: W, l, pos, m, h, hm => by
      simp only [loopSuffixS]
      by_cases hm3 : m < 3
      · rw [List.getElem_append_left (by simpa using hm3)]
        interval_cases m
        · rfl
        · simp at hm
        · rfl
      · push Not at hm3
        rw [List.getElem_append_right (by simpa using hm3)]
        simp only [List.length_cons, List.length_nil]
        exact getElem_loopSuffixS_const W (T.σ a * l) (T.posTail pos) (m - 3) _ (by omega)

/-- **The labels of `D` in the nested selected loops**: the coordinate `posE W j` of the loops carries the code of the
coordinate `j` of `D`. -/
theorem codeTuple_loopS_posE (W : List (Fin n)) (l : H)
    (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))) (D : Expr S [] [])
    (ℓ : Expr.Labels R.Perms readers D) (j : Fin (Expr.arity D)) :
    Expr.codeTuple code hr (K.loopS W D) (K.loopLS hreaders W l pos ℓ)
        ⟨posE W j, by rw [K.arity_loopS]; unfold posE; omega⟩ =
      Expr.codeTuple code hr D ℓ j := by
  simp only [Expr.codeTuple, List.get_eq_getElem, K.encode_loopS code hr W l pos D ℓ, posE]
  rw [List.getElem_append_left (by simp [Expr.length_encode code hr D ℓ])]
  rw [List.getElem_append_right (by simp)]
  simp

/-- **The reader slots in the nested selected loops**: the coordinate `posR W D i` of the loops carries the reader slot
of the `i`-th letter of `W`. -/
theorem codeTuple_loopS_posR (W : List (Fin n)) (l : H)
    (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))) (D : Expr S [] [])
    (ℓ : Expr.Labels R.Perms readers D) (i : Fin (T.word W l).length) :
    (Expr.codeTuple code hr (K.loopS W D) (K.loopLS hreaders W l pos ℓ)
        ⟨posR W D i, by
          have := i.isLt; have := T.length_word W l; have := K.arity_loopS W D; unfold posR; omega⟩).val =
      (pos i).val := by
  have hi := i.isLt
  have hw := T.length_word W l
  have hlen : (List.replicate (6 * W.length) (code 1) ++ Expr.encode code hr D ℓ).length =
      6 * W.length + Expr.arity D := by
    simp only [List.length_append, List.length_replicate, Expr.length_encode code hr D ℓ]
  simp only [Expr.codeTuple, List.get_eq_getElem, K.encode_loopS code hr W l pos D ℓ, posR]
  rw [List.getElem_append_right (by rw [hlen]; omega)]
  exact getElem_loopSuffixS_reader code hr W l pos i _ _ (by rw [hlen]; omega)

/-- **The labels of `D` in the nested unselected loops** sit at the coordinates `posE W j`. -/
theorem codeTuple_loopU_posE (W : List (Fin n)) (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D)
    (j : Fin (Expr.arity D)) :
    Expr.codeTuple code hr (K.loopU W D) (K.loopLU W ℓ) ⟨posE W j, by rw [K.arity_loopU]; unfold posE; omega⟩ =
      Expr.codeTuple code hr D ℓ j := by
  simp only [Expr.codeTuple, List.get_eq_getElem, K.encode_loopU code hr W D ℓ, posE]
  rw [List.getElem_append_left (by simp [Expr.length_encode code hr D ℓ])]
  rw [List.getElem_append_right (by simp)]
  simp

/-- **Reversing the masked edges of the loop of a selected letter** with the mask of `D` on its coordinates reverses
those of `D` at the inner lift and keeps the lists of the loop. -/
theorem twInvAt_loop1S (ρ : H) (a : Fin n) (D : Expr S [] []) (m : ℕ → Bool) (j : Fin (readers a))
    (ℓ : Expr.Labels R.Perms readers D) :
    Expr.twInvAt T.σ act ρ (K.loop1S a D) (loopM [a] D m) (K.loop1LS a j ℓ) =
      K.loop1LS a j (Expr.twInvAt T.σ act (leftLift T.σ [a] ρ) D m ℓ) := by
  unfold loop1S loop1LS cupE capE
  simp only [Expr.twInvAt, T.twInvAt_couponCast, Expr.arity_couponCast, Expr.arity]
  rw [Expr.twInvAt_congr_mask T.σ act _ D _ m (fun j hj => by
    simp only [loopM, List.length_singleton, mul_one]
    rw [ite_eq_left (by omega)]
    congr 1
    omega)]
  simp (disch := omega) only [loopM_single_false, Expr.twInvIf, Bool.false_eq_true, ite_false]

/-- **Reversing the masked edges of the loop of an unselected letter.** -/
theorem twInvAt_loop1U (ρ : H) (a : Fin n) (D : Expr S [] []) (m : ℕ → Bool) (ℓ : Expr.Labels R.Perms readers D) :
    Expr.twInvAt T.σ act ρ (K.loop1U a D) (loopM [a] D m) (K.loop1LU a ℓ) =
      K.loop1LU a (Expr.twInvAt T.σ act (leftLift T.σ [a] ρ) D m ℓ) := by
  unfold loop1U loop1LU cupE capE
  simp only [Expr.twInvAt, T.twInvAt_couponCast, Expr.arity_couponCast, Expr.arity]
  rw [Expr.twInvAt_congr_mask T.σ act _ D _ m (fun j hj => by
    simp only [loopM, List.length_singleton, mul_one]
    rw [ite_eq_left (by omega)]
    congr 1
    omega)]
  simp (disch := omega) only [loopM_single_false, Expr.twInvIf, Bool.false_eq_true, ite_false]

/-- **Reversing the masked edges of the nested selected loops** with the mask of `D` on its coordinates (`loopM`)
reverses those of `D` at the inner lift and keeps the lists `1` and the reader slots of the loops. -/
theorem twInvAt_loopS : ∀ (W : List (Fin n)) (l : H)
    (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))) (ρ : H) (D : Expr S [] [])
    (m : ℕ → Bool) (ℓ : Expr.Labels R.Perms readers D),
    Expr.twInvAt T.σ act ρ (K.loopS W D) (loopM W D m) (K.loopLS hreaders W l pos ℓ) =
      K.loopLS hreaders W l pos (Expr.twInvAt T.σ act (leftLift T.σ W ρ) D m ℓ)
  | [], _, _, ρ, D, m, ℓ => by
      change Expr.twInvAt T.σ act ρ D (loopM [] D m) ℓ = Expr.twInvAt T.σ act (leftLift T.σ [] ρ) D m ℓ
      rw [leftLift_nil]
      refine Expr.twInvAt_congr_mask T.σ act ρ D (loopM [] D m) m ?_ ℓ
      intro j hj
      simp only [loopM, List.length_nil, mul_zero, zero_add, Nat.sub_zero, zero_le, true_and]
      rw [ite_eq_left hj]
  | a :: W, l, pos, ρ, D, m, ℓ => by
      change Expr.twInvAt T.σ act ρ (K.loopS W (K.loop1S a D)) (loopM (a :: W) D m)
          (K.loopLS hreaders W (T.σ a * l) (T.posTail pos) (K.loop1LS a (Fin.cast (hreaders l a) (T.posHead pos)) ℓ)) =
        K.loopLS hreaders W (T.σ a * l) (T.posTail pos)
          (K.loop1LS a (Fin.cast (hreaders l a) (T.posHead pos)) (Expr.twInvAt T.σ act (leftLift T.σ (a :: W) ρ) D m ℓ))
      rw [loopM_cons a W D (K.loop1S a D) (by rw [K.arity_loop1S]; omega) m, twInvAt_loopS W, K.twInvAt_loop1S,
        ← leftLift_append]
      rfl

/-- **Reversing the masked edges of the nested unselected loops.** -/
theorem twInvAt_loopU : ∀ (W : List (Fin n)) (ρ : H) (D : Expr S [] []) (m : ℕ → Bool)
    (ℓ : Expr.Labels R.Perms readers D),
    Expr.twInvAt T.σ act ρ (K.loopU W D) (loopM W D m) (K.loopLU W ℓ) =
      K.loopLU W (Expr.twInvAt T.σ act (leftLift T.σ W ρ) D m ℓ)
  | [], ρ, D, m, ℓ => by
      change Expr.twInvAt T.σ act ρ D (loopM [] D m) ℓ = Expr.twInvAt T.σ act (leftLift T.σ [] ρ) D m ℓ
      rw [leftLift_nil]
      refine Expr.twInvAt_congr_mask T.σ act ρ D (loopM [] D m) m ?_ ℓ
      intro j hj
      simp only [loopM, List.length_nil, mul_zero, zero_add, Nat.sub_zero, zero_le, true_and]
      rw [ite_eq_left hj]
  | a :: W, ρ, D, m, ℓ => by
      change Expr.twInvAt T.σ act ρ (K.loopU W (K.loop1U a D)) (loopM (a :: W) D m) (K.loopLU W (K.loop1LU a ℓ)) =
        K.loopLU W (K.loop1LU a (Expr.twInvAt T.σ act (leftLift T.σ (a :: W) ρ) D m ℓ))
      rw [loopM_cons a W D (K.loop1U a D) (by rw [K.arity_loop1U]; omega) m, twInvAt_loopU W, K.twInvAt_loop1U,
        ← leftLift_append]
      rfl

/-! ### The forced lists of the loops -/

omit K in
/-- If `X Y Z` is nonzero then `Y` is nonzero. -/
theorem mid_ne_zero_of_mul {α β γ δ : Type} [Fintype β] [Fintype γ] (X : Matrix α β L.K) (Y : Matrix β γ L.K)
    (Z : Matrix γ δ L.K) (h : X * Y * Z ≠ 0) : Y ≠ 0 := fun h0 => h (by rw [h0, Matrix.mul_zero, Matrix.zero_mul])

omit K in
/-- Every labelling of a cast coupon is the cast label of some permutation. -/
theorem exists_couponCastLabel (k : Fin S.coupons) {u v : List (Fin n)} (hu : S.input k = u) (hv : S.output k = v)
    (x : Expr.Labels R.Perms readers (Expr.couponCast k hu hv)) :
    ∃ g : R.Perms, x = Expr.couponCastLabel k hu hv g := by
  subst hu hv
  exact ⟨x, rfl⟩

/-- The genuine cup of the pair word at any list: zero off the list `1`. -/
theorem unitL_cupE_ite (hA : TwistLaws R A act) (ρ : H) (a : Fin n) (g : R.Perms) :
    T.unitL laws mat A readers hreaders ρ (Expr.couponCast (K.cup a) (K.cup_input a) (K.cup_output a))
        (Expr.couponCastLabel (K.cup a) (K.cup_input a) (K.cup_output a) g) =
      if 1 = g then conjugate (RefPassage.trivial R.Reg L.K) (wordPassageAt T.σ (T.passage laws) [K.dual a, a] ρ)
        (pairCup (L := L) T.dim (K.dual a) a) else 0 := by
  rw [T.unitL_couponCast ρ (K.cup a) (K.cup_input a) (K.cup_output a) g _ (K.cup_mat a)]
  have hN := twistedBy_cast (K.cup_input a) (K.cup_output a) (K.cup_mat a) ρ (K.cup_natural a ρ)
  rw [K.nodeTwist_cup a ρ, hA.one] at hN ⊢
  have hN' : R.TwistedBy laws (R.slotAction 1 * 1)
      (conjugate (wordPassageAt T.σ (T.passage laws) [] (leftLift T.σ [] ρ))
        (wordPassageAt T.σ (T.passage laws) [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
        (pairCup (L := L) T.dim (K.dual a) a)) := by
    rw [laws.slotAction_one, Matrix.one_mul]
    exact hN
  rw [RecordDatum.twPart_of_twistedBy laws (by rw [R.adj_one_reg, Matrix.mul_one]) hN', K.leftLift_pair a ρ]
  rfl

/-- The genuine cap of the pair word at any list: zero off the list `1`. -/
theorem unitL_capE_ite (hA : TwistLaws R A act) (ρ : H) (a : Fin n) (g : R.Perms) :
    T.unitL laws mat A readers hreaders ρ (Expr.couponCast (K.cap a) (K.cap_input a) (K.cap_output a))
        (Expr.couponCastLabel (K.cap a) (K.cap_input a) (K.cap_output a) g) =
      if 1 = g then conjugate (wordPassageAt T.σ (T.passage laws) [K.dual a, a] ρ) (RefPassage.trivial R.Reg L.K)
        (pairCap (L := L) T.dim (K.dual a) a) else 0 := by
  rw [T.unitL_couponCast ρ (K.cap a) (K.cap_input a) (K.cap_output a) g _ (K.cap_mat a)]
  have hN := twistedBy_cast (K.cap_input a) (K.cap_output a) (K.cap_mat a) ρ (K.cap_natural a ρ)
  rw [K.nodeTwist_cap a ρ, hA.one] at hN ⊢
  have hN' : R.TwistedBy laws (R.slotAction 1 * 1)
      (conjugate (wordPassageAt T.σ (T.passage laws) [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
        (wordPassageAt T.σ (T.passage laws) [] (leftLift T.σ [] ρ)) (pairCap (L := L) T.dim (K.dual a) a)) := by
    rw [laws.slotAction_one, Matrix.one_mul]
    exact hN
  rw [RecordDatum.twPart_of_twistedBy laws (by rw [R.adj_one_reg, Matrix.mul_one]) hN', K.leftLift_pair a ρ]
  rfl

/-- **The lists of the loop of a letter around a map of its strand are forced**: a labelling with the list `1` at its
root and a nonzero value has the list `1` at every node of the loop, and the list `1` at the root of the map, whose
value is nonzero. -/
theorem forced_loopMid (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    (Mid : Expr S [a] [a]) (ℓ' : Expr.Labels R.Perms readers (K.loopMid a Mid))
    (h : T.unitL laws mat A readers hreaders ρ (K.loopMid a Mid) ℓ' ≠ 0)
    (htop : Expr.top (K.loopMid a Mid) ℓ' = 1) :
    ∃ ℓ : Expr.Labels R.Perms readers Mid, ℓ' = K.loopMidL a ℓ ∧ Expr.top Mid ℓ = 1 ∧
      T.unitL laws mat A readers hreaders ρ Mid ℓ ≠ 0 := by
  obtain ⟨k₁, xcup, k₂, ⟨k₃, gid, ℓ⟩, xcap⟩ := ℓ'
  obtain ⟨g, rfl⟩ := exists_couponCastLabel (K.cup a) (K.cup_input a) (K.cup_output a) xcup
  obtain ⟨gc, rfl⟩ := exists_couponCastLabel (K.cap a) (K.cap_input a) (K.cap_output a) xcap
  change k₁ = 1 at htop
  subst htop
  unfold loopMid cupE capE at h
  rw [T.unitL_comp_ite hA ρ _ _ 1 _ _, T.unitL_comp_ite hA ρ _ _ k₂ _ _, T.unitL_tensor_ite hA hT ρ _ _ k₃ gid ℓ,
    K.unitL_cupE_ite hA ρ a g, K.unitL_capE_ite hA ρ a gc] at h
  simp only [top_comp, top_tensor, top_id, Expr.top_couponCastLabel, nodeTwist_self, RecordDatum.one_act laws hA]
    at h
  split_ifs at h with c1 c2 hgc c3 hg
  all_goals try (simp at h; done)
  subst hg hgc
  rw [RecordDatum.act_one_right laws hA, mul_one] at c1
  subst c1
  have hk₃ : k₃ = 1 := by
    rw [one_mul, ← RecordDatum.act_one_right laws hA (nodeTwist T.σ [K.dual a, a] [] ρ)] at c2
    exact RecordDatum.act_injective laws hA _ c2
  subst hk₃
  have hTC := mid_ne_zero_of_mul _ _ _ h
  rw [tensorConjAt_eq_val] at hTC
  have hid := T.unitL_id_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA
    (leftLift T.σ [a] ρ) [K.dual a] gid
  by_cases hg1 : (1 : R.Perms) = gid
  swap
  · exfalso
    rw [ite_eq_right hg1] at hid
    apply hTC
    ext p q
    simp only [Matrix.submatrix_apply, Matrix.zero_apply]
    change tensorConjVal _ _ (T.unitL laws mat A readers hreaders (leftLift T.σ [a] ρ) (Expr.id [K.dual a]) gid) _ _ _ =
      0
    rw [hid]
    simp [tensorConjVal]
  subst hg1
  rw [one_mul] at c3
  refine ⟨ℓ, rfl, c3, fun h0 => hTC ?_⟩
  ext p q
  simp only [Matrix.submatrix_apply, Matrix.zero_apply]
  change tensorConjVal _ _ _ (T.unitL laws mat A readers hreaders ρ Mid ℓ) _ _ = 0
  rw [h0]
  simp [tensorConjVal]

/-- **The lists of the loop of an unselected letter are forced.** -/
theorem forced_loop1U (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n) (D : Expr S [] [])
    (ℓ' : Expr.Labels R.Perms readers (K.loop1U a D))
    (h : T.unitL laws mat A readers hreaders ρ (K.loop1U a D) ℓ' ≠ 0) (htop : Expr.top (K.loop1U a D) ℓ' = 1) :
    ∃ ℓ : Expr.Labels R.Perms readers D, ℓ' = K.loop1LU a ℓ ∧ Expr.top D ℓ = 1 ∧
      T.unitL laws mat A readers hreaders (leftLift T.σ [a] ρ) D ℓ ≠ 0 := by
  obtain ⟨⟨k₄, ℓ, gid⟩, rfl, htMid, hMid⟩ :=
    K.forced_loopMid (hreaders := hreaders) hA hT ρ a (Expr.tensor D (Expr.id [a])) ℓ' h htop
  change k₄ = 1 at htMid
  subst htMid
  rw [T.unitL_tensor_ite hA hT ρ D (Expr.id [a]) 1 ℓ gid] at hMid
  split_ifs at hMid with c4
  · rw [tensorConjAt_eq_val] at hMid
    have hid := T.unitL_id_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA
      ρ [a] gid
    by_cases hg : (1 : R.Perms) = gid
    swap
    · exfalso
      rw [ite_eq_right hg] at hid
      apply hMid
      ext p q
      simp only [Matrix.submatrix_apply, Matrix.zero_apply]
      change tensorConjVal _ _ _ (T.unitL laws mat A readers hreaders ρ (Expr.id [a]) gid) _ _ = 0
      rw [hid]
      simp [tensorConjVal]
    subst hg
    rw [top_id, RecordDatum.act_one_right laws hA, mul_one] at c4
    refine ⟨ℓ, rfl, c4, fun h0 => hMid ?_⟩
    ext p q
    simp only [Matrix.submatrix_apply, Matrix.zero_apply]
    change tensorConjVal _ _ (T.unitL laws mat A readers hreaders (leftLift T.σ [a] ρ) D ℓ) _ _ _ = 0
    rw [h0]
    simp [tensorConjVal]
  · exact absurd rfl hMid

/-- **The lists of the nested unselected loops are forced.** -/
theorem forced_loopU (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) :
    ∀ (W : List (Fin n)) (ρ : H) (D : Expr S [] []) (ℓ' : Expr.Labels R.Perms readers (K.loopU W D)),
      T.unitL laws mat A readers hreaders ρ (K.loopU W D) ℓ' ≠ 0 → Expr.top (K.loopU W D) ℓ' = 1 →
      ∃ ℓ : Expr.Labels R.Perms readers D, ℓ' = K.loopLU W ℓ ∧ Expr.top D ℓ = 1 ∧
        T.unitL laws mat A readers hreaders (leftLift T.σ W ρ) D ℓ ≠ 0
  | [], ρ, D, ℓ', h, htop => ⟨ℓ', rfl, htop, by rw [leftLift_nil]; exact h⟩
  | a :: W, ρ, D, ℓ', h, htop => by
      obtain ⟨ℓ'', rfl, htop'', h''⟩ := forced_loopU hA hT W ρ (K.loop1U a D) ℓ' h htop
      obtain ⟨ℓ, rfl, htopD, hD⟩ := K.forced_loop1U hA hT (leftLift T.σ W ρ) a D ℓ'' h'' htop''
      refine ⟨ℓ, rfl, htopD, ?_⟩
      rw [show leftLift T.σ (a :: W) ρ = leftLift T.σ [a] (leftLift T.σ W ρ) from leftLift_append T.σ [a] W ρ]
      exact hD

end LoopCaps

end SymPlGH.Evaluation.Odd.Record
