module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreHandles

/-!
# The dual end of the output of a word subdivision

See Lemma 14.37 (a word subdivision carries its travelling word `W` and returns the far
word followed by the reversed dual word), Lemma 14.37, read in the labelled frame of Lemma 13.25.

A word subdivision of an island core is the strip coupon followed by the tensor product of an identity, its child and
an identity (`isStripC`). The output of the walk at the subdivision ends in the output of the right identity, which
reads the end of the output of the strip coupon (`outOL_strip_suffix`). At the typed datum the strip coupon on its
oracle value `x · y` outputs `x`, the middle of its output selected word and `y`
(`stripOutT`, `tdHoutLR_strip_den`), and the identities keep the untyped selected word of their inputs
(`den_tdHoutLR_identity`): so the end of the output of the subdivision is the untyped selected word of `y`, of its
length (`outOL_strip_dual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Suffix

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel)

/-- **The output of a word subdivision ends in the end of the output of its strip coupon** (Lemma 14.37): at the strip
coupon followed by the tensor product of an identity, a child and an identity, when the output of the coupon has the
length of the inputs of the two first factors and of a word `suf` at its end, and the right identity keeps the
selected word of its input, the output of the subdivision ends in `suf`. -/
theorem outOL_strip_suffix {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {C : CExpr S} (ys : List (Fin d)) (off : ℕ) (ρ : H)
    (σ : AL.Sel) (pre suf : List (Σ a : Fin n, Fin (readers a)))
    (hS : AL.den (HoutL (.table l a b) (ys.take (nVars (CExpr.table (S := S) l a b))) off ρ σ) = pre ++ suf)
    (hid : ∀ y' off' ρ' σ', AL.den (HoutL (.identity w₂) y' off' ρ' σ') = AL.den σ')
    (hlen : inLen ws (CExpr.identity (S := S) w₁) + inLen ws C = pre.length) :
    (AL.den (outOL code act inProgram outP ws AL HoutL
        (.comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) ys off ρ σ)).drop
      ((AL.den (outOL code act inProgram outP ws AL HoutL
        (.comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) ys off ρ σ)).length - suf.length) =
      suf := by
  have hpre : ∀ k, k = pre.length → (pre ++ suf).drop k = suf := fun k hk => hk ▸ List.drop_left
  have hD : AL.den (AL.drop (inLen ws C) (AL.drop (inLen ws (CExpr.identity (S := S) w₁))
      (HoutL (.table l a b) (ys.take (nVars (CExpr.table (S := S) l a b))) off ρ σ))) = suf := by
    rw [AL.den_drop, AL.den_drop, hS, List.drop_drop]
    exact hpre _ (by omega)
  simp only [outOL, AL.den_cat]
  rw [hid, hD, ← List.append_assoc, List.length_append, Nat.add_sub_cancel, List.drop_left]

end Suffix

section Typed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (ws : WordProgram) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  (lo : Letter → Fin R₀.letters) (P : DecoProgram)

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons

/-- **The identities of the handle at the lifts of the nodes keep the untyped selected words of their inputs**
(Lemma 13.25): an identity is read on its input retyped where stale, which keeps the untyped selected word. -/
theorem den_tdHoutLR_identity (hact1 : ∀ g, act 1 g = g)
    (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      untypeSel readers un hun (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
        untypeSel readers un hun (DecoSel.den PT DT σ))
    (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) (hO : ∀ off, EvenProg.NoDupRef (Or off)) (w : ℕ × Bool)
    (ys : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel) :
    (AL).den (tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel
        hr couponOutL code lo P stripL Or Ir (.identity w) ys off ρ σ) = (AL).den σ := by
  unfold tdHoutLR
  rw [tdHoutLS_of_not T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
    (laws := laws) couponOutL code stripL Or Ir (by rfl) ys off ρ _]
  change untypeSel readers un hun (DecoSel.den PT DT (tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo
    hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr couponOutL code Or Ir (.identity w) ys off ρ _).1) = _
  rw [tdHoutL_word T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
    (laws := laws) couponOutL code Or Ir hO (c := CExpr.identity w) trivial ys off ρ _]
  exact den_rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P hact1 hrtD ρ σ

/-- **A strip coupon on the oracle value `x · y` outputs `x`, the middle of the output selected word of its typed
image and `y`** (Lemma 14.37), at the handle at the lifts of the nodes, on its input retyped where stale. -/
theorem tdHoutLR_strip_val (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms)
    (hO : ∀ off, EvenProg.NoDupRef (Or off)) {l : ℕ} {a b : ℕ × Bool} (hl : l ≠ trLabel) (hs : stripL l = true)
    (ys : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel) {x y : DecoSel RT RT.Perms} (hOr : Or off = .cat x y)
    {e : OExpr R₀.signature ((portWordAt ws a).map lo₀) ((portWordAt ws b).map lo₀)}
    (he : table₀ l (portWordAt ws a) (portWordAt ws b) = some e) (hU : Expr.Untwisted T.σ e)
    {ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount (LiftedLetters.typedImage I ρ e hU)}
    (hℓ : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) (selTurns hr (DecoSel.den PT DT (Or off))) =
      some ℓ) :
    (tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
        trLabel hr couponOutL code lo P stripL Or Ir (.table l a b) ys off ρ σ).1 =
      .cat x (.cat (.lit (((outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ (DecoSel.den PT DT
        (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ σ).1)).drop (DecoSel.len PT x)).take
        ((outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ (DecoSel.den PT DT
        (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ σ).1)).length - DecoSel.len PT x -
          DecoSel.len PT y))) y) := by
  have h1 := tdHoutLS_strip T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel
    hr (laws := laws) couponOutL code stripL Or Ir hO hl hs a b ys off ρ
    (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ σ)
  unfold kfOutST at h1
  rw [he] at h1
  simp only [hU, ↓reduceDIte, hℓ] at h1
  rw [hOr] at h1
  exact h1

/-- **A strip coupon on the oracle value `x · y` outputs a word ending in the untyped selected word of `y`**
(Lemma 14.37). -/
theorem tdHoutLR_strip_den (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms)
    (hO : ∀ off, EvenProg.NoDupRef (Or off)) {l : ℕ} {a b : ℕ × Bool} (hl : l ≠ trLabel) (hs : stripL l = true)
    (ys : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel) {x y : DecoSel RT RT.Perms} (hOr : Or off = .cat x y)
    {e : OExpr R₀.signature ((portWordAt ws a).map lo₀) ((portWordAt ws b).map lo₀)}
    (he : table₀ l (portWordAt ws a) (portWordAt ws b) = some e) (hU : Expr.Untwisted T.σ e)
    {ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount (LiftedLetters.typedImage I ρ e hU)}
    (hℓ : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) (selTurns hr (DecoSel.den PT DT (Or off))) =
      some ℓ) :
    ∃ pre, (AL).den (tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
        trLabel hr couponOutL code lo P stripL Or Ir (.table l a b) ys off ρ σ) =
      pre ++ untypeSel readers un hun (DecoSel.den PT DT y) := by
  change ∃ pre, untypeSel readers un hun (DecoSel.den PT DT (tdHoutLR laws T readers hreaders un hun act PT DT hunlo
    hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr couponOutL code lo P stripL Or Ir (.table l a b) ys off ρ
    σ).1) = _
  rw [tdHoutLR_strip_val T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
    couponOutL code lo P stripL Or Ir hO hl hs ys off ρ σ hOr he hU hℓ]
  simp only [DecoSel.den_cat, untypeSel_append]
  exact ⟨_, (List.append_assoc _ _ _).symm⟩

/-- **The output of a strip coupon has the length of its output word** (Lemma 14.37): on an input with the input letters
of its entry, with the dual end `y` of the oracle value and its first run `x` within the output word. -/
theorem length_tdHoutLR_strip (hact1 : ∀ g, act 1 g = g)
    (hrtL : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      SelWord.letters (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
        T.word ((untypeSel readers un hun (DecoSel.den PT DT σ)).map Sigma.fst) l)
    (hcpl : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
      (couponOut k g su).letters = RT.signature.output k) (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms)
    (hO : ∀ off, EvenProg.NoDupRef (Or off)) {l : ℕ} {a b : ℕ × Bool} (hl : l ≠ trLabel) (hs : stripL l = true)
    (ys : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel) {x y : DecoSel RT RT.Perms} (hOr : Or off = .cat x y)
    {e : OExpr R₀.signature ((portWordAt ws a).map lo₀) ((portWordAt ws b).map lo₀)}
    (he : table₀ l (portWordAt ws a) (portWordAt ws b) = some e) (hU : Expr.Untwisted T.σ e)
    {ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount (LiftedLetters.typedImage I ρ e hU)}
    (hℓ : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) (selTurns hr (DecoSel.den PT DT (Or off))) =
      some ℓ)
    (hlet : TSel.letters ((AL).den σ) = (portWordAt ws a).map lo₀)
    (hxy : DecoSel.len PT x + DecoSel.len PT y ≤ (portWordAt ws b).length) :
    ((AL).den (tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
        trLabel hr couponOutL code lo P stripL Or Ir (.table l a b) ys off ρ σ)).length = (portWordAt ws b).length := by
  have hin : SelWord.letters (DecoSel.den PT DT (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ σ).1) =
      T.word ((portWordAt ws a).map lo₀) (leftLift T.σ ((portWordAt ws a).map lo₀) ρ) := by
    rw [letters_rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P hact1 hrtL, hlet]
  have hsv := letters_outSel hcpl (LiftedLetters.typedImage I ρ e hU) ℓ _ hin
  have hlen := congrArg List.length hsv
  rw [SelWord.letters, List.length_map, T.length_word, List.length_map] at hlen
  change (untypeSel readers un hun (DecoSel.den PT DT (tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS
    hcons I lo₀ table₀ ws couponOut cl tr trLabel hr couponOutL code lo P stripL Or Ir (.table l a b) ys off ρ
    σ).1)).length = _
  rw [tdHoutLR_strip_val T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
    couponOutL code lo P stripL Or Ir hO hl hs ys off ρ σ hOr he hU hℓ]
  simp only [untypeSel, List.length_map, DecoSel.den_cat, List.length_append, hlen, ← DecoSel.len_eq PT DT x,
    ← DecoSel.len_eq PT DT y]
  simp only [show ∀ s : SelWord RT, DecoSel.den PT DT (.lit s) = s from fun _ => rfl, List.length_take,
    List.length_drop, hlen]
  omega

end Typed

end SymPlGH.Record.Direct
