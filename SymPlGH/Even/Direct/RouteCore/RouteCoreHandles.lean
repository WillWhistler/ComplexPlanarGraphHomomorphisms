module

public import SymPlGH.Even.Direct.Route.RouteLeafOutputs
public import SymPlGH.Even.Direct.TD.TDKeyedAt

/-!
# The output handles of the walk read at the lifts of the nodes

Lemma 14.37, read in the labelled frame of Section 14.

Section 14 completes every arrow `f: Y → V` read at the right type `ρ` on its input at the type `σ_Y⁻¹ ρ`. A term of
the walk keeps its typed letters at their own lifts through the moves (`moveTyped`), so at the first factor of a
twisted tensor product the typed letters of an input are those of another lift, while its untyped selected word is the
one of the text. The output handle read at the lifts of the nodes (`tdHoutLR`) reads every leaf on its input retyped
token by token from the left lift of its untyped letters at the right lift of the leaf (`retypeRef`, `rtR`): a
reference to the typed copy of a node is replaced by the reference to the copy at the lift of its port read from the
lift of its first letter, with its member moved by the twist between the two copies; an explicit word is typed at its
lifts; the second part of a concatenation is read at the lift after the first. The term keeps its number of tokens. A
term is retyped only where a token is stale (`staleRef`): a reference at another copy, or an explicit word with other
typed letters; elsewhere it is kept (`retypeRef_of_not_stale`). Where the retyped term keeps the untyped selected word
and has the typed letters of its untyped letters from the left lift (the premises `hrtD`, `hrtL`, at the typed
decorated program), the handle outputs the output selection at the lifts of the expansion
(`tdHoutLR_den_outSelL`), and at the leaves the typed letters of the output words from their left lifts
(`leafTypedO_tdHoutLR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Handles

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

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons

variable (lo : Letter → Fin R₀.letters) (P : DecoProgram)

open Classical in
/-- **A term retyped token by token from a left lift** (Section 14): an explicit word typed at its lifts; a
reference to the typed copy at the address `a` of the node `i = (a - 1) / |H|` replaced by the reference to the copy
at the lift of its port read from `l`, its member moved by the twist from the old copy to the new one; a reference
to the empty node or to a node with the empty word kept (it denotes the empty word at every copy); a concatenation
by its parts, the second read from the lift after the untyped letters of the first. -/
def retypeRef (l : H) : DecoSel RT RT.Perms → DecoSel RT RT.Perms
  | .lit s => .lit (T.selWord readers hreaders (untypeSel readers un hun s) l)
  | .ref a k b =>
      if a = 0 ∨ PT.len a = 0 then .ref a k b
      else .ref (typedAddr ((a - 1) / Fintype.card H) (portLiftAt T lo P ((a - 1) / Fintype.card H) b l))
        (act ((addrLift H a)⁻¹ * portLiftAt T lo P ((a - 1) / Fintype.card H) b l)⁻¹ k) b
  | .cat x y => .cat (retypeRef l x) (retypeRef (selPerm T un (DecoSel.den PT DT x) * l) y)
  | .dupRef z a k b => .dupRef z a k b

open Classical in
/-- **A stale token of a term read from a left lift**: a reference to a node with a nonempty word at another copy than
the copy at the lift of its port read from the lift of its first letter, an explicit word whose letters are not typed
at their lifts; a concatenation is stale where one of its parts is. -/
def staleRef (l : H) : DecoSel RT RT.Perms → Bool
  | .lit s => decide (s ≠ T.selWord readers hreaders (untypeSel readers un hun s) l)
  | .ref a _ b =>
      decide (a ≠ 0 ∧ PT.len a ≠ 0 ∧ addrLift H a ≠ portLiftAt T lo P ((a - 1) / Fintype.card H) b l)
  | .cat x y => staleRef l x || staleRef (selPerm T un (DecoSel.den PT DT x) * l) y
  | .dupRef _ _ _ _ => false

/-- A retyped term has no repeated reference where the term has none. -/
theorem noDupRef_retypeRef : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
    EvenProg.NoDupRef (retypeRef T readers hreaders un hun act PT DT lo P l σ)
  | _, .lit _, _ => trivial
  | _, .ref a _ _, _ => by
      unfold retypeRef
      split_ifs <;> trivial
  | l, .cat x y, h => ⟨noDupRef_retypeRef l x h.1, noDupRef_retypeRef _ y h.2⟩
  | _, .dupRef _ _ _ _, h => h.elim

/-- **A term without stale tokens is its own retyping**, when the label `1` acts trivially. -/
theorem retypeRef_of_not_stale (hact1 : ∀ g, act 1 g = g) : ∀ (l : H) (σ : DecoSel RT RT.Perms),
    staleRef T readers hreaders un hun PT DT lo P l σ = false →
      retypeRef T readers hreaders un hun act PT DT lo P l σ = σ
  | l, .lit s, h => by
      unfold staleRef at h
      unfold retypeRef
      rw [decide_eq_false_iff_not, not_not] at h
      rw [← h]
  | l, .ref a k b, h => by
      unfold staleRef at h
      unfold retypeRef
      rw [decide_eq_false_iff_not, not_and_or, not_and_or, not_not, not_not, not_not] at h
      by_cases ha : a = 0 ∨ PT.len a = 0
      · simp only [ha, ↓reduceIte]
      · have ha0 : a ≠ 0 := fun h' => ha (Or.inl h')
        have hl : addrLift H a = portLiftAt T lo P ((a - 1) / Fintype.card H) b l :=
          (h.resolve_left ha0).resolve_left fun h' => ha (Or.inr h')
        simp only [ha, ↓reduceIte, ← hl, inv_mul_cancel, inv_one, hact1, typedAddr_addrLift (H := H)
          (Nat.one_le_iff_ne_zero.mpr ha0)]
  | l, .cat x y, h => by
      unfold staleRef at h
      rw [Bool.or_eq_false_iff] at h
      unfold retypeRef
      rw [retypeRef_of_not_stale hact1 l x h.1, retypeRef_of_not_stale hact1 _ y h.2]
  | _, .dupRef _ _ _ _, _ => rfl

/-- **An input of the walk retyped at a right lift where it is stale** (Section 14): the term retyped from the left
lift of its untyped letters at the right lift when one of its tokens is stale, the input itself otherwise. -/
def rtR (ρ : H) (τ : (AL).Sel) : (AL).Sel :=
  if staleRef T readers hreaders un hun PT DT lo P (leftLift T.σ (TSel.letters ((AL).den τ)) ρ) τ.1 = true then
    ⟨retypeRef T readers hreaders un hun act PT DT lo P (leftLift T.σ (TSel.letters ((AL).den τ)) ρ) τ.1,
      noDupRef_retypeRef T readers hreaders un hun act PT DT lo P _ τ.1 τ.2⟩
  else τ

/-- The term of a retyped input is the retyped term of the input, when the label `1` acts trivially. -/
theorem rtR_val (hact1 : ∀ g, act 1 g = g) (ρ : H) (τ : (AL).Sel) :
    (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ τ).1 =
      retypeRef T readers hreaders un hun act PT DT lo P (leftLift T.σ (TSel.letters ((AL).den τ)) ρ) τ.1 := by
  unfold rtR
  cases h : staleRef T readers hreaders un hun PT DT lo P (leftLift T.σ (TSel.letters ((AL).den τ)) ρ) τ.1 with
  | true => simp only [↓reduceIte]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (retypeRef_of_not_stale T readers hreaders un hun act PT DT lo P hact1 _ τ.1 h).symm

/-- **A retyped input has the untyped selected word of the input** where retyping keeps the untyped selected words
(`hrtD`). -/
theorem den_rtR (hact1 : ∀ g, act 1 g = g)
    (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      untypeSel readers un hun (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
        untypeSel readers un hun (DecoSel.den PT DT σ)) (ρ : H) (τ : (AL).Sel) :
    (AL).den (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ τ) = (AL).den τ := by
  change untypeSel readers un hun (DecoSel.den PT DT (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ
    τ).1) = untypeSel readers un hun (DecoSel.den PT DT τ.1)
  rw [rtR_val T readers hreaders un hun act PT DT hunlo hS hcons lo P hact1]
  exact hrtD _ τ.1 τ.2

/-- **A retyped input has the typed letters of its untyped letters from their left lift** at the right lift, where
retyping types the letters (`hrtL`). -/
theorem letters_rtR (hact1 : ∀ g, act 1 g = g)
    (hrtL : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      SelWord.letters (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
        T.word ((untypeSel readers un hun (DecoSel.den PT DT σ)).map Sigma.fst) l) (ρ : H) (τ : (AL).Sel) :
    SelWord.letters (DecoSel.den PT DT (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ τ).1) =
      T.word (TSel.letters ((AL).den τ)) (leftLift T.σ (TSel.letters ((AL).den τ)) ρ) := by
  rw [rtR_val T readers hreaders un hun act PT DT hunlo hS hcons lo P hact1]
  exact hrtL _ τ.1 τ.2

variable (laws) in
/-- **The output handle of the walk at the lifts of the nodes** (Lemma 14.37): the output handle with the strips on
their oracle values (`tdHoutLS`) on the input retyped at the right lift of the node where it is stale (`rtR`). -/
def tdHoutLR (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) (s : CExpr R₀.signature) (y : List (Fin d))
    (off : ℕ) (ρ : H) (σ : (AL).Sel) : (AL).Sel :=
  tdHoutLS T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
    (laws := laws) couponOutL code stripL Or Ir s y off ρ
    (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ σ)

/-- **The output handle at the lifts outputs the output selection at the lifts** (Lemma 14.37): at a leaf where the
output handle `tdHoutL` outputs the output selection at the lifts of the expansion on every input with the typed
letters of the input word from its left lift (`hL`, from `tdHoutL_den_outSelL`), retyping keeps the untyped selected
words and types the letters (`hrtD`, `hrtL`), and the strips on their oracle values keep the output selected words
of their typed images (`hstrip`), every input with the letters of the input word gives the output selection at the
lifts. -/
theorem tdHoutLR_den_outSelL (hact1 : ∀ g, act 1 g = g)
    (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      untypeSel readers un hun (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
        untypeSel readers un hun (DecoSel.den PT DT σ))
    (hrtL : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      SelWord.letters (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
        T.word ((untypeSel readers un hun (DecoSel.den PT DT σ)).map Sigma.fst) l)
    (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) {g : CExpr R₀.signature}
    (y : List (Fin d)) (off : ℕ) (ρ : H) {E : Σ u v, OExpr R₀.signature u v}
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2)
    (hL : ∀ σ : (AL).Sel, SelWord.letters (DecoSel.den PT DT σ.1) = T.word E.1 (leftLift T.σ E.1 ρ) →
      (AL).den (tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl
        tr trLabel hr couponOutL code Or Ir g y off ρ σ) =
        T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ ((AL).den σ))
    (hE1 : ∀ l s t, g = .table l s t → E.1 = (portWordAt ws s).map lo₀)
    (hstrip : ∀ σ : (AL).Sel, ∀ l s t, g = .table l s t → l ≠ trLabel → stripL l = true →
      ∀ e (hU : Expr.Untwisted T.σ e) ℓ', table₀ l (portWordAt ws s) (portWordAt ws t) = some e →
      SelWord.letters (DecoSel.den PT DT σ.1) =
        T.word ((portWordAt ws s).map lo₀) (leftLift T.σ ((portWordAt ws s).map lo₀) ρ) →
      slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) (selTurns hr (DecoSel.den PT DT (Or off))) =
        some ℓ' →
        DecoSel.den PT DT (stripOutT PT (Or off) (outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ'
          (DecoSel.den PT DT σ.1))) =
          outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ' (DecoSel.den PT DT σ.1))
    (τ : (AL).Sel) (hτ : ((AL).den τ).map Sigma.fst = E.1) :
    (AL).den (tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel
        hr couponOutL code lo P stripL Or Ir g y off ρ τ) =
      T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ ((AL).den τ) := by
  have hlet : TSel.letters ((AL).den τ) = E.1 := hτ
  have hσ : SelWord.letters (DecoSel.den PT DT (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ τ).1) =
      T.word E.1 (leftLift T.σ E.1 ρ) := by
    rw [letters_rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P hact1 hrtL, hlet]
  unfold tdHoutLR
  rw [den_tdHoutLS T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
    (laws := laws) couponOutL code stripL Or Ir g y off ρ _
    (fun l a b hg hl hs e hU ℓ' he => hstrip _ l a b hg hl hs e hU ℓ' he (by rw [hσ, hE1 l a b hg])), hL _ hσ,
    den_rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P hact1 hrtD]

end Handles

end SymPlGH.Record.Direct
