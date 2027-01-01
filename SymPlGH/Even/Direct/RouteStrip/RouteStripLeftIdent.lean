module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeyRelift
public import SymPlGH.Evaluation.Odd.Record.Row.RowOutputs
public import SymPlGH.Even.Direct.Route.RouteStepFacts

/-!
# The output of the left outer identity of a word subdivision in the relifting algebra

See Lemma 14.37 (a word subdivision returns the far word followed by the reversed dual
word), Lemmas 14.36 and 14.37 (the output class of an outer identity is the table of the node read by its selected
word), read in the labelled frame of Lemma 13.25.

In the relifting algebra, with the output handle retyping the outputs of the handle at the lifts of the nodes, the
strip coupon on its oracle value `x · y` outputs a word beginning with the untyped selected word of `x`
(`den_rtOut_strip_prefix`) and the identities keep their inputs (`den_rtOut_identity`). So at a walk of the route
whose algebras and output handle are these, the left outer identity of a word subdivision outputs the untyped selected
word of `x` moved by the top label of the tensor product of the child and the right outer identity
(`routeStripLeftIdent_out_den` in `SymPlGH/Even/Direct/RouteStrip/RouteStripLeftIdentSel.lean`, from
`RowVisit.outSel_strip_leftIdent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)

section Relift

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws} {H : Type}
  [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (P : DecoProgram) (D₀ : DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms) (κ : ℕ → H)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (ws : WordProgram) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)

set_option quotPrecheck false in
local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT untyped hcount vals P act κ
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS
set_option quotPrecheck false in
local notation "HC" => refCons_typed T untyped lo tl P DT hmate hdual
  (hlo : ∀ x l, (DT).lo (tl x l) = T.lo l (lo x)) hunlo
set_option quotPrecheck false in
local notation "HO" stripL:max Or:max Ir:max => tdHoutLR laws T readers hreaders untyped hun act PT DT hunlo hS HC I
  lo₀ table₀ ws couponOut cl tr trLabel hr couponOutL code lo P stripL Or Ir

include hτ in
/-- **A strip coupon on the oracle value `x · y` outputs a word beginning with the untyped selected word of `x`** at
the handle retyping the outputs of the handle at the lifts of the nodes (Lemmas 13.25 and 14.37). -/
theorem den_rtOut_strip_prefix (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms)
    (hO : ∀ off, NoDupRef (Or off)) {l : ℕ} {a b : ℕ × Bool} (hl : l ≠ trLabel) (hs : stripL l = true)
    (ys : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel) {x y : DecoSel RT RT.Perms} (hOr : Or off = .cat x y)
    {e : OExpr R₀.signature ((portWordAt ws a).map lo₀) ((portWordAt ws b).map lo₀)}
    (he : table₀ l (portWordAt ws a) (portWordAt ws b) = some e) (hU : Expr.Untwisted T.σ e)
    {ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount (LiftedLetters.typedImage I ρ e hU)}
    (hℓ : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) (selTurns hr (DecoSel.den PT DT (Or off))) =
      some ℓ) :
    ∃ rest, (ART).den (rtOut lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS (HO stripL Or Ir)
      (.table l a b) ys off ρ σ) = untypeSel readers untyped hun (DecoSel.den PT DT x) ++ rest := by
  have e := den_rtOut lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS (HO stripL Or Ir)
    (.table l a b) ys off ρ σ
  suffices h : ∃ rest,
      untypeSel readers untyped hun (DecoSel.den PT DT ((HO stripL Or Ir) (.table l a b) ys off ρ σ).1) =
      untypeSel readers untyped hun (DecoSel.den PT DT x) ++ rest by
    obtain ⟨rest, hr⟩ := h
    exact ⟨rest, e.trans hr⟩
  rw [tdHoutLR_strip_val T readers hreaders untyped hun act PT DT hunlo hS HC I lo₀ table₀ ws couponOut cl tr trLabel
    hr couponOutL code lo P stripL Or Ir hO hl hs ys off ρ σ hOr he hU hℓ]
  simp only [DecoSel.den_cat, untypeSel_append]
  exact ⟨_, rfl⟩

end Relift

section Key

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws) {q : ℕ}
  (CL : RecordCodeLegs (C.datum f conj) laws q) (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A)
  {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ}
  {N : ℕ} (Wk : CoreWalk (C.datum f conj) (routeSignatureM C₀ f conj) (Equiv.Perm R) d'
    ((routeLifted C f conj s).moveSel readers hreaders) (Fin N → Fin q))
  (Ev : CoreEval Wk M hsize Λ val)
  (ok : Equiv.Perm R → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)
  (un : Fin (C.datum f conj).letters → Fin (2 * names.length))
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((routeLifted C f conj s).lo l a) = a)
  (lo : Letter → Fin (2 * names.length)) (tl : Letter → Equiv.Perm R → Letter) (P : DecoProgram)
  (DT : (Fin N → Fin q) → DecoReading (C.datum f conj))
  (hmate : ∀ x, (routeLifted C f conj s).σ (lo (dualLetter x)) = ((routeLifted C f conj s).σ (lo x))⁻¹)
  (hdl : ∀ x l, tl (dualLetter x) ((routeLifted C f conj s).σ (lo x) * l) = dualLetter (tl x l))
  (hlo : ∀ z x l, (DT z).lo (tl x l) = (routeLifted C f conj s).lo l (lo x))
  (hS' : (routeLifted C f conj s).ActsOnSorts readers hreaders Wk.act)
  (hcons : ∀ z (a : ℕ) (m : (C.datum f conj).Perms) (b : Bool),
    SelWord.letters (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z) (.ref a m b)) =
      (routeLifted C f conj s).word ((SelWord.letters (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P)
        (DT z) (.ref a m b))).map un) (refLift (routeLifted C f conj s) un (typedDecoProgram (routeLifted C f conj s)
          lo tl P) (DT z) a b))
  {mat : ∀ k, Matrix (WordIdx (routeLifted C f conj s).dim ((C₀.datum f conj).signature.output k))
    (WordIdx (routeLifted C f conj s).dim ((C₀.datum f conj).signature.input k)) L.K}
  (I : (routeLifted C f conj s).CouponImage mat) (lo₀ : Letter → Fin (2 * names.length))
  (table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map lo₀) (v.map lo₀)))
  (couponOut : Fin (C.datum f conj).signature.coupons → (C.datum f conj).Perms → SelWord (C.datum f conj) →
    SelWord (C.datum f conj))
  (cl : ℕ → Fin (C.datum f conj).letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ)
  (hr' : ∀ a, (C.datum f conj).readerCount a ≤ d')
  (couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (stripL : ℕ → Bool) (Or Ir : (Fin N → Fin q) → ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
  (hd₀ : ∀ x, lo₀ (dualLetter x) = (C₀.datum f conj).withMirrors.dual (lo₀ x)) (rail : Letter → Bool)
  (lo' : Letter → Fin (C.datum f conj).letters) (hrL : ∀ a, readers a ≤ d')
  (wp : CExpr (C₀.datum f conj).signature → List ℕ)

set_option hygiene false in
/-- The reading of the typed program at a tuple, at the typed datum. -/
local notation "𝔻" z:max => tdReading (R₀ := C₀.datum f conj) (D₀Z z) loT un hcount (vZ z) P Wk.act κ

set_option hygiene false in
/-- The relifting algebra at a tuple. -/
local notation "𝔸" z:max => liftSelReliftTD (R₀ := C₀.datum f conj) lo tl loT hτ P (D₀Z z) un hcount (vZ z) κ hun
  hunlo hlo' hdl hmate hS'

set_option hygiene false in
/-- The retyping handle at the lifts of the nodes at a tuple, over the datum, read at the expressions over the datum
with mirrors. -/
local notation "ℍ" z:max => pushSig (C₀.datum f conj).embedIdx (rtOut (R₀ := C₀.datum f conj) lo tl loT hτ P (D₀Z z) un
  hcount (vZ z) κ hun hunlo hlo' hdl hmate hS'
  (tdHoutLR (R₀ := C₀.datum f conj) laws (routeLifted C f conj s) readers hreaders un hun Wk.act
    (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) hunlo hS'
    (refCons_typed (routeLifted C f conj s) un lo tl P (𝔻 z) hmate hdl
      (hlo' : ∀ x l, (𝔻 z).lo (tl x l) = (routeLifted C f conj s).lo l (lo x)) hunlo)
    I lo₀ table₀ Wk.ws couponOut cl tr trLabel hr' couponOutLₚ Wk.code lo P stripL (Or z) (Ir z)))

end Key

end SymPlGH.Record.Direct
