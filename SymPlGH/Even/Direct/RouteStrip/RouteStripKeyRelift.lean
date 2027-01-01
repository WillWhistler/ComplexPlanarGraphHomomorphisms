module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreRelift
public import SymPlGH.Even.Direct.RouteStrip.RouteStripSuffix
public import SymPlGH.Even.Direct.RouteStrip.RouteStripHWord
public import SymPlGH.Even.Direct.RouteStrip.RouteStripHandleFacts
public import SymPlGH.Even.Direct.Core.CoreWalkMapSig
public import SymPlGH.Even.Direct.Route.RouteMirrorTable
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessSmall

/-!
# The dual end of the output of a word subdivision in the relifting algebra

See Lemma 14.37 (a word subdivision returns the far word followed by the reversed dual
word), Lemmas 14.36 and 14.37, read in the labelled frame of Lemma 13.25.

In the relifting algebra (`liftSelReliftTD`) with the output handle retyping the outputs of the handle at the lifts of
the nodes (`rtOut` of `tdHoutLR`), the handles keep the untyped selected words of `tdHoutLR` (`den_rtOut`): the strip
coupon on its oracle value `x · y` outputs a word ending in the untyped selected word of `y`, the identities keep their
inputs. So the output of a word subdivision ends in that word (`outOL_strip_dual_rtOut`, from `outOL_strip_suffix`).

The walk of the route runs over the expressions with the mirrors of the coupon types (Lemma 13.25), while its
algebras and its handle are those of the datum: the relifting algebras at the typed readings of the tuples over the
datum, and the retyping handle over the datum read at the expressions with mirrors through the embedding of the
coupon types (`pushSig`). The table and identity nodes are their own images, so there the handle is the one over the
datum (`pushHout_table`, `pushHout_identity`, `den_pushHout_identity`), and the output of a word subdivision ends in
the dual end of its oracle value (`outOL_strip_dual_push`), the strip entry read in the table of the datum, whose
entries over the datum with mirrors are those of the table (`mirrorTable`).

At such a walk the output selected word of a visit is the output of its node read there (`den_outOL_algEq`); with the
input letters of the strip entry along the walk (`rowVisits_letters_in`) and the labels of the strip coupon read from
the turns of the oracle at the text (`routeQt_slotLabels_isSome`), the typing, block map and lift premises of the word
table of a word subdivision at its key hold (`RouteStripRows.routeStripWord_key_relift`, from
`RouteStripRows.routeStripWord_key_suffix`).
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


omit [DecidableEq R] in
/-- **The output selected word of a node is the same in equal algebras with equal handles and equal inputs.** -/
theorem den_outOL_algEq {n : ℕ} {S : CouponSignature n} {H' : Type} [Group H'] {rd : Fin n → ℕ} {Rr : RecordDatum L}
    {d₀ : ℕ} (code₀ : Rr.Perms ↪ Fin d₀) (act₀ : H' → Rr.Perms → Rr.Perms) (inProgram outP : CExpr S → H')
    (ws : WordProgram)
    {mv₀ : Rr.Perms → H' → List (Σ a : Fin n, Fin (rd a)) → List (Σ a : Fin n, Fin (rd a))}
    {A₁ A₂ : LiftSelAlg n rd Rr.Perms H' mv₀} (hA : A₁ = A₂)
    {Ho₁ : CExpr S → List (Fin d₀) → ℕ → H' → A₁.Sel → A₁.Sel}
    {Ho₂ : CExpr S → List (Fin d₀) → ℕ → H' → A₂.Sel → A₂.Sel}
    (hH : HEq Ho₁ Ho₂) (c : CExpr S) (y : List (Fin d₀)) (off : ℕ) (ρ : H') {σ₁ : A₁.Sel} {σ₂ : A₂.Sel}
    (hσ : HEq σ₁ σ₂) :
    A₁.den (outOL code₀ act₀ inProgram outP ws A₁ Ho₁ c y off ρ σ₁) =
      A₂.den (outOL code₀ act₀ inProgram outP ws A₂ Ho₂ c y off ρ σ₂) := by
  subst hA
  obtain rfl := eq_of_heq hH
  obtain rfl := eq_of_heq hσ
  rfl

set_option hygiene false in
/-- The reading of the typed program at a tuple, at the typed datum. -/
local notation "𝔻" z:max => tdReading (R₀ := C₀.datum f conj) (D₀Z z) loT un hcount (vZ z) P Wk.act κ

set_option hygiene false in
/-- The relifting algebra at a tuple. -/
local notation "𝔸" z:max => liftSelReliftTD (R₀ := C₀.datum f conj) lo tl loT hτ P (D₀Z z) un hcount (vZ z) κ hun
  hunlo hlo' hdl hmate hS'

set_option hygiene false in
/-- Every reference of the typed program at the typed reading of a tuple has the typed word of its untyped word from
its start lift. -/
local notation "ℂ𝕆" z:max => refCons_typed (routeLifted C f conj s) un lo tl P (𝔻 z) hmate hdl
  (hlo' : ∀ x l, (𝔻 z).lo (tl x l) = (routeLifted C f conj s).lo l (lo x)) hunlo

set_option hygiene false in
/-- The handle at the lifts of the nodes at a tuple, over the datum. -/
local notation "𝕆" z:max => tdHoutLR (R₀ := C₀.datum f conj) laws (routeLifted C f conj s) readers hreaders un hun
  Wk.act (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) hunlo hS' (ℂ𝕆 z) I lo₀ table₀ Wk.ws couponOut cl
  tr trLabel hr' couponOutLₚ Wk.code lo P stripL (Or z) (Ir z)

set_option hygiene false in
/-- The handle retyping the outputs of the handle at the lifts of the nodes, at a tuple, over the datum. -/
local notation "ℝ" z:max => rtOut (R₀ := C₀.datum f conj) lo tl loT hτ P (D₀Z z) un hcount (vZ z) κ hun hunlo hlo' hdl
  hmate hS' (𝕆 z)

set_option hygiene false in
/-- The retyping handle at a tuple read at the expressions over the datum with mirrors. -/
local notation "ℍ" z:max => pushSig (C₀.datum f conj).embedIdx (ℝ z)

variable (loT : Letter → Fin (C.datum f conj).letters)
  {τ : Equiv.Perm R → Equiv.Perm (Σ s, Fin ((C.datum f conj).slots s))}
  (hτ : SlotTwist (routeLifted C f conj s) A Wk.act readers hreaders τ)
  (D₀Z : (Fin N → Fin q) → DecoReading (C₀.datum f conj))
  (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
  (vZ : (Fin N → Fin q) → ℕ → (C.datum f conj).Perms) (κ : ℕ → Equiv.Perm R)
  (hlo' : ∀ x l, loT (tl x l) = (routeLifted C f conj s).lo l (lo x))
  (couponOutLₚ : Equiv.Perm R → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)

/-- **At a table node the retyping handle read at the expressions with mirrors is the handle over the datum.** -/
theorem pushHout_table (z : Fin N → Fin q) (l : ℕ) (a b : ℕ × Bool) :
    (ℍ z) (.table l a b) = (ℝ z) (.table l a b) :=
  pushSig_mapSig _ (embedIdx_injective (C₀.datum f conj)) _ (.table l a b)

/-- **At an identity the retyping handle read at the expressions with mirrors is the handle over the datum.** -/
theorem pushHout_identity (z : Fin N → Fin q) (w : ℕ × Bool) :
    (ℍ z) (.identity w) = (ℝ z) (.identity w) :=
  pushSig_mapSig _ (embedIdx_injective (C₀.datum f conj)) _ (.identity w)

/-- **The identities keep their inputs** at the retyping handle read at the expressions with mirrors (Lemma 13.25). -/
theorem den_pushHout_identity (z : Fin N → Fin q) (hO : ∀ off, EvenProg.NoDupRef (Or z off)) (w : ℕ × Bool)
    (ys : List (Fin d')) (off : ℕ) (ρ : Equiv.Perm R) (σ : (𝔸 z).Sel) :
    (𝔸 z).den ((ℍ z) (.identity w) ys off ρ σ) = (𝔸 z).den σ := by
  have hrtD := untypeSel_den_retypeRef (R₀ := C₀.datum f conj) (T := routeLifted C f conj s) lo tl loT hτ P
    (D₀Z z) un hcount (vZ z) κ hun hunlo hlo' hdl
  refine (congrArg (𝔸 z).den (congrFun (congrFun (congrFun (congrFun
    (pushHout_identity (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A)
      (readers := readers) (hreaders := hreaders) (Wk := Wk) (un := un) (hun := hun) (hunlo := hunlo) (lo := lo)
      (tl := tl) (P := P) (hmate := hmate) (hdl := hdl) (hS' := hS') (I := I) (lo₀ := lo₀) (table₀ := table₀)
      (couponOut := couponOut) (cl := cl) (tr := tr) (trLabel := trLabel) (hr' := hr') (stripL := stripL) (Or := Or)
      (Ir := Ir) (loT := loT) (hτ := hτ) (D₀Z := D₀Z) (hcount := hcount) (vZ := vZ) (κ := κ) (hlo' := hlo')
      (couponOutLₚ := couponOutLₚ) (z := z) (w := w)) ys) off) ρ) σ)).trans ?_
  exact (den_rtOut (R₀ := C₀.datum f conj) (T := routeLifted C f conj s) lo tl loT hτ P (D₀Z z) un hcount (vZ z) κ
    hun hunlo hlo' hdl hmate hS' (𝕆 z) _ _ _ _ _).trans
    (den_tdHoutLR_identity (R₀ := C₀.datum f conj) (routeLifted C f conj s) readers hreaders un hun Wk.act
      (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) hunlo hS' (ℂ𝕆 z) I lo₀ table₀ Wk.ws couponOut cl tr
      trLabel hr' couponOutLₚ Wk.code lo P (act_one_of hτ.act hτ.mul) hrtD stripL (Or z) (Ir z) hO w ys off ρ σ)

/-- **The output of a word subdivision ends in the dual end of its oracle value** at the relifting algebra over the
datum and the retyping handle read at the expressions with mirrors (Lemmas 13.25 and 14.37): at a
strip coupon on the oracle value `x · y` whose entry `e` of the table of the datum has labels at the turns of the
oracle, followed by the tensor product of an identity, a child and an identity, on an input with the letters of the
source of the entry, with `x` and `y` within the target and the target the inputs of the two first factors and `y`,
the output of the subdivision ends in the untyped selected word of `y`. -/
theorem outOL_strip_dual_push (z : Fin N → Fin q)
    (hcpl : ∀ k g (su : SelWord (C.datum f conj)), su.letters = (C.datum f conj).signature.input k →
      (couponOut k g su).letters = (C.datum f conj).signature.output k)
    (hO : ∀ off, EvenProg.NoDupRef (Or z off)) {l : ℕ} {a b w₁ w₂ : ℕ × Bool}
    {Cc : CExpr (routeSignatureM C₀ f conj)} (hl : l ≠ trLabel) (hs : stripL l = true) (ys : List (Fin d')) (off : ℕ)
    (ρ : Equiv.Perm R) (σ : (𝔸 z).Sel) {x y : DecoSel (C.datum f conj) (C.datum f conj).Perms}
    (hOr : Or z off = .cat x y)
    {e : OExpr (C₀.datum f conj).signature ((portWordAt Wk.ws a).map lo₀) ((portWordAt Wk.ws b).map lo₀)}
    (he : table₀ l (portWordAt Wk.ws a) (portWordAt Wk.ws b) = some e)
    (hU : Expr.Untwisted (routeLifted C f conj s).σ e)
    {ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms (C.datum f conj).readerCount
      (LiftedLetters.typedImage I ρ e hU)}
    (hℓ : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU)
      (selTurns hr' (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) (Or z off))) = some ℓ)
    (hlet : TSel.letters ((𝔸 z).den σ) = (portWordAt Wk.ws a).map lo₀)
    (hxy : DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P) x +
      DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P) y ≤ (portWordAt Wk.ws b).length)
    (hgl : inLen Wk.ws (CExpr.identity (S := routeSignatureM C₀ f conj) w₁) + inLen Wk.ws Cc +
      (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) y).length =
        (portWordAt Wk.ws b).length) :
    ((𝔸 z).den (outOL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (𝔸 z) (ℍ z)
        (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) ys off ρ σ)).drop
      (((𝔸 z).den (outOL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (𝔸 z) (ℍ z)
        (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) ys off ρ σ)).length -
        (untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) y)).length) =
      untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) y) := by
  have hact1 : ∀ g, Wk.act 1 g = g := act_one_of hτ.act hτ.mul
  have hrtL := letters_den_retypeRef (R₀ := C₀.datum f conj) (T := routeLifted C f conj s) (hreaders := hreaders)
    (act := Wk.act) lo tl loT P (D₀Z z) un hcount (vZ z) κ hun hunlo hlo' hdl hmate
  obtain ⟨pre, hpre⟩ := tdHoutLR_strip_den (R₀ := C₀.datum f conj) (routeLifted C f conj s) readers hreaders un hun
    Wk.act (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) hunlo hS' (ℂ𝕆 z) I lo₀ table₀ Wk.ws couponOut cl
    tr trLabel hr' couponOutLₚ Wk.code lo P stripL (Or z) (Ir z) hO hl hs
    (ys.take (nVars (CExpr.table (S := routeSignatureM C₀ f conj) l a b))) off ρ σ hOr he hU hℓ
  have hlen := length_tdHoutLR_strip (R₀ := C₀.datum f conj) (routeLifted C f conj s) readers hreaders un hun Wk.act
    (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) hunlo hS' (ℂ𝕆 z) I lo₀ table₀ Wk.ws couponOut cl tr
    trLabel hr' couponOutLₚ Wk.code lo P hact1 hrtL hcpl stripL (Or z) (Ir z) hO hl hs
    (ys.take (nVars (CExpr.table (S := routeSignatureM C₀ f conj) l a b))) off ρ σ hOr he hU hℓ hlet hxy
  refine outOL_strip_suffix Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (𝔸 z) (ℍ z) ys off ρ σ pre _ ?_
    (den_pushHout_identity (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A)
      (readers := readers) (hreaders := hreaders) (Wk := Wk) (un := un) (hun := hun) (hunlo := hunlo) (lo := lo)
      (tl := tl) (P := P) (hmate := hmate) (hdl := hdl) (hS' := hS') (I := I) (lo₀ := lo₀) (table₀ := table₀)
      (couponOut := couponOut) (cl := cl) (tr := tr) (trLabel := trLabel) (hr' := hr') (stripL := stripL) (Or := Or)
      (Ir := Ir) (loT := loT) (hτ := hτ) (D₀Z := D₀Z) (hcount := hcount) (vZ := vZ) (κ := κ) (hlo' := hlo')
      (couponOutLₚ := couponOutLₚ) (z := z) (hO := hO) (w := w₂)) ?_
  · refine (congrArg (𝔸 z).den (congrFun (congrFun (congrFun (congrFun
      (pushHout_table (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A)
        (readers := readers) (hreaders := hreaders) (Wk := Wk) (un := un) (hun := hun) (hunlo := hunlo) (lo := lo)
        (tl := tl) (P := P) (hmate := hmate) (hdl := hdl) (hS' := hS') (I := I) (lo₀ := lo₀) (table₀ := table₀)
        (couponOut := couponOut) (cl := cl) (tr := tr) (trLabel := trLabel) (hr' := hr') (stripL := stripL)
        (Or := Or) (Ir := Ir) (loT := loT) (hτ := hτ) (D₀Z := D₀Z) (hcount := hcount) (vZ := vZ) (κ := κ)
        (hlo' := hlo') (couponOutLₚ := couponOutLₚ) (z := z) (l := l) (a := a) (b := b)) _) _) _) σ)).trans ?_
    exact (den_rtOut (R₀ := C₀.datum f conj) (T := routeLifted C f conj s) lo tl loT hτ P (D₀Z z) un hcount (vZ z) κ
      hun hunlo hlo' hdl hmate hS' (𝕆 z) _ _ _ _ _).trans hpre
  · have h := congrArg List.length hpre
    rw [hlen, List.length_append] at h
    have h2 : (untypeSel readers un hun
        (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) y)).length =
        (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) y).length := List.length_map _
    exact Nat.add_right_cancel (hgl.trans (h.trans (congrArg (pre.length + ·) h2)))

set_option hygiene false in
/-- The address of the typed copy of the node `j` at the lift of the key of a word subdivision. -/
local notation "𝕜𝕒" => typedAddr j (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o
  w.row.ρ)

include hunlo hmate hdl in
/-- **The premises of the word table of a word subdivision at its key, at the walk of the route in the relifting
algebra** (Lemmas 13.25, 14.32, 14.36 and 14.37): at a
walk whose selection algebras are the relifting algebras over the datum at the typed readings of the tuples (`hAL`)
and whose output handle retypes the outputs of the handle at the lifts of the nodes over the datum, read at the
expressions with mirrors (`hHout`), at a visit whose output selected word is that of its node, over the expansion with
unread rail caps of the table of the datum read over the datum with mirrors (`htab`), whose entries are untwisted,
where the condition of the walk over the datum holds at the strip coupon and the ports of the coupon are the enlarged
leg port and the far word
of the strip around it: the lift of the key types the node, the selected word of the copy carries every column as the
column map does, and the class lookup of the copy in the orientation `o` is the lift of the child. -/
theorem RouteStripRows.routeStripWord_key_relift {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
    {nextPort : Fin (2 * names.length) → List (Fin (2 * names.length)) → List (Fin (2 * names.length))}
    {gate : ∀ (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))),
      SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    {good : Fin (2 * names.length) → List (Fin (2 * names.length)) → Prop}
    {stripLen : CoreVisit.Of Wk → ℕ} {w : CoreVisit.Of Wk}
    {Rw : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id w}
    {Rc : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id
      (stripChildOf Wk w)}
    (hS : RouteStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id far dualL
      nextPort gate couponOutL good stripLen w Rw Rc)
    (loT : Letter → Fin (C.datum f conj).letters) {τ : Equiv.Perm R → Equiv.Perm (Σ s, Fin ((C.datum f conj).slots s))}
    (hτ : SlotTwist (routeLifted C f conj s) A Wk.act readers hreaders τ)
    (D₀Z : (Fin N → Fin q) → DecoReading (C₀.datum f conj))
    (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
    (vZ : (Fin N → Fin q) → ℕ → (C.datum f conj).Perms) (κ : ℕ → Equiv.Perm R)
    (hlo' : ∀ x l, loT (tl x l) = (routeLifted C f conj s).lo l (lo x))
    (couponOutLₚ : Equiv.Perm R → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers)
    (hAL : ∀ z, Wk.AL z = 𝔸 z) (hHout : ∀ z, HEq (Wk.HoutL z) (ℍ z))
    (hcpl : ∀ k g (su : SelWord (C.datum f conj)), su.letters = (C.datum f conj).signature.input k →
      (couponOut k g su).letters = (C.datum f conj).signature.output k)
    (hO : ∀ z off, EvenProg.NoDupRef (Or z off)) {l : ℕ} {a b w₁ w₂ : ℕ × Bool}
    {Cc : CExpr (routeSignatureM C₀ f conj)}
    (hnode : w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))
    (hl : l ≠ trLabel) (hs : stripL l = true)
    (hsv : ∀ z, D z → (Wk.AL z).den (w.sv z) =
      w.row.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z)
    (j : ℕ) (o b₁ : Bool)
    (hOr : P.len j ≠ 0 → ∀ z, ∃ (l₁ : Equiv.Perm R) (g₁ : (C.datum f conj).Perms),
      Or z w.row.off = .cat (.cat (.ref (typedAddr j l₁) g₁ b₁) (.lit []))
      (.cat (.ref (typedAddr j (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o
        w.row.ρ)) 1 o) (.lit [])))
    (table₀ₘ : ℕ → (u v : Word) → Option (OExpr (routeSignatureM C₀ f conj) (u.map lo₀) (v.map lo₀)))
    (htab : table₀ₘ = mirrorTable (R := C₀.datum f conj) lo₀ table₀)
    {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ}
    (hE : CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀ₘ) Wk.ws
      (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) = some (E, ps))
    {Ec : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {pc : List ℕ}
    (hEc : CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀ₘ) Wk.ws Cc = some (Ec, pc))
    (hRv : Rw.v = E.2.1) (hRc : Rc.v = Ec.2.1)
    (hsw : StripWords Wk.ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))))
    (hUt : ∀ l' (u v : Word) (e' : OExpr (C₀.datum f conj).signature (u.map lo₀) (v.map lo₀)),
      table₀ l' u v = some e' → Expr.Untwisted (routeLifted C f conj s).σ e')
    (hA1 : A 1 = 1)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords (datumExpansionAt (R := C₀.datum f conj) lo₀ hd₀ rail table₀)
      (letterCupOf (R := C₀.datum f conj) lo₀ hd₀) Wk.ws c)
    (hQt : ∀ z, D z → ∃ y, routeQt (R₀ := C₀.datum f conj) (routeLifted C f conj s) readers Wk.act
      (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) lo₀ hd₀ rail table₀ Wk.ws trLabel hr' Wk.code A lo'
      tl hrL wp (laws := laws) (mat := mat) (Or z) (Ir z) (.table l a b) y w.row.off w.row.ρ)
    {carries : Fin (routeSignatureM C₀ f conj).coupons → Bool} {island : CExpr (routeSignatureM C₀ f conj) → Bool}
    {v₀ : RowVisit (routeSignatureM C₀ f conj) (Equiv.Perm R) (Fin N → Fin q) (fun z => (Wk.AL z).Sel) d'}
    (hv : RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries island v₀ w.row)
    (hroot : ∃ E ps, CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀ₘ) Wk.ws v₀.node = some (E, ps))
    (hin₀ : ∀ z, D z → ∀ {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀ₘ) Wk.ws v₀.node = some (E, ps) →
        TSel.letters ((Wk.AL z).den (v₀.σ z)) = E.1)
    (hletv : ∀ v, RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries island v₀ v → ∀ z, D z →
      ∀ {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ},
        CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀ₘ) Wk.ws v.node = some (E, ps) →
          TSel.letters (v.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z) = E.2.1)
    {A₀ : ℕ} {Y : Word} (hsa : portWordAt Wk.ws a = enlargedLegWord A₀)
    (hsb : portWordAt Wk.ws b = Y ++ (enlargedLegWord A₀ ++ WordNode.dualWord Y))
    (hY : ((decoWordAt P j true).map Prod.fst).map lo = Y.map lo)
    (st : ℕ × ℕ → Equiv.Perm R × Fin (2 * names.length)) (tw : ℕ → Equiv.Perm R)
    (x₀ : DecoSel (C₀.datum f conj).withMirrors ℕ) (m₀ : ℕ) (ls : List (Equiv.Perm R)) (π : Equiv.Perm R)
    (hT : TypedSelL (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo st tw P
      (.cat x₀ (.ref j m₀ o)) ls)
    (hperm : wordPerm (routeLifted C f conj s).σ (decoSelLetters lo P (DecoSel.cat x₀ (.ref j m₀ o))) = π)
    (hrun : ls.take (decoSelLetters lo P (DecoSel.cat x₀ (.ref j m₀ o))).length =
      runLifts (π⁻¹ * w.row.ρ) ((decoSelLetters lo P (DecoSel.cat x₀ (.ref j m₀ o))).map (routeLifted C f conj s).σ))
    (htw : tw m₀ = 1)
    (hws : Wk.ws = eraseDecorated P) (hlo₀ : lo₀ = lo) (hw₂ : (portWordAt Wk.ws w₂).map lo₀ =
      (portWordAt Wk.ws (j, !o)).map lo₀)
    {un' : Letter → Fin (2 * names.length)} (hun' : ∀ x l, un' (tl x l) = lo x) :
    TypesNode (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo st tw P j
      (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o w.row.ρ) ∧
    (∀ z, D z → ∀ col,
      M.leftOf (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z)
          (.ref (typedAddr j (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o
            w.row.ρ)) 1 o)) col =
        stripColMap (M := M) s hreaders Wk id stripLen w z col) ∧
    tabNodeLift (routeLifted C f conj s).σ un' (typedDecoProgram (routeLifted C f conj s) lo tl P)
        (typedAddr j (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o w.row.ρ)) o
        w.row.ρ =
      (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w (.table l a b)
        (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))).row.ρ := by
  have hmv : ∀ z g l (τ' : (Wk.AL z).Sel), TSel.letters ((Wk.AL z).den ((Wk.AL z).move g l τ')) =
      TSel.letters ((Wk.AL z).den τ') := fun z g l τ' =>
    letters_den_moveSel (routeLifted C f conj s) readers hreaders (Wk.AL z) g l τ'
  subst htab
  obtain ⟨⟨exm, hem⟩, hE1⟩ := strip_table_of_expand (R := (C₀.datum f conj).withMirrors) lo₀ hd₀ rail
    (mirrorTable (R := C₀.datum f conj) lo₀ table₀) Wk.ws hE
  obtain ⟨ex, he, -⟩ := (mirrorTable_eq_some (R := C₀.datum f conj) lo₀ table₀ l _ _ exm).mp hem
  have hU := hUt _ _ _ ex he
  have hjw := strip_target_length hsa hsb P lo j true hY
  obtain ⟨hw₁', hw₂'⟩ := strip_outer_length hsw (P.len j) _ hjw rfl
  have hOr' : P.len j ≠ 0 → ∃ x y : DecoSel (C.datum f conj) (C.datum f conj).Perms,
      DecoSel.cat (.cat (.ref (typedAddr j (1 : Equiv.Perm R)) 1 b₁) (.lit [])) (.cat (.ref 𝕜𝕒 1 o) (.lit [])) =
        .cat x y ∧
      DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P) x = P.len j ∧
      DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P) y = P.len j ∧
      ∀ z, DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) y =
        DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) (.ref 𝕜𝕒 1 o) :=
    fun _ => stripValue_of_norm C f conj s C₀ lo tl P (fun z => 𝔻 z) hmate hdl (j := j) (o := o) (b₁ := b₁)
      (l₁ := 1) (ρ := w.row.ρ) (g₁ := 1) rfl
  refine RouteStripRows.routeStripWord_key_suffix C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D
    op un hun hunlo lo tl P (fun z => 𝔻 z) hmate hdl (fun _ => hlo') couponOutL
    (fun _ => DecoSel.cat (.cat (.ref (typedAddr j (1 : Equiv.Perm R)) 1 b₁) (.lit [])) (.cat (.ref 𝕜𝕒 1 o) (.lit [])))
    hS hnode j o hOr' ?_ hE hEc hRv hRc
    hsw hjw st tw x₀ m₀ ls π hT hperm hrun htw hws hlo₀ hw₂ hdl hun'
  intro z hz x y hOrxy hx hy
  obtain ⟨-, rfl⟩ := DecoSel.cat.inj hOrxy
  by_cases hj : P.len j = 0
  · have hy0 := List.eq_nil_of_length_eq_zero
      ((DecoSel.len_eq (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) _).symm.trans (hy.trans hj))
    rw [hy0]
    simp only [untypeSel, List.map_nil, List.length_nil, Nat.sub_zero, List.drop_length]
  obtain ⟨l₁, g₁, h⟩ := hOr hj z
  obtain ⟨xz, yz, hOrz, hxz, -, -⟩ := stripValue_of_norm C f conj s C₀ lo tl P (fun z => 𝔻 z) hmate hdl h
  obtain ⟨rfl, rfl⟩ := DecoSel.cat.inj (hOrz.symm.trans h)
  obtain ⟨yq, hq⟩ := hQt z hz
  obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp (routeQt_slotLabels_isSome (R₀ := C₀.datum f conj)
    (routeLifted C f conj s) readers hreaders Wk.act (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) I lo₀
    hd₀ rail table₀ Wk.ws trLabel hr' Wk.code A lo' tl hrL wp hA1 (act_one_of hτ.act hτ.mul) hwp (Or z) (Ir z) hq ex
    hU he)
  obtain ⟨σ', hσ'⟩ : ∃ σ' : (𝔸 z).Sel, HEq σ'
      ((Wk.AL z).move 1 (permLift (Wk.inProgram w.row.node) w.row.ρ) (w.row.σ z)) :=
    ⟨cast (congrArg LiftSelAlg.Sel (hAL z)) _, cast_heq _ _⟩
  have hden : (Wk.AL z).den (w.sv z) = (𝔸 z).den (outOL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (𝔸 z) (ℍ z)
      w.row.node (w.row.y z) w.row.off w.row.ρ σ') :=
    (hsv z hz).trans (den_outOL_algEq Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (hAL z) (hHout z) _ _ _ _ hσ'.symm)
  have hlet : TSel.letters ((𝔸 z).den σ') = (portWordAt Wk.ws a).map lo₀ := by
    have h1 : (𝔸 z).den σ' = (Wk.AL z).den ((Wk.AL z).move 1 (permLift (Wk.inProgram w.row.node) w.row.ρ) (w.row.σ z)) := by
      have key : ∀ {A₁ A₂ : LiftSelAlg (2 * names.length) readers (C.datum f conj).Perms (Equiv.Perm R)
          ((routeLifted C f conj s).moveSel readers hreaders)} (_ : A₁ = A₂) {σ₁ : A₁.Sel} {σ₂ : A₂.Sel},
          HEq σ₁ σ₂ → A₁.den σ₁ = A₂.den σ₂ := by
        intro A₁ A₂ hA σ₁ σ₂ h
        subst hA
        obtain rfl := eq_of_heq h
        rfl
      exact key (hAL z).symm hσ'
    rw [h1]
    refine (hmv z _ _ _).trans ((rowVisits_letters_in readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries
      island (datumExpansionAt lo₀ hd₀ rail (mirrorTable (R := C₀.datum f conj) lo₀ table₀)) D v₀ hroot hin₀ hletv hmv _
      hv z hz
      (by rw [hnode]; exact hE)).trans hE1)
  have hxy := strip_hxy _ hE _ _ (hxz.trans hw₁'.symm) (hy.trans hw₂'.symm)
  rw [hden, hnode]
  exact outOL_strip_dual_push (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A)
    (readers := readers) (hreaders := hreaders) (Wk := Wk) (un := un) (hun := hun) (hunlo := hunlo) (lo := lo)
    (tl := tl) (P := P) (hmate := hmate) (hdl := hdl) (hS' := hS') (I := I) (lo₀ := lo₀) (table₀ := table₀)
    (couponOut := couponOut) (cl := cl) (tr := tr) (trLabel := trLabel) (hr' := hr') (stripL := stripL) (Or := Or)
    (Ir := Ir) (loT := loT) (hτ := hτ) (D₀Z := D₀Z) (hcount := hcount) (vZ := vZ) (κ := κ) (hlo' := hlo')
    (couponOutLₚ := couponOutLₚ) (z := z) (hcpl := hcpl) (hO := hO z) (hl := hl) (hs := hs) (ys := w.row.y z)
    (off := w.row.off) (ρ := w.row.ρ) (σ := σ') (hOr := h) (he := he) (hU := hU) (hℓ := hℓ) (hlet := hlet)
    (hxy := hxy) (hgl := strip_hg _ (𝔻 z) hE _ (hy.trans hw₂'.symm))

end Key

end SymPlGH.Record.Direct
