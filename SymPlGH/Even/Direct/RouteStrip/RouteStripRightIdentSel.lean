module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeyRelift
public import SymPlGH.Even.Direct.RouteStrip.RouteStripHandleFacts
public import SymPlGH.Even.Direct.RouteStrip.RouteStripWordMap
public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleAt
public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleNil
public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeyOrReached
public import SymPlGH.Even.Direct.DecoSelMirrors
public import SymPlGH.Even.Direct.Typed.TypedAddrSelWord
public import SymPlGH.Even.Direct.Typed.TypedWordProgram
public import SymPlGH.Even.Direct.Route.RouteTermTables
public import SymPlGH.Even.Direct.Route.RouteStepFacts
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLiftedRows

/-!
# The selected word of the right outer identity of a word subdivision at the typed copy of its node

See Lemma 14.36 (the word tables at the visits: the word table of the right outer identity reads the typed copy of
the node of the strip in the orientation `false` under the member `1`) and Lemma 14.37, in the labelled frame of
Lemmas 13.19, 13.25 and 14.37.

The right outer identity of a word subdivision is read on the end of the output of its strip coupon, after the parts
read by the left outer identity and the child; the move by the unit keeps the selected word
(`RowVisit.outSel_strip_rightIdent_den`). At the walk of the route in the relifting algebra, on an oracle value `x · y`
whose two parts have the lengths of the two outer words, that end is the untyped selected word of `y`
(`den_strip_rest_push`, `routeStripRightIdent_out_den`). When `y` is the typed copy of the node `j` at a lift `μ` under
the unit read as its dual, the selected word of the right outer identity read at its left lift is that copy, the left
lift being the class lookup of the copy (`routeStripRightIdent_sel`). The port of the right outer identity is the dual
of the far word of the subdivision, so its left lift is that class lookup (`permLift_rightPort_tabNodeLift`); at every
reached word subdivision whose key lists a node `n` read forward and then as its dual, the selected word of the right
outer identity is the typed copy of `n` at `stripLift … false ρ` under the unit read as its dual
(`routeStripRightIdent_key_reached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

section RightDen

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (readers : Fin n → ℕ)
  {S : CouponSignature n} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}

namespace RowVisit

variable (v : RowVisit S H Z (fun z => (AL z).Sel) d) {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {C : CExpr S}

/-- **The output of the right outer identity of a word subdivision is the end of the output of its strip coupon on
its moved input** (Lemmas 13.25 and 14.37): when the move by the unit keeps the selected words and the right outer
identity keeps the selected word of its input, its output is the output of the strip coupon on the input of the
subdivision moved by the unit, without the parts read by the left outer identity and by the child. -/
theorem outSel_strip_rightIdent_den (hmv1 : ∀ (l : H) x, mv 1 l x = x) (z : Z)
    (hid : ∀ y' off' ρ' σ', (AL z).den (HoutL z (.identity w₂) y' off' ρ' σ') = (AL z).den σ') :
    (((v.compR code act inProgram outP ws AL HoutL (.table l a b) (.tensor (.identity w₁) (.tensor C
        (.identity w₂)))).tensorR ws AL (.identity w₁) (.tensor C (.identity w₂))).tensorR ws AL C
        (.identity w₂)).outSel readers code act inProgram outP ws AL HoutL z =
      (((AL z).den (HoutL z (.table l a b) ((v.y z).take (nVars (CExpr.table (S := S) l a b))) v.off v.ρ
        ((AL z).move 1 (permLift (inProgram (.table l a b)) v.ρ) (v.σ z)))).drop
          (inLen ws (CExpr.identity (S := S) w₁))).drop (inLen ws C) := by
  simp only [outSel, RowVisit.tensorR, RowVisit.compR, outOL]
  rw [hid, (AL z).den_move, hmv1, (AL z).den_drop, (AL z).den_drop]

end RowVisit

end RightDen

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)

section Port

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (P : DecoProgram)

/-- **The left lift of the right outer identity of a word subdivision is the class lookup of the typed copy of its
node read as its dual** (Lemmas 13.25, 14.36 and 14.37): when the source of the strip coupon is the
enlarged leg and its target the far word `Y`, the leg and the dual far word, and the node `j` reads forward the
letters of `Y`, the port of the right outer identity is the dual of `Y`, so its left lift from `ρ` is `ρ` moved forward
over the letters of `j`. -/
theorem permLift_rightPort_tabNodeLift (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {un : Letter → Fin R₀.letters}
    (hun : ∀ x l, un (tl x l) = lo x) {n : ℕ} {S : CouponSignature n} {ws : WordProgram} {l : ℕ}
    {a b w₁ w₂ : ℕ × Bool} {Cc : CExpr S}
    (hsw : StripWords ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))) {A₀ : ℕ}
    {Y : Word} (hsa : portWordAt ws a = enlargedLegWord A₀)
    (hsb : portWordAt ws b = Y ++ (enlargedLegWord A₀ ++ WordNode.dualWord Y)) (j : ℕ)
    (hY : ((decoWordAt P j true).map Prod.fst).map lo = Y.map lo) (μ ρ : H) :
    permLift (wordPerm T.σ ((portWordAt ws w₂).map lo)) ρ =
      tabNodeLift T.σ un (typedDecoProgram T lo tl P) (typedAddr j μ) false ρ := by
  obtain ⟨-, e2⟩ := stripOuter_of_ports hsw hsa hsb
  have hY' : tabNodeLetters lo P j = Y.map lo := by simpa [decoWordAt] using hY
  rw [tabNodeLift_typed_false T lo tl P un hmate hdual hun, e2, permLift,
    SymPlGH.Record.Direct.wordPerm_dualWord hmate, inv_inv, hY']

end Port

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

include hunlo hmate hdl in
/-- **The output of a strip coupon without the parts read by the left outer identity and the child is the untyped
selected word of the dual end of its oracle value** (Lemmas 13.25 and 14.37): at the relifting algebra
over the datum and the retyping handle read at the expressions with mirrors, at a strip coupon on the oracle value
`x · y` whose entry `e` of the table of the datum has labels at the turns of the oracle, on an input with the letters
of the source of the entry, with `x` and `y` within the target and the target the inputs of the left outer identity,
of the child and `y`. -/
theorem den_strip_rest_push
    (loT : Letter → Fin (C.datum f conj).letters) {τ : Equiv.Perm R → Equiv.Perm (Σ s, Fin ((C.datum f conj).slots s))}
    (hτ : SlotTwist (routeLifted C f conj s) A Wk.act readers hreaders τ)
    (D₀Z : (Fin N → Fin q) → DecoReading (C₀.datum f conj))
    (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
    (vZ : (Fin N → Fin q) → ℕ → (C.datum f conj).Perms) (κ : ℕ → Equiv.Perm R)
    (hlo' : ∀ x l, loT (tl x l) = (routeLifted C f conj s).lo l (lo x))
    (couponOutLₚ : Equiv.Perm R → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers)
    (z : Fin N → Fin q)
    (hcpl : ∀ k g (su : SelWord (C.datum f conj)), su.letters = (C.datum f conj).signature.input k →
      (couponOut k g su).letters = (C.datum f conj).signature.output k)
    (hO : ∀ off, EvenProg.NoDupRef (Or z off)) {l : ℕ} {a b w₁ : ℕ × Bool}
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
    (((𝔸 z).den ((ℍ z) (.table l a b) ys off ρ σ)).drop
        (inLen Wk.ws (CExpr.identity (S := routeSignatureM C₀ f conj) w₁))).drop (inLen Wk.ws Cc) =
      untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) y) := by
  have hact1 : ∀ g, Wk.act 1 g = g := act_one_of hτ.act hτ.mul
  have hrtL := letters_den_retypeRef (R₀ := C₀.datum f conj) (T := routeLifted C f conj s) (hreaders := hreaders)
    (act := Wk.act) lo tl loT P (D₀Z z) un hcount (vZ z) κ hun hunlo hlo' hdl hmate
  obtain ⟨pre, hpre⟩ := tdHoutLR_strip_den (R₀ := C₀.datum f conj) (routeLifted C f conj s) readers hreaders un hun
    Wk.act (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) hunlo hS' (ℂ𝕆 z) I lo₀ table₀ Wk.ws couponOut cl
    tr trLabel hr' couponOutLₚ Wk.code lo P stripL (Or z) (Ir z) hO hl hs ys off ρ σ hOr he hU hℓ
  have hlen := length_tdHoutLR_strip (R₀ := C₀.datum f conj) (routeLifted C f conj s) readers hreaders un hun Wk.act
    (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) hunlo hS' (ℂ𝕆 z) I lo₀ table₀ Wk.ws couponOut cl tr
    trLabel hr' couponOutLₚ Wk.code lo P hact1 hrtL hcpl stripL (Or z) (Ir z) hO hl hs ys off ρ σ hOr he hU hℓ hlet hxy
  have hS : (𝔸 z).den ((ℍ z) (.table l a b) ys off ρ σ) =
      List.append pre
        (untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) y)) := by
    refine (congrArg (𝔸 z).den (congrFun (congrFun (congrFun (congrFun
      (pushHout_table (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A)
        (readers := readers) (hreaders := hreaders) (Wk := Wk) (un := un) (hun := hun) (hunlo := hunlo) (lo := lo)
        (tl := tl) (P := P) (hmate := hmate) (hdl := hdl) (hS' := hS') (I := I) (lo₀ := lo₀) (table₀ := table₀)
        (couponOut := couponOut) (cl := cl) (tr := tr) (trLabel := trLabel) (hr' := hr') (stripL := stripL)
        (Or := Or) (Ir := Ir) (loT := loT) (hτ := hτ) (D₀Z := D₀Z) (hcount := hcount) (vZ := vZ) (κ := κ)
        (hlo' := hlo') (couponOutLₚ := couponOutLₚ) (z := z) (l := l) (a := a) (b := b)) _) _) _) σ)).trans ?_
    exact (den_rtOut (R₀ := C₀.datum f conj) (T := routeLifted C f conj s) lo tl loT hτ P (D₀Z z) un hcount (vZ z) κ
      hun hunlo hlo' hdl hmate hS' (𝕆 z) _ _ _ _ _).trans hpre
  have hpl : pre.length = inLen Wk.ws (CExpr.identity (S := routeSignatureM C₀ f conj) w₁) + inLen Wk.ws Cc := by
    have h := congrArg List.length hpre
    rw [hlen, List.length_append] at h
    simp only [untypeSel, List.length_map] at h
    omega
  have hdrop : ∀ {α : Type} (k : ℕ) (p u : List α), k = p.length → (List.append p u).drop k = u :=
    fun k p u hk => hk ▸ List.drop_left
  rw [hS, List.drop_drop]
  exact hdrop _ pre _ (by omega)

include hunlo hmate hdl in
/-- **The output of the right outer identity of a word subdivision in the relifting algebra is the untyped dual end of
its oracle value** (Lemmas 13.25, 14.36 and 14.37): at a walk whose algebras are the relifting
algebras at the typed readings of the tuples and whose output handle retypes the outputs of the handle at the lifts of
the nodes, at a word subdivision reached from a root whose input selections have the letters of its expansion, with the
strip words of its expansion, whose oracle value at the strip coupon is `x · y` with `x` and `y` of the lengths of the
two outer identities, the right outer identity outputs the untyped selected word of `y`. -/
theorem routeStripRightIdent_out_den {w : CoreVisit.Of Wk}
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
    (table₀ₘ : ℕ → (u v : Word) → Option (OExpr (routeSignatureM C₀ f conj) (u.map lo₀) (v.map lo₀)))
    (htab : table₀ₘ = mirrorTable (R := C₀.datum f conj) lo₀ table₀)
    {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ}
    (hE : CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀ₘ) Wk.ws
      (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) = some (E, ps))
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
          TSel.letters (v.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z) = E.2.1) :
    ∀ z, D z → ∀ x y : DecoSel (C.datum f conj) (C.datum f conj).Perms, Or z w.row.off = .cat x y →
      DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P) x = (portWordAt Wk.ws w₁).length →
      DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P) y = (portWordAt Wk.ws w₂).length →
      RowVisit.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL
        (((w.row.compR Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL (.table l a b) (.tensor (.identity w₁)
          (.tensor Cc (.identity w₂)))).tensorR Wk.ws Wk.AL (.identity w₁) (.tensor Cc (.identity w₂))).tensorR
          Wk.ws Wk.AL Cc (.identity w₂)) z =
      untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) y) := by
  intro z hz x y hOr hx hy
  subst htab
  obtain ⟨⟨exm, hem⟩, hE1⟩ := strip_table_of_expand (R := (C₀.datum f conj).withMirrors) lo₀ hd₀ rail
    (mirrorTable (R := C₀.datum f conj) lo₀ table₀) Wk.ws hE
  obtain ⟨ex, he, -⟩ := (mirrorTable_eq_some (R := C₀.datum f conj) lo₀ table₀ l _ _ exm).mp hem
  have hU := hUt _ _ _ ex he
  obtain ⟨yq, hq⟩ := hQt z hz
  obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp (routeQt_slotLabels_isSome (R₀ := C₀.datum f conj)
    (routeLifted C f conj s) readers hreaders Wk.act (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) I lo₀
    hd₀ rail table₀ Wk.ws trLabel hr' Wk.code A lo' tl hrL wp hA1 (act_one_of hτ.act hτ.mul) hwp (Or z) (Ir z) hq ex
    hU he)
  have key : ∀ {A₁ A₂ : LiftSelAlg (2 * names.length) readers (C.datum f conj).Perms (Equiv.Perm R)
      ((routeLifted C f conj s).moveSel readers hreaders)} (_ : A₁ = A₂) {σ₁ : A₁.Sel} {σ₂ : A₂.Sel},
      HEq σ₁ σ₂ → A₁.den σ₁ = A₂.den σ₂ := by
    intro A₁ A₂ hA σ₁ σ₂ h
    subst hA
    obtain rfl := eq_of_heq h
    rfl
  obtain ⟨σ', hσ'⟩ : ∃ σ' : (𝔸 z).Sel, HEq σ'
      ((Wk.AL z).move 1 (permLift (Wk.inProgram (.table l a b)) w.row.ρ) (w.row.σ z)) :=
    ⟨cast (congrArg LiftSelAlg.Sel (hAL z)) _, cast_heq _ _⟩
  have hlet : TSel.letters ((𝔸 z).den σ') = (portWordAt Wk.ws a).map lo₀ := by
    rw [key (hAL z).symm hσ']
    refine (letters_den_moveSel (routeLifted C f conj s) readers hreaders (Wk.AL z) _ _ _).trans
      ((rowVisits_letters_in readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries
      island (datumExpansionAt lo₀ hd₀ rail (mirrorTable (R := C₀.datum f conj) lo₀ table₀)) D v₀ hroot hin₀ hletv
      (fun z g l τ' => letters_den_moveSel (routeLifted C f conj s) readers hreaders (Wk.AL z) g l τ') _ hv z hz
      (by rw [hnode]; exact hE)).trans hE1)
  have hD := den_strip_rest_push C f conj s laws C₀ A readers hreaders Wk un hun hunlo lo tl P hmate hdl hS' I lo₀
    table₀ couponOut cl tr trLabel hr' stripL Or Ir loT hτ D₀Z hcount vZ κ hlo' couponOutLₚ z hcpl (hO z) hl hs
    ((w.row.y z).take (nVars (CExpr.table (S := routeSignatureM C₀ f conj) l a b))) w.row.off w.row.ρ σ' hOr he hU
    hℓ hlet (strip_hxy _ hE x y hx hy) (strip_hg _ (𝔻 z) hE y hy)
  have hid : ∀ y' off' ρ' σ'', (Wk.AL z).den (Wk.HoutL z (.identity w₂) y' off' ρ' σ'') = (Wk.AL z).den σ'' := by
    intro y' off' ρ' σ''
    obtain ⟨σ₃, h₃⟩ : ∃ σ₃ : (𝔸 z).Sel, HEq σ₃ σ'' := ⟨cast (congrArg LiftSelAlg.Sel (hAL z)) _, cast_heq _ _⟩
    have h1 := den_outOL_algEq Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (hAL z) (hHout z) (.identity w₂) y' off' ρ'
      h₃.symm
    exact h1.trans ((den_pushHout_identity (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A)
      (readers := readers) (hreaders := hreaders) (Wk := Wk) (un := un) (hun := hun) (hunlo := hunlo) (lo := lo)
      (tl := tl) (P := P) (hmate := hmate) (hdl := hdl) (hS' := hS') (I := I) (lo₀ := lo₀) (table₀ := table₀)
      (couponOut := couponOut) (cl := cl) (tr := tr) (trLabel := trLabel) (hr' := hr') (stripL := stripL) (Or := Or)
      (Ir := Ir) (loT := loT) (hτ := hτ) (D₀Z := D₀Z) (hcount := hcount) (vZ := vZ) (κ := κ) (hlo' := hlo')
      (couponOutLₚ := couponOutLₚ) (z := z) (hO := hO z) (w := w₂) (ys := y')
      (off := off') (ρ := ρ') (σ := σ₃)).trans (key (hAL z).symm h₃))
  rw [RowVisit.outSel_strip_rightIdent_den readers w.row (l := l) (a := a) (b := b) (w₁ := w₁) (w₂ := w₂) (C := Cc)
    (fun l' x' => (routeLifted C f conj s).moveSel_one readers hreaders l' x') z hid]
  have h1 : (Wk.AL z).den (Wk.HoutL z (.table l a b)
      ((w.row.y z).take (nVars (CExpr.table (S := routeSignatureM C₀ f conj) l a b))) w.row.off w.row.ρ
      ((Wk.AL z).move 1 (permLift (Wk.inProgram (.table l a b)) w.row.ρ) (w.row.σ z))) =
      (𝔸 z).den ((ℍ z) (.table l a b)
        ((w.row.y z).take (nVars (CExpr.table (S := routeSignatureM C₀ f conj) l a b))) w.row.off w.row.ρ σ') :=
    den_outOL_algEq Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (hAL z) (hHout z) (.table l a b) _ w.row.off w.row.ρ
      hσ'.symm
  rw [h1]
  exact hD

set_option hygiene false in
/-- The left lift of the right outer identity of the word subdivision `w`. -/
local notation "𝕣" => permLift (Wk.outP (.identity w₂)) w.row.ρ

include hunlo hmate hdl in
/-- **The selected word of the right outer identity of a word subdivision at its left lift is the typed copy of its
node read as its dual** (Lemmas 13.19, 13.25, 14.36 and 14.37): under the premises of
`routeStripRightIdent_out_den`, at a word subdivision whose oracle value at the strip coupon ends with the typed copy of
the node `j` at a lift `μ` under the unit read as its dual, after a part of the length of the left outer word, whose
node `j` has the length of the right outer word and whose right outer identity has as left lift the class lookup of
that copy, the selected word of the right outer identity read at its left lift is that copy. -/
theorem routeStripRightIdent_sel {w : CoreVisit.Of Wk}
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
    (table₀ₘ : ℕ → (u v : Word) → Option (OExpr (routeSignatureM C₀ f conj) (u.map lo₀) (v.map lo₀)))
    (htab : table₀ₘ = mirrorTable (R := C₀.datum f conj) lo₀ table₀)
    {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ}
    (hE : CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀ₘ) Wk.ws
      (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) = some (E, ps))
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
    {un' : Letter → Fin (2 * names.length)} (hun' : ∀ x l, un' (tl x l) = lo x) (j : ℕ) (μ : Equiv.Perm R)
    (hOr : ∀ z, D z → ∃ x : DecoSel (C.datum f conj) (C.datum f conj).Perms,
      Or z w.row.off = .cat x (.cat (.ref (typedAddr j μ) 1 false) (.lit [])) ∧
        DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P) x = (portWordAt Wk.ws w₁).length)
    (hy : P.len j = (portWordAt Wk.ws w₂).length)
    (hlift : 𝕣 = tabNodeLift (routeLifted C f conj s).σ un' (typedDecoProgram (routeLifted C f conj s) lo tl P)
      (typedAddr j μ) false μ) :
    ∀ z, D z →
      (routeLifted C f conj s).selWord readers hreaders
        (RowVisit.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL
          (((w.row.compR Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL (.table l a b) (.tensor (.identity w₁)
            (.tensor Cc (.identity w₂)))).tensorR Wk.ws Wk.AL (.identity w₁) (.tensor Cc (.identity w₂))).tensorR
            Wk.ws Wk.AL Cc (.identity w₂)) z) 𝕣 =
        DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) (.ref (typedAddr j μ) 1 false) := by
  intro z hz
  obtain ⟨x, hOrz, hx⟩ := hOr z hz
  have hylen : DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P)
      (DecoSel.cat (R := C.datum f conj) (G := (C.datum f conj).Perms) (.ref (typedAddr j μ) 1 false) (.lit [])) =
      (portWordAt Wk.ws w₂).length := by
    simp only [DecoSel.len, List.length_nil, add_zero]
    exact (len_typedAddr_deco (routeLifted C f conj s) lo tl P hmate hdl _ _).trans hy
  rw [routeStripRightIdent_out_den C f conj s laws C₀ A readers hreaders Wk D un hun hunlo lo tl P hmate hdl hS' I lo₀
    table₀ couponOut cl tr trLabel hr' stripL Or Ir hd₀ rail lo' hrL wp loT hτ D₀Z hcount vZ κ hlo' couponOutLₚ hAL
    hHout hcpl hO hnode hl hs table₀ₘ htab hE hUt hA1 hwp hQt hv hroot hin₀ hletv z hz x _ hOrz hx hylen, hlift]
  have hcat : untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z)
      (DecoSel.cat (R := C.datum f conj) (G := (C.datum f conj).Perms) (.ref (typedAddr j μ) 1 false) (.lit []))) =
      untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z)
        (.ref (typedAddr j μ) 1 false)) := by
    simp only [DecoSel.den, List.append_nil]
  rw [hcat]
  exact selWord_untypeSel_den_typedAddr_false (R₀ := C₀.datum f conj) (routeLifted C f conj s) readers hreaders un hun
    lo tl P (𝔻 z) hmate hdl hlo' hunlo hun' j μ 1

include hunlo hmate hdl in
/-- **The selected word of the right outer identity of every reached word subdivision, from its split strip value**
(Lemmas 13.19, 13.25, 14.36 and 14.37): under the premises of `routeStripRightIdent_sel` on the
algebras, the handle and the letters of the visits reached from a root (`hroot`, `hin₀`, `hletv`, `hRV`), at every
reached word subdivision whose key lists a node `n` read forward and then as its dual, with the facts of its split
strip value (`StripKeyRelift`) at a key of the kind `3` (`hKR`), the oracle of the walk read at each tuple as the typed
oracle over the split table at the values of that tuple (`hOrT`, `hvalZ`), its strip words (`hsw`), the condition
`routeQt` at its strip coupon (`hQt`) and its ports with the far word of `n` (`hports`), when the identities output
the permutation of the letters of their ports (`hWo`): the left lift of the right outer identity is the class lookup
of the typed copy of `n` at `stripLift … false ρ` read as its dual, and the selected word of the right outer identity
read at that lift is that copy under the unit. -/
theorem routeStripRightIdent_key_reached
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
    (hO : ∀ z off, EvenProg.NoDupRef (Or z off))
    (hUt : ∀ l' (u v : Word) (e' : OExpr (C₀.datum f conj).signature (u.map lo₀) (v.map lo₀)),
      table₀ l' u v = some e' → Expr.Untwisted (routeLifted C f conj s).σ e')
    (hA1 : A 1 = 1)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords (datumExpansionAt (R := C₀.datum f conj) lo₀ hd₀ rail table₀)
      (letterCupOf (R := C₀.datum f conj) lo₀ hd₀) Wk.ws c)
    (table₀ₘ : ℕ → (u v : Word) → Option (OExpr (routeSignatureM C₀ f conj) (u.map lo₀) (v.map lo₀)))
    (htab : table₀ₘ = mirrorTable (R := C₀.datum f conj) lo₀ table₀)
    (st : ℕ × ℕ → Equiv.Perm R × Fin (2 * names.length)) (tw : ℕ → Equiv.Perm R)
    (htr : ∀ l, stripL l = true → l ≠ trLabel)
    {leafL : ℕ → Bool} {nC : ℕ} {carriesW : Fin (routeSignatureM C₀ f conj).coupons → Bool}
    (p₀ : CoreVisit.Of Wk × ℕ × ℕ) (Tm : List (ℕ × DecoSel (C₀.datum f conj).withMirrors ℕ))
    (Xk : CompressedExpansion (C₀.datum f conj).signature) (hXlo : Xk.letterOf = lo) (wsK : WordProgram)
    (wpK : CExpr (C₀.datum f conj).signature → List ℕ)
    (hreaders₀ : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) =
      (C₀.datum f conj).readerCount a)
    (valZ : (Fin N → Fin q) → ℕ → (C.datum f conj).Perms) (cK : CExpr (C₀.datum f conj).signature)
    (Tmb : List (ℕ × DecoSel (C₀.datum f conj) ℕ)) (hTm : Tm = turnsToMirrors Tmb)
    (hKR : ∀ (valK : ℕ → (C.datum f conj).Perms), valK 0 = 1 → ∀ w tv st' l a b rest n,
      CoreReachedAt Wk Ev leafL nC carriesW p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) rest → stripL l = true →
      (Tmb.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) →
      StripKeyRelift (routeLifted C f conj s) Xk wsK wpK hreaders₀ P st tw stripL trLabel Tmb valK cK w.row.ρ
        w.row.off n ∧ (wordKinds stripL trLabel cK).getD w.row.off 0 = 3)
    (hvalZ : ∀ z, valZ z 0 = 1)
    (hOrT : ∀ w tv st' l a b rest, CoreReachedAt Wk Ev leafL nC carriesW p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) rest → stripL l = true → ∀ z, Or z w.row.off =
        tdOracleL (routeLifted C f conj s) Xk.letterOf hreaders₀ P
          (tableOracle (normTurns P.len (wordKinds stripL trLabel cK) Tmb) (valZ z))
          (slotLiftsC (routeLifted C f conj s) Xk wsK wpK (EvenProg.outPC (routeLifted C f conj s) Xk wsK) 1 cK)
          w.row.off)
    (hE : ∀ w tv st' l a b w₁ Cc w₂, CoreReachedAt Wk Ev leafL nC carriesW p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      ∃ (E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v) (ps : List ℕ),
        CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀ₘ) Wk.ws
          (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) = some (E, ps))
    (hsw : ∀ w tv st' l a b w₁ Cc w₂, CoreReachedAt Wk Ev leafL nC carriesW p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      StripWords Wk.ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))))
    (hQt : ∀ w tv st' l a b w₁ Cc w₂, CoreReachedAt Wk Ev leafL nC carriesW p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      ∀ z, D z → ∃ y, routeQt (R₀ := C₀.datum f conj) (routeLifted C f conj s) readers Wk.act
        (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) lo₀ hd₀ rail table₀ Wk.ws trLabel hr' Wk.code A
        lo' tl hrL wp (laws := laws) (mat := mat) (Or z) (Ir z) (.table l a b) y w.row.off w.row.ρ)
    {carries : Fin (routeSignatureM C₀ f conj).coupons → Bool} {island : CExpr (routeSignatureM C₀ f conj) → Bool}
    {v₀ : RowVisit (routeSignatureM C₀ f conj) (Equiv.Perm R) (Fin N → Fin q) (fun z => (Wk.AL z).Sel) d'}
    (hroot : ∃ E ps, CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀ₘ) Wk.ws v₀.node = some (E, ps))
    (hin₀ : ∀ z, D z → ∀ {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀ₘ) Wk.ws v₀.node = some (E, ps) →
        TSel.letters ((Wk.AL z).den (v₀.σ z)) = E.1)
    (hletv : ∀ v, RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries island v₀ v → ∀ z, D z →
      ∀ {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ},
        CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀ₘ) Wk.ws v.node = some (E, ps) →
          TSel.letters (v.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z) = E.2.1)
    (hRV : ∀ w tv st' l a b w₁ Cc w₂, CoreReachedAt Wk Ev leafL nC carriesW p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries island v₀ w.row)
    (hports : ∀ w tv st' l a b w₁ Cc w₂ n, CoreReachedAt Wk Ev leafL nC carriesW p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      (Tm.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) →
      ∃ (A₀ : ℕ) (Y : Word), portWordAt Wk.ws a = enlargedLegWord A₀ ∧
        portWordAt Wk.ws b = Y ++ (enlargedLegWord A₀ ++ WordNode.dualWord Y) ∧
        ((decoWordAt P n true).map Prod.fst).map lo = Y.map lo)
    {un' : Letter → Fin (2 * names.length)} (hun' : ∀ x l, un' (tl x l) = lo x)
    (hWo : ∀ q', Wk.outP (.identity q') = wordPerm (routeLifted C f conj s).σ ((portWordAt Wk.ws q').map lo)) :
    ∀ w tv st' l a b w₁ Cc w₂ n, CoreReachedAt Wk Ev leafL nC carriesW p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      (Tm.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) →
      permLift (Wk.outP (.identity w₂)) w.row.ρ =
          tabNodeLift (routeLifted C f conj s).σ un' (typedDecoProgram (routeLifted C f conj s) lo tl P)
            (typedAddr n (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P n false
              w.row.ρ)) false w.row.ρ ∧
        ∀ z, D z →
          (routeLifted C f conj s).selWord readers hreaders
            (RowVisit.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL
              (((w.row.compR Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL (.table l a b)
                (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))).tensorR Wk.ws Wk.AL (.identity w₁)
                (.tensor Cc (.identity w₂))).tensorR Wk.ws Wk.AL Cc (.identity w₂)) z)
            (permLift (Wk.outP (.identity w₂)) w.row.ρ) =
            DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z)
              (.ref (typedAddr n (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P n
                false w.row.ρ)) 1 false) := by
  subst hXlo
  intro w tv st' l a b w₁ Cc w₂ n hR hnode hs hlk
  have hlkb : (Tmb.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) := by
    rw [hTm] at hlk
    exact (getD_lookup_turnsToMirrors_iff Tmb w.row.off n).mp hlk
  obtain ⟨E, ps, hE'⟩ := hE w tv st' l a b w₁ Cc w₂ hR hnode hs
  obtain ⟨A₀, Y, hsa, hsb, hY⟩ := hports w tv st' l a b w₁ Cc w₂ n hR hnode hs hlk
  have hsw' := hsw w tv st' l a b w₁ Cc w₂ hR hnode hs
  have hjw := strip_target_length hsa hsb P Xk.letterOf n true hY
  obtain ⟨hw₁', hw₂'⟩ := strip_outer_length hsw' (P.len n) _ hjw rfl
  have hsome : Tmb.lookup w.row.off = some (.cat (.ref n 0 true) (.ref n 0 false)) := by
    cases h : Tmb.lookup w.row.off with
    | none => rw [h] at hlkb; simp at hlkb
    | some σ => rw [h] at hlkb; exact congrArg some hlkb
  have hlift : permLift (Wk.outP (.identity w₂)) w.row.ρ =
      tabNodeLift (routeLifted C f conj s).σ un' (typedDecoProgram (routeLifted C f conj s) Xk.letterOf tl P)
        (typedAddr n (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) Xk.letterOf P n false
          w.row.ρ)) false w.row.ρ := by
    rw [hWo]
    exact permLift_rightPort_tabNodeLift (R₀ := C₀.datum f conj) (routeLifted C f conj s) Xk.letterOf tl P hmate hdl
      hun' hsw' hsa hsb n hY _ _
  refine ⟨hlift, ?_⟩
  by_cases hn : P.len n = 0
  · intro z hz
    obtain ⟨-, hk3⟩ := hKR (valZ z) (hvalZ z) w tv st' l a b
      (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) n hR hnode hs hlkb
    have hO0 := tdOracleL_normTurns_strip_nil (routeLifted C f conj s) Xk.letterOf hreaders₀ P Tmb
      (wordKinds stripL trLabel cK) (valZ z) (hvalZ z)
      (slotLiftsC (routeLifted C f conj s) Xk wsK wpK (EvenProg.outPC (routeLifted C f conj s) Xk wsK) 1 cK)
      w.row.off n hlkb hk3 hn
    have hOrz := (hOrT w tv st' l a b (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) hR hnode hs z).trans hO0
    have hxl : DecoSel.len (typedDecoProgram (routeLifted C f conj s) Xk.letterOf tl P)
        (DecoSel.lit (R := C.datum f conj) (G := (C.datum f conj).Perms) []) = (portWordAt Wk.ws w₁).length := by
      simp only [DecoSel.len, List.length_nil]
      omega
    have hyl : DecoSel.len (typedDecoProgram (routeLifted C f conj s) Xk.letterOf tl P)
        (DecoSel.cat (R := C.datum f conj) (G := (C.datum f conj).Perms)
          (.ref (typedAddr n (1 : Equiv.Perm R)) 1 true)
          (.cat (.ref (typedAddr n (1 : Equiv.Perm R)) 1 false) (.lit []))) = (portWordAt Wk.ws w₂).length := by
      simp only [DecoSel.len, List.length_nil, add_zero,
        len_typedAddr_deco (routeLifted C f conj s) Xk.letterOf tl P hmate hdl]
      omega
    rw [routeStripRightIdent_out_den C f conj s laws C₀ A readers hreaders Wk D un hun hunlo Xk.letterOf tl P hmate hdl
      hS' I lo₀ table₀ couponOut cl tr trLabel hr' stripL Or Ir hd₀ rail lo' hrL wp loT hτ D₀Z hcount vZ κ hlo'
      couponOutLₚ hAL hHout hcpl hO hnode (htr l hs) hs table₀ₘ htab hE' hUt hA1 hwp
      (hQt w tv st' l a b w₁ Cc w₂ hR hnode hs) (hRV w tv st' l a b w₁ Cc w₂ hR hnode hs) hroot hin₀ hletv z hz _ _
      hOrz hxl hyl]
    have hy0 : untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLifted C f conj s) Xk.letterOf tl P)
        (𝔻 z) (DecoSel.cat (R := C.datum f conj) (G := (C.datum f conj).Perms)
          (.ref (typedAddr n (1 : Equiv.Perm R)) 1 true)
          (.cat (.ref (typedAddr n (1 : Equiv.Perm R)) 1 false) (.lit [])))) = [] := by
      refine List.eq_nil_of_length_eq_zero ?_
      rw [untypeSel, List.length_map, ← DecoSel.len_eq, hyl]
      omega
    have hl0 : DecoSel.den (typedDecoProgram (routeLifted C f conj s) Xk.letterOf tl P) (𝔻 z)
        (.ref (typedAddr n (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) Xk.letterOf P
          n false w.row.ρ)) 1 false) = [] := by
      refine List.eq_nil_of_length_eq_zero ?_
      rw [← DecoSel.len_eq]
      simp only [DecoSel.len]
      exact (len_typedAddr_deco (routeLifted C f conj s) Xk.letterOf tl P hmate hdl _ _).trans hn
    rw [hy0, hl0]
    rfl
  refine routeStripRightIdent_sel C f conj s laws C₀ A readers hreaders Wk D un hun hunlo Xk.letterOf tl P hmate hdl
    hS' I lo₀ table₀ couponOut cl tr trLabel hr' stripL Or Ir hd₀ rail lo' hrL wp loT hτ D₀Z hcount vZ κ hlo'
    couponOutLₚ hAL hHout hcpl hO hnode (htr l hs) hs table₀ₘ htab hE' hUt hA1 hwp
    (hQt w tv st' l a b w₁ Cc w₂ hR hnode hs) (hRV w tv st' l a b w₁ Cc w₂ hR hnode hs) hroot hin₀ hletv hun' n
    (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) Xk.letterOf P n false w.row.ρ)
    (fun z _ => ?_) hw₂'.symm hlift
  obtain ⟨⟨-, -, hP1, hR1⟩, hk3⟩ := hKR (valZ z) (hvalZ z) w tv st' l a b
    (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) n hR hnode hs hlkb
  have hlk' : (normTurns P.len (wordKinds stripL trLabel cK) Tmb).lookup w.row.off =
      some (.cat (.cat (.ref n 0 true) (.lit [])) (.cat (.ref n 0 false) (.lit []))) := by
    rw [lookup_normTurns, hsome, hk3, Option.map_some, normAt_strip, stripNorm_pair P.len n 0 hn]
  have hO' := tdOracleL_tableOracle_stripAt (routeLifted C f conj s) Xk.letterOf hreaders₀ P hmate
    (normTurns P.len (wordKinds stripL trLabel cK) Tmb) (valZ z) (hvalZ z)
    (slotLiftsC (routeLifted C f conj s) Xk wsK wpK (EvenProg.outPC (routeLifted C f conj s) Xk wsK) 1 cK)
    w.row.off n hlk' w.row.ρ 1 (by simpa [decoSelLetters] using hP1) (by simpa [decoSelLetters] using hR1) hn
  refine ⟨.cat (.ref (typedAddr n ((1 : Equiv.Perm R)⁻¹ * w.row.ρ)) 1 true) (.lit []),
    (hOrT w tv st' l a b (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) hR hnode hs z).trans (hO'.trans rfl), ?_⟩
  simp only [DecoSel.len, List.length_nil, add_zero]
  exact (len_typedAddr_deco (routeLifted C f conj s) Xk.letterOf tl P hmate hdl _ _).trans hw₁'.symm

end Key

end SymPlGH.Record.Direct
