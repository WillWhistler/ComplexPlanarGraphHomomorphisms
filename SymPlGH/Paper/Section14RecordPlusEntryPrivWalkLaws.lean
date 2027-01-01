module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkConds
public import SymPlGH.Even.Direct.Route.RouteLeafFits

/-!
# The laws of the walk of an entry of `D⁺` through its private expression (Lemma 14.37)

At the conditions of the walk of the private expression (`privQn`, `privQo`), the strips of the island data keep their
outputs on their strip oracle values (`privHstrip`, from `routeStrips_keep_oracle`). With the facts of the typed datum
asked by the walk (`PlusTransportFacts`):

* the laws of the walk at the typed datum hold at `privQn` with no strip coupon and every leaf read by the programs at
  the lifts outside the island cores, and at `privQo` inside them (`privTDWalkLaws`);
* at a leaf whose condition of the outputs holds the handle at the lifts, retyped at the right lift, outputs the output
  selection at the lifts of the expansion (`privHout`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Laws

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)} {L : ExactFieldPresentation} [StarRing L.K]
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (C.datum f conj).Laws}
  {C₀ : EvenDatumCore K' e names dimOf} {Bm : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {M : MoritaLines (C.datum f conj) laws} {rail : Letter → Bool}
  {table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo))}
  {Tr : ReplayTable L.K} {NT : NodeTables (C₀.datum f conj).signature} {states : Set MacroState}
  (D : RouteIslandC C₀ C f conj s laws Bm M rail table₀ Tr NT states)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  (un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters)
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (PT : DecoProgram) (DT : DecoReading (C.datum f conj)) (hunlo : ∀ l a, un ((routeLiftedU C f conj s C₀).lo l a) = a)
  (hS : (routeLiftedU C f conj s C₀).ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : (C.datum f conj).Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    (routeLiftedU C f conj s C₀).word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un)
      (refLift (routeLiftedU C f conj s C₀) un PT DT a b))
  (I : (routeLiftedU C f conj s C₀).CouponImage (routeMat C₀ f conj))
  (hd₀ : ∀ a, C₀.lo (dualLetter a) = (C₀.datum f conj).dual (C₀.lo a)) (ws : WordProgram)
  (couponOut : Fin (C.datum f conj).signature.coupons → (C.datum f conj).Perms → SelWord (C.datum f conj) →
    SelWord (C.datum f conj))
  (cl : ℕ → Fin (C.datum f conj).letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ}
  (hr : ∀ a, (C.datum f conj).readerCount a ≤ d)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers) (code : (C.datum f conj).Perms ↪ Fin d)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (lo' : Letter → Fin (C.datum f conj).letters) (tl : Letter → Equiv.Perm V → Letter) (hrL : ∀ a, readers a ≤ d)
  (wp : CExpr (C₀.datum f conj).signature → List ℕ)
  (Or Ir : ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)

set_option hygiene false in
local notation "TT" => routeLiftedU C f conj s C₀
set_option hygiene false in
local notation "XE" => datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail table₀
set_option hygiene false in
local notation "AL" => liftSelTyped (routeLiftedU C f conj s C₀) readers hreaders un hun act
  PT DT hunlo hS hcons

include D in
/-- **The strips of the private expression keep their outputs on their strip oracle values**: at a strip
table of the island data where `privQS` holds (`routeStrips_keep_oracle`). -/
theorem privHstrip
    (couponLetters : ∀ k g (su : SelWord (C.datum f conj)), su.letters = (C.datum f conj).signature.input k →
      (couponOut k g su).letters = (C.datum f conj).signature.output k) :
    ∀ t y off ρ, privQS D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir t y off ρ →
      ∀ σ : (AL).Sel, ∀ l a b, t = .table l a b → l ≠ trLabel → D.stripL l = true →
      ∀ e₀ (hU : Expr.Untwisted (TT).σ e₀) ℓ, table₀ l (portWordAt ws a) (portWordAt ws b) = some e₀ →
      SelWord.letters (DecoSel.den PT DT σ.1) =
        (TT).word ((portWordAt ws a).map C₀.lo) (leftLift (TT).σ ((portWordAt ws a).map C₀.lo) ρ) →
      slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e₀ hU) (selTurns hr (DecoSel.den PT DT (Or off))) =
        some ℓ →
      DecoSel.den PT DT (stripOutT PT (Or off) (outSel couponOut (LiftedLetters.typedImage I ρ e₀ hU) ℓ
        (DecoSel.den PT DT σ.1))) =
        outSel couponOut (LiftedLetters.typedImage I ρ e₀ hU) ℓ (DecoSel.den PT DT σ.1) := by
  intro t y off ρ hq σ l a b ht hl hsl e₀ hU ℓ he hlet hℓ
  have hs : routeStripOracle D ws trLabel PT DT Or ρ t off := hq.2 (by subst ht; trivial)
  exact routeStrips_keep_oracle (PT := PT) (DT := DT) D I hr couponOut couponLetters ws trLabel Or t off ρ hs l a b ht
    hl hsl e₀ hU ℓ he hℓ _ hlet

variable {D readers hreaders un hun act PT DT hunlo hS hcons I hd₀ ws couponOut cl tr trLabel hr couponOutL code A lo'
  tl hrL wp}

/-- **The laws of the walk of the private expression**: at
`privQn` with no strip coupon and every leaf read by the programs at the lifts outside the island cores, and at
`privQo` at the nodes of the cores, the handle at the lifts retyped at the right lift (`routeQt_tdWalkLaws`, the strips
keeping their outputs by `privHstrip`). -/
theorem privTDWalkLaws
    (F : PlusTransportFacts (laws := laws) (T := TT) (readers := readers) (hreaders := hreaders) (act := act)
      (PT := PT) (I := I) (lo₀ := C₀.lo) (table₀ := table₀) (ws := ws) (couponOut := couponOut) (cl := cl) (tr := tr)
      (trLabel := trLabel) (couponOutL := couponOutL) (A := A) (lo' := lo') (tl := tl))
    (Or Ir : ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords XE (letterCupOf (R := C₀.datum f conj) C₀.lo hd₀) ws c)
    (loW : Letter → Fin (C₀.datum f conj).letters) (P : DecoProgram)
    (hrtD : ∀ (l : Equiv.Perm V) (σ : DecoSel (C.datum f conj) (C.datum f conj).Perms), EvenProg.NoDupRef σ →
      untypeSel readers un hun (DecoSel.den PT DT (retypeRef TT readers hreaders un hun act PT DT loW P l σ)) =
        untypeSel readers un hun (DecoSel.den PT DT σ))
    (hrtL : ∀ (l : Equiv.Perm V) (σ : DecoSel (C.datum f conj) (C.datum f conj).Perms), EvenProg.NoDupRef σ →
      SelWord.letters (DecoSel.den PT DT (retypeRef TT readers hreaders un hun act PT DT loW P l σ)) =
        (TT).word ((untypeSel readers un hun (DecoSel.den PT DT σ)).map Sigma.fst) l) :
    TDWalkLaws TT readers hreaders un hun act PT DT hunlo hS hcons loW P hrtD XE ws (EvenProg.inPC TT XE ws)
      (EvenProg.outPC TT XE ws)
      (fun t y off ρ σ => rtR TT readers hreaders un hun act PT DT hunlo hS hcons loW P ρ
        (tdHoutLR laws TT readers hreaders un hun act PT DT hunlo hS hcons I C₀.lo table₀ ws couponOut cl tr trLabel
          hr couponOutL code loW P D.stripL Or Ir t y off ρ σ))
      (fun t y off ρ => privQn D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir t y off ρ ∧
        isStripT D.stripL trLabel t = false ∧ TDLeafOK trLabel t)
      (privQo D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp un Or Ir) :=
  TDWalkLaws.mono (routeQt_tdWalkLaws TT readers hreaders un hun act PT DT hunlo hS hcons I C₀.lo hd₀ rail table₀ ws
    couponOut cl tr trLabel hr couponOutL code A lo' tl hrL wp F.hd' F.hlo F.hmate F.hdual F.hcup F.couponLetters F.hco
    F.hcoL F.hA1 F.hact F.htabU F.forcedT F.natural F.keeps F.htrans Or Ir hwp loW P hrtD hrtL D.stripL
    (fun _ _ _ _ h => h.1) (privHstrip D readers hreaders un hun act PT DT hunlo hS hcons I hd₀ ws couponOut trLabel hr
      code A lo' tl hrL wp Or Ir F.couponLetters) (Qt := privQS D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL
        wp Or Ir) (fun _ _ _ _ h => h))
    (fun _ _ _ _ h => h.1.1) (fun _ _ _ _ h => h.1)

/-- **At a leaf of the private expression the handle at the lifts, retyped at the right lift, outputs the output
selection at the lifts of the expansion** (the field `hout` of the walk): the condition of
the outputs gives `privQS` at the leaf (`routeQt_hout`, `den_rtR`). -/
theorem privHout
    (F : PlusTransportFacts (laws := laws) (T := TT) (readers := readers) (hreaders := hreaders) (act := act)
      (PT := PT) (I := I) (lo₀ := C₀.lo) (table₀ := table₀) (ws := ws) (couponOut := couponOut) (cl := cl) (tr := tr)
      (trLabel := trLabel) (couponOutL := couponOutL) (A := A) (lo' := lo') (tl := tl))
    (Or Ir : ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords XE (letterCupOf (R := C₀.datum f conj) C₀.lo hd₀) ws c)
    (loW : Letter → Fin (C₀.datum f conj).letters) (P : DecoProgram)
    (hrtD : ∀ (l : Equiv.Perm V) (σ : DecoSel (C.datum f conj) (C.datum f conj).Perms), EvenProg.NoDupRef σ →
      untypeSel readers un hun (DecoSel.den PT DT (retypeRef TT readers hreaders un hun act PT DT loW P l σ)) =
        untypeSel readers un hun (DecoSel.den PT DT σ))
    (hrtL : ∀ (l : Equiv.Perm V) (σ : DecoSel (C.datum f conj) (C.datum f conj).Perms), EvenProg.NoDupRef σ →
      SelWord.letters (DecoSel.den PT DT (retypeRef TT readers hreaders un hun act PT DT loW P l σ)) =
        (TT).word ((untypeSel readers un hun (DecoSel.den PT DT σ)).map Sigma.fst) l)
    {Qw : CExpr (C₀.datum f conj).signature → (decoAlg PT DT).Sel → Prop} :
    ∀ (c : CExpr (C₀.datum f conj).signature), IsLeafC c → ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v}
      {ps : List ℕ}, CExpr.expandVars XE ws c = some (E, ps) →
      ∀ (ρ : Equiv.Perm V) (ℓ : Expr.Labels (C.datum f conj).Perms readers E.2.2) (y : List (Fin d)) (off : ℕ),
      (C.datum f conj).LiftConsistentNode laws (TT).dim (TT).σ ((TT).passage laws) (routeMat C₀ f conj) A act readers
        ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps y → OracleFits wp (decoAlg PT DT) Or Qw c off →
      Agrees code hrL E.2.2 ℓ (wordCoords ws XE wp c) (oracleTurns hr (decoAlg PT DT) Or c off) →
      ∀ (σ : (AL).Sel) (tu : List (Σ a : Fin (C₀.datum f conj).letters, Fin (readers a))), (AL).den σ = tu →
      tu.map Sigma.fst = E.1 →
      TDOutOK TT readers hreaders un hun act PT DT hunlo hS hcons loW P hrtD XE ws (EvenProg.outPC TT XE ws)
        (fun t y off ρ => privQn D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir t y off ρ ∧
          isStripT D.stripL trLabel t = false ∧ TDLeafOK trLabel t)
        (privQo D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp un Or Ir) c y off ρ σ →
      (AL).den (rtR TT readers hreaders un hun act PT DT hunlo hS hcons loW P ρ
        (tdHoutLR laws TT readers hreaders un hun act PT DT hunlo hS hcons I C₀.lo table₀ ws couponOut cl tr trLabel
          hr couponOutL code loW P D.stripL Or Ir c y off ρ σ)) =
        (TT).outSelL readers hreaders couponOutL ρ E.2.2 ℓ tu := by
  intro c hc E ps hE ρ ℓ y off h₁ h₂ h₃ h₄ σ tu h₅ h₆ hOI
  subst h₅
  have hq : privQS D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir c y off ρ :=
    (NodesFit.here _ c y off ρ hOI.2.2 hc).elim (fun h => h.1.1) (fun h => h.1)
  have h1 := routeQt_hout TT readers hreaders un hun act PT DT hunlo hS hcons I C₀.lo hd₀ rail table₀ ws couponOut cl
    tr trLabel hr couponOutL code A lo' tl hrL wp F.hd' F.hlo F.hmate F.hdual F.hcup F.couponLetters F.hco F.hcoL F.hA1
    F.hact F.htabU F.forcedT F.natural F.keeps F.htrans Or Ir hwp loW P hrtD hrtL D.stripL (fun _ _ _ _ h => h.1)
    (privHstrip D readers hreaders un hun act PT DT hunlo hS hcons I hd₀ ws couponOut trLabel hr code A lo' tl hrL wp
      Or Ir F.couponLetters) c hc hE ρ ℓ y off h₁ h₂ h₃ h₄ σ h₆
    ⟨nodesFit_of_isLeaf _ c hc y off ρ hq, hOI.2.1⟩
  exact (den_rtR TT readers hreaders un hun act PT DT hunlo hS hcons loW P F.hact hrtD ρ _).trans h1

end Laws

end SymPlGH.Paper.Section14Record
