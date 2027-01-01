module

public import SymPlGH.Even.Direct.Route.RouteTermSegRootIn

/-!
# The hypotheses of the invariant at the root of the walk of a text at the nodes

The proof of Lemma 14.36, with Lemmas 14.24 and 14.37.

The hypotheses of the invariant at the root of the walk of a text at a context and four cast tuples that concern the
nodes of the walk (`RouteTermSegRootH`): the inputs of the oracle at the four tuples, a condition at every node implying
the condition of the walk under which the leaf handles keep the letters of the words, the typing of the table of
turns, the lifts of the word nodes and the permutations of the strips, at given turn coordinates, values of the table
at the four tuples with their twists, table of turns and leaf flags. With the other hypotheses they give
`RouteTermSegRootIn` (`RouteTermSegRootIn.ofH`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity.Structured

section RootJ

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws) {q : ℕ}
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  (hq : (C.datum f conj).slotWidth ≤ q) {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d)
  (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (M : MoritaLines (C.datum f conj) laws)
  (τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t)))
  (lo₀ : Letter → Fin (C₀.datum f conj).letters)
  (hd₀ : ∀ a, lo₀ (dualLetter a) = (C₀.datum f conj).dual (lo₀ a)) (rail : Letter → Bool)
  (table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map lo₀) (v.map lo₀)))
  (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj))
  (Φ : Finset (C.datum f conj).sorts) (words : List GroupWordNode) (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)
  {Context : Type} (arity : Context → ℕ)
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ
    (datumExpansionAt lo₀ hd₀ rail table₀) Asel Φ words op hop
    couponOutL carries island)
  (harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
    (CExpr.selectOf (datumExpansionAt lo₀ hd₀ rail table₀) (RW x).ws (RW x).hE) j)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (hop' : TwistOperation ((C.datum f conj).sortFrame hq Finset.univ) op)
  (matH : ∀ k, Matrix (WordIdx (routeLiftedU C f conj s C₀).dim ((C₀.datum f conj).signature.output k))
    (WordIdx (routeLiftedU C f conj s C₀).dim ((C₀.datum f conj).signature.input k)) L.K)

set_option hygiene false in
/-- The expansion over the datum with unread rail caps. -/
local notation "𝕏" => datumExpansionAt lo₀ hd₀ rail table₀
set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ 𝕏 Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The root at the cast tuples of a context. -/
local notation "ℝ" x => routeWalkRoot C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ 𝕏 Asel Φ words op
  hop couponOutL carries island arity RW harity x

variable {lawsH : (C.datum f conj).Laws} (tl : Letter → Equiv.Perm V → Letter)
  (loT : Letter → Fin (C.datum f conj).letters) (un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters)
  (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (hlo : ∀ y l, loT (tl y l) = (routeLiftedU C f conj s C₀).lo l ((datumExpansionAt lo₀ hd₀ rail table₀).letterOf y))
  (hdual : ∀ y l, tl (dualLetter y)
    ((routeLiftedU C f conj s C₀).σ ((datumExpansionAt lo₀ hd₀ rail table₀).letterOf y) * l) = dualLetter (tl y l))
  (hmate : ∀ y, (routeLiftedU C f conj s C₀).σ ((datumExpansionAt lo₀ hd₀ rail table₀).letterOf (dualLetter y)) =
    ((routeLiftedU C f conj s C₀).σ ((datumExpansionAt lo₀ hd₀ rail table₀).letterOf y))⁻¹)
  (hunlo : ∀ l a, un ((routeLiftedU C f conj s C₀).lo l a) = a)
  (hS : (routeLiftedU C f conj s C₀).ActsOnSorts readers hreaders act)
  (st : Context → ℕ × ℕ → Equiv.Perm V × Fin (C₀.datum f conj).letters) (tw : Context → ℕ → Equiv.Perm V)
  (Γ : Context → Subgroup ((C.datum f conj).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm V))
  (pv : (x : Context) → RouteTuples C f conj s laws C₀ hq (datumExpansionAt lo₀ hd₀ rail table₀) (RW x).ws (RW x).hE →
    ℕ →
    (C.datum f conj).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm V)
  (P : Context → DecoProgram)
  (D₀ : (x : Context) → RouteTuples C f conj s laws C₀ hq (datumExpansionAt lo₀ hd₀ rail table₀) (RW x).ws (RW x).hE →
    DecoReading (C₀.datum f conj))
  (κ : Context → ℕ → Equiv.Perm V) (I : (routeLiftedU C f conj s C₀).CouponImage matH)
  (couponOut : Fin (C.datum f conj).signature.coupons → (C.datum f conj).Perms → SelWord (C.datum f conj) →
    SelWord (C.datum f conj))
  (cl : ℕ → Fin (C.datum f conj).letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (stripL : ℕ → Bool)
  (Or Ir : (x : Context) → (Fin (arity x) → Fin q) → ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)

set_option hygiene false in
/-- The typed program at a context. -/
local notation "ℙ𝕋" x:max => typedDecoProgram (routeLiftedU C f conj s C₀) (𝕏).letterOf tl (P x)

set_option hygiene false in
/-- The typed reading at a cast tuple of a context. -/
local notation "𝔻𝕋" x:max a:max => tdReading (D₀ x ((𝕔 x) a)) loT un hcount (fun h => (pv x ((𝕔 x) a) h).left)
  (P x) act (κ x)

set_option hygiene false in
/-- The references of the typed reading at a cast tuple of a context. -/
local notation "ℍℂ" x:max a:max => refCons_typed (routeLiftedU C f conj s C₀) un (𝕏).letterOf tl (P x) (𝔻𝕋 x a) hmate
  hdual (tdReading_lo_typed (𝕏).letterOf tl loT (P x) un hcount (κ x) (D₀ x ((𝕔 x) a))
    (fun h => (pv x ((𝕔 x) a) h).left) hlo) hunlo

set_option hygiene false in
/-- The condition of the walk at the typed datum at a cast tuple of a context. -/
local notation "ℚ" x:max a:max => routeQt (routeLiftedU C f conj s C₀) readers act (ℙ𝕋 x) (𝔻𝕋 x a) lo₀ hd₀ rail table₀
  (RW x).ws trLabel hrd code A loT tl hrL wp (laws := lawsH) (mat := matH) (Or x a) (Ir x a)


/-- **The hypotheses of the invariant at the root of the walk of a text at the nodes**
(Lemmas 14.24, 14.36 and 14.37): the
hypotheses `hIr`, `Qx`, `hQR`, `hleafLet`, `htyped`, `hnl`, `hperm`, `hfit` of
`RouteTermSegRootIn` at the turn coordinates `wp`, the values `po` with the twists `two`, the table of turns `turns`
and the leaf flags `isLeaf`. -/
structure RouteTermSegRootH (x : Context) (zs : Fin 4 → Fin (arity x) → Fin q)
    (wp : CExpr (C₀.datum f conj).signature → List ℕ) (po : Fin 4 → ℕ → (C.datum f conj).Perms ⋊[actHom hτ.act
        hτ.mul] Equiv.Perm V)
    (two : ℕ → Equiv.Perm V) (turns : List (ℕ × DecoSel (C₀.datum f conj) ℕ)) (isLeaf : ℕ → Bool) : Type 1 where
  hIr : ∀ (w w' : Fin 4) (off i : ℕ) (g : (C.datum f conj).Perms) (fb : Bool), Ir x (zs w) off = .ref i g fb → ∃ g', Ir
    x (zs w') off = .ref i g' fb
  Qx : Fin 4 → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V → Prop
  hQR : ∀ w t y off ρ, Qx w t y off ρ → (ℚ x (zs w)) t y off ρ
  hleafLet : ∀ w, ∀ t, IsLeafC t → ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ}, CExpr.expandVars
    𝕏 (RW x).ws t = some (E, ps) → ∀ (y : List (Fin d)) (off : ℕ) (ρ : Equiv.Perm V) (σ : (liftSelTyped (routeLiftedU C
    f conj s C₀) readers hreaders un hun act (ℙ𝕋 x) (𝔻𝕋 x (zs w)) hunlo hS (ℍℂ x (zs w))).Sel), Qx w t y off ρ →
    ((liftSelTyped (routeLiftedU C f conj s C₀) readers hreaders un hun act (ℙ𝕋 x) (𝔻𝕋 x (zs w)) hunlo hS (ℍℂ x (zs
    w))).den σ).map Sigma.fst = E.1 → ((liftSelTyped (routeLiftedU C f conj s C₀) readers hreaders un hun act (ℙ𝕋 x) (𝔻𝕋
    x (zs w)) hunlo hS (ℍℂ x (zs w))).den (tdHoutLR (routeLiftedU C f conj s C₀) readers hreaders un hun act (ℙ𝕋 x) (𝔻𝕋
    x (zs w)) hunlo hS (ℍℂ x (zs w)) I lo₀ table₀ (RW x).ws couponOut cl tr trLabel hrd couponOutL code (𝕏).letterOf (P
    x) (laws := lawsH) stripL (Or x (zs w)) (Ir x (zs w)) t y off ρ σ)).map Sigma.fst = E.2.1
  htyped : TypedRefsL (routeLiftedU C f conj s C₀) (𝕏).letterOf (st x) two (P x) turns (slotLiftsC (routeLiftedU C f
    conj s C₀) 𝕏 (RW x).ws wp (RW x).outP 1 (RW x).c) (RW x).c
  hnl : WordNodesFit (routeLiftedU C f conj s C₀) 𝕏 (RW x).ws (RouteNodeLifts (routeLiftedU C f conj s C₀) 𝕏 (RW x).ws
    wp (P x) turns (fun h => (po 0 h).left) isLeaf) 1 (RW x).c 0
  hperm : WordNodesFit (routeLiftedU C f conj s C₀) 𝕏 (RW x).ws (fun _ J off => isStripT stripL trLabel J = true →
    wordPerm (routeLiftedU C f conj s C₀).σ (decoSelLetters (𝕏).letterOf (P x) ((turns.lookup off).getD (.lit []))) =
    (RW x).outP J) 1 (RW x).c 0
  hfit : ∀ w, NodesFit (RW x).outP (Qx w) (RW x).c (List.ofFn ((RW x).cz ((𝕔 x) (zs w)))) 0 1

/-- **The hypotheses of the invariant at the root of the walk of a text from those at the nodes** and the others. -/
def RouteTermSegRootIn.ofH {x : Context} {zs : Fin 4 → Fin (arity x) → Fin q}
    (houtPC : (RW x).outP = EvenProg.outPC (routeLiftedU C f conj s C₀) 𝕏 (RW x).ws)
    (hoff₀ : (RW x).off₀ = 0)
    (hd' : ∀ a, loT (dualLetter a) = (C.datum f conj).dual (loT a))
    {loN : ℕ → Letter → Fin (C.datum f conj).letters}
    {tp : Letter → ℕ → Fin (C.datum f conj).signature.coupons}
    {tin : ∀ y N, (C.datum f conj).signature.input (tp y N) = [loN N y, cl N]}
    {tout : ∀ y N, (C.datum f conj).signature.output (tp y N) = [cl (tr y N), loN N y]}
    {capG : ∀ (N : ℕ) (y : Letter), OExpr (C.datum f conj).signature [loN N y, loN (tr y N) (dualLetter y)] []}
    {Qn : Letter → Prop}
    (natural : ∀ y, Qn y → ∀ N, (C.datum f conj).NaturalCoupon lawsH (tp y N))
    (htrans : ∀ (a b : ℕ × Bool) (e : OExpr (C₀.datum f conj).signature ((portWordAt (RW x).ws a).map lo₀) ((portWordAt
      (RW x).ws b).map lo₀)), table₀ trLabel (portWordAt (RW x).ws a) (portWordAt (RW x).ws b) = some e → ∀ (ρ :
      Equiv.Perm V) (hU : Expr.Untwisted (routeLiftedU C f conj s C₀).σ e) (i : ℕ) (fb : Bool), pw (eraseDecorated (ℙ𝕋
      x)) i (!fb) = typedWordAt (routeLiftedU C f conj s C₀) lo₀ tl (portWordAt (RW x).ws a) (leftLift (routeLiftedU C f
      conj s C₀).σ ((portWordAt (RW x).ws a).map lo₀) ρ) → TransportNodeT loT hd' (ℙ𝕋 x) loN cl tr tp tin tout capG Qn i
      (!fb) ⟨_, _, LiftedLetters.typedImage I ρ e hU⟩)
    (hA1 : A 1 = 1)
    (hact : ∀ g, act 1 g = g)
    (wp : CExpr (C₀.datum f conj).signature → List ℕ)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords 𝕏 (letterCupOf lo₀ hd₀) (RW x).ws c)
    (htabU : ∀ l u v e, table₀ l u v = some e → Expr.Untwisted (routeLiftedU C f conj s C₀).σ e)
    (hreaders₀ : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = (C₀.datum f
      conj).readerCount a)
    (po : Fin 4 → ℕ → (C.datum f conj).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm V)
    (two : ℕ → Equiv.Perm V)
    (hΓo : ∀ w h, po w h ∈ Γ x)
    (hpvro : ∀ w h, (po w h).right = two h)
    (hpv4o : ∀ h, Comm4 hτ hq hop' fun w => po w h)
    (htp : ∀ (p : ℕ × Bool) (u : Equiv.Perm V), TypesPort (routeLiftedU C f conj s C₀) (𝕏).letterOf (st x) two (P x) p u
      → TypesPort (routeLiftedU C f conj s C₀) (𝕏).letterOf (st x) (tw x) (P x) p u)
    (turns : List (ℕ × DecoSel (C₀.datum f conj) ℕ))
    (isLeaf : ℕ → Bool)
    (hleaf : ∀ l, isLeaf l = true → stripL l = false)
    (hOr : ∀ w off, off < nWord (RW x).c → Or x (zs w) off = tdOracleL (routeLiftedU C f conj s C₀) (𝕏).letterOf
      hreaders₀ (P x) (tableOracle turns fun h => (po w h).left) (slotLiftsC (routeLiftedU C f conj s C₀) 𝕏 (RW x).ws wp
      (RW x).outP 1 (RW x).c) off)
    (H : RouteTermSegRootH C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ lo₀ hd₀ rail table₀ Asel Φ
      words op hop couponOutL carries island arity RW harity hτ matH tl loT un hcount hun hlo hdual hmate hunlo hS st pv
      P D₀ κ I couponOut cl tr trLabel stripL Or Ir x zs wp po two turns isLeaf (lawsH := lawsH)) :
    RouteTermSegRootIn C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ lo₀ hd₀ rail table₀ Asel Φ words op
      hop couponOutL carries island arity RW harity hτ hop' matH tl loT un hcount hun hlo hdual hmate hunlo hS st tw Γ
      pv P D₀ κ I couponOut cl tr trLabel stripL Or Ir x zs (lawsH := lawsH) :=
  { houtPC := houtPC, hoff₀ := hoff₀, hd' := hd', loN := loN, tp := tp, tin := tin, tout := tout, capG := capG, Qn :=
    Qn, natural := natural, htrans := htrans, hA1 := hA1, hact := hact, wp := wp, hwp := hwp, htabU := htabU, hreaders₀
    := hreaders₀, po := po, two := two, hΓo := hΓo, hpvro := hpvro, hpv4o := hpv4o, htp := htp, turns := turns, isLeaf
    := isLeaf, hleaf := hleaf, hOr := hOr, hIr := H.hIr, Qx := H.Qx, hQR := H.hQR, hleafLet := H.hleafLet, htyped :=
    H.htyped, hnl := H.hnl, hperm := H.hperm, hfit := H.hfit }

end RootJ

end SymPlGH.Record.Direct
