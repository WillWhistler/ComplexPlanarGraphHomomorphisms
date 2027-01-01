module

public import SymPlGH.Even.Direct.Route.RouteSupportWalk
public import SymPlGH.Even.Direct.Route.RouteSupportRecord
public import SymPlGH.Even.Direct.Route.RouteRootAt

/-!
# The support of the record of the text at the root of the walk

Lemma 14.36: the support of the record is the support of the root row at the column of the root pair, and the record
of the text has a support witness on the tuples of its variables.

At a context whose walk is the walk of the text of its state, the record of the text on the code legs of the slots does
not vanish at a tuple exactly when, at the cast tuple, the tuple is in the domain of the walk, the support of the root
at the reading block holds and every label of the root is the label of its slot (`routeSupport_last`): the record is
the block record of the text at the cast tuple (`textBlockRecord_eq_blockRecord`), whose support is read at the root
(`RouteRootAt.supp_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

section Root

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
  (hq : (C.datum f conj).slotWidth ≤ q) (hrd : ∀ a, (C.datum f conj).readerCount a ≤ textLabelCount (C.datum f conj))
  (hrL : ∀ a, readers a ≤ textLabelCount (C.datum f conj)) (M : MoritaLines (C.datum f conj) laws)
  (τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t)))
  (X : CompressedExpansion (C₀.datum f conj).signature) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj))
  (Φ : Finset (C.datum f conj).sorts) (words : List GroupWordNode) (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)
  (wsOf : MacroState → WordProgram) (cOf : MacroState → CExpr (C₀.datum f conj).signature)
  {Context : Type} (st : Context → MacroState)
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL M τ
    X Asel Φ words op hop couponOutL carries island)
  (harity : ∀ x, textBlockArity C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) X wsOf cOf (st x) =
    ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
      (CExpr.selectOf X (RW x).ws (RW x).hE) j)

set_option hygiene false in
/-- The arity of the record of the text at a context. -/
local notation "𝔞" => fun x => textBlockArity C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) X wsOf cOf
  (st x)
set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The selection algebras at the cast tuples of a context. -/
local notation "𝔸" x => routeAL C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The oracle at the cast tuples of a context. -/
local notation "𝕆" x => routeO C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => RouteD C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The root at the cast tuples of a context. -/
local notation "ℝ" x => routeWalkRoot C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd
  hrL M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x

/-- **The record of the text does not vanish exactly at the tuples whose cast is in the domain, in the support of the
root at the reading block and with every label of the root at the label of its slot** (Lemma 14.36; the
field `last` of the fold): the record is the block record of the text at the cast tuple
(`textBlockRecord_eq_blockRecord`), read at the root of the walk (`RouteRootAt.supp_iff`). -/
theorem routeSupport_last (WL : WordLines M) (hsize : ∀ b, 0 < M.size b)
    (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
      (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k)
    (hact1 : ∀ t, act t 1 = 1) (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws)
    (hexp : ∀ x, CExpr.expandVars X (wsOf (st x)) (cOf (st x)) = CExpr.expandVars X (RW x).ws (RW x).c)
    (RR : ∀ x, RouteRootAt (RW x)) {r : ℕ} (hqr : q ≤ r) (dfl : Fin r) (x : Context)
    (z : Fin (textBlockArity C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) X wsOf cOf (st x)) → Fin q) :
    textBlockRecord C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A readers hreaders X wsOf cOf (st x)
        z ≠ 0 ↔
      (𝔻 x) z ∧ (ℝ x).suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) M.readingBlock
          z ∧
        ∀ i : Fin (C.datum f conj).slotWidth,
          (rootLabels hq hqr (topCL (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).c
            (List.ofFn ((RW x).cz ((𝕔 x) z))) 1)).getD i dfl = slotLabel hq hqr (slotOf (C.datum f conj) i) := by
  rw [textBlockRecord_eq_blockRecord C s C₀ laws hq A readers hreaders X wsOf cOf (st x) (hexp x) (RW x).hE
    (harity x) z]
  exact (RR x).supp_iff WL hsize hτ couponLetters hact1 hA hT hqr dfl ((𝕔 x) z)

end Root

end SymPlGH.Record.Direct
