module

public import SymPlGH.Even.Direct.Route.RouteOkSegP
public import SymPlGH.Even.Direct.RouteStrip.RouteStripSupParts
public import SymPlGH.Evaluation.Odd.Record.ReadingFibres
/-!
# The ok fibres of the transports of the walk at the directions read at the transports

Lemma 14.36, with the quotient lemma (Lemma 12.4).

The ok fibres of the transports of the walk (`routeOkSeg_hFO`) at the directions `dirTr` gated by the test `trProgram` of
the transports of the walk, with the supports of the bent strips (`stripSupFrProgram`) in the further definitions: the
directions agree with those of the walk at the transports of the walk, where the test passes; the labels read the
directions and the supports are the parts of the domain where the directions are defined, both only at the tokens
passing the test (`routeOkSeg_hFO_tr`). With the directions read off the labels of the directions at the columns reached
at the lift of the frame of the token (`dirOfLab`), these come from the labels at the transports of the walk and at the
tokens passing the test (`routeOkSeg_hFO_lab`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity.Structured

section Words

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
  (WL : WordLines M) (hsize : ∀ b, 0 < M.size b)
  (hA : TwistLaws (C.datum f conj) A act) (hT : TwistsLetters A (routeLifted C f conj s) laws)
  (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA1 : A 1 = 1)
  (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  {dual : Fin (2 * names.length) → Fin (2 * names.length)} (hL : (routeLifted C f conj s).TotalLines M dual)
  {r₀ : ℕ}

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
/-- The output handles at the cast tuples of a context. -/
local notation "ℍ" x => routeHoutL C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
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
set_option hygiene false in
/-- The visible classes of the reached pairs of the route. -/
local notation "𝒱" => (routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).visibleReached readers hreaders M hA hT hL

variable (hpos : ∀ a, 0 < readers a) (hcount : ∀ x, 0 < (C.datum f conj).readerCount x)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (hΦall : ∀ x, (C.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
    (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k)
  (hact1 : ∀ t, act t 1 = 1) (hR : TwistsReaders A (routeLifted C f conj s) readers hreaders)
  (lab : (x : Context) → ℕ → (Fin (𝔞 x) → Fin q) → Fin r₀) (pre : Context → FoldDefs r₀)
  (idxIn idxOut : Context → ℕ → Fin M.blocks → Fin (𝒱).classes → ℕ)

set_option hygiene false in
/-- The visited nodes of the walk at the tuples of the route. -/
local notation "𝕌" x => RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
  (RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE) (fun z => ((RW x).AL z).Sel)
  (textLabelCount (C.datum f conj))

section OkSegment

variable {E : Type} {eE : BitEncoding E} (eH : BitEncoding (Equiv.Perm V)) {A' : Type} {eA' : BitEncoding A'}
  (toksP : Program E (List A') eE (listBitEncoding eA'))
  (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE CompileProg.NB) CompileProg.NB)
  (jBP ℓP : Program (E × (ℕ × (ℕ × ℕ))) ℕ (keyInBits eE) CompileProg.NB)
  (frP : Program (E × ℕ) (ℕ × ℕ × Equiv.Perm V × Equiv.Perm V) (prodBitEncoding eE CompileProg.NB) (tokFrameBits eH))
  (okvProgram : Program (E × ((ℕ × ℕ × Equiv.Perm V × Equiv.Perm V) × (ℕ × ℕ × ℕ))) Bool (okvInBits eH eE) CompileProg.BB)
  (eOf : Context → E) (b₀ : Context → ℕ) {nP : ℕ} (dS : ℕ)

variable (enc : Fin (nP + 1) → Fin r₀) (pre₀ rest : Context → FoldDefs r₀) (trLabel : ℕ)
  (mT : Context → CExpr (C₀.datum f conj).signature → ℕ)
  (okT : ∀ x (v₁ : 𝕌 x), Fin M.blocks → Fin (mT x v₁.node) → Fin nP → Prop)
  (dirv : ∀ x, (𝕌 x) → Fin M.blocks → RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → Fin (nP + 1))
  (dirT : (x : Context) → ℕ → ℕ → (Fin (𝔞 x) → Fin q) → Fin (nP + 1))

end OkSegment

end Words

end SymPlGH.Record.Direct
