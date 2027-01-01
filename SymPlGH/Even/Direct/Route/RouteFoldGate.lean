module

public import SymPlGH.Even.Direct.Route.RouteSupportData
public import SymPlGH.Evaluation.Summation.EqGateFold

/-!
# The domain of the fold of the support at the route cut by equalities of labels

Lemma 14.36 (the relations of the fold live on `Z_*`), with the quotient lemma of
Lemma 12.4.

The domain of the walk at the cast tuples cut by the equalities `lab (2k) = lab (2k + 1)`, `k` running over the entries
of a program of the context, is a domain of the fold (`RouteFoldDom.ofGate`): it is preserved when the labels combine
on the domain of the walk (`gateDom_preserved`), its frame is printed by the fold of its definitions over the frame of
the domain of the walk (`gateFrameProgram`, `gateFrame_for`), and it contains the support of the record of the text when the
support satisfies the equalities. Labels of the tuples of the text are read at the cast tuples
(`RouteFoldDom.ofGateText`), in particular the labels read by the query of the gate itself (`RouteFoldDom.ofQuery`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity.Structured
open SymPlGH.Record (RecordFrameCode RecordFrameFor recordFrameCodeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (SubAt permsBits)
open SymPlGH.Core (LabelCongruence)

section Data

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
  (bits : BitEncoding Context) {r₀ : ℕ} (hqr : q ≤ r₀) (dfl : Fin r₀)
  {E A' : Type} (eE : BitEncoding E) (eA : BitEncoding A')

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

/-- **The domain of the walk cut by equalities of labels is a domain of the fold** (Section 12): at the labels
`lab`, combining on the domain of the walk and read by `query` there, and the entries `esP` (one equality `lab (2k) =
lab (2k + 1)` for each), when the support of the record of the text in the domain of the walk satisfies the
equalities (`hsupp`); its frame is the fold of the definitions of the equalities over the frame `domP` of the domain
of the walk. -/
def RouteFoldDom.ofGate [NeZero q] (fallback : Fin q) (hmal : IsMalTsev op)
    (domP : Program Context (RecordFrameCode q) bits (recordFrameCodeBits q))
    (hdomFor : ∀ x, RecordFrameFor (𝔻 x) (domP.run x))
    (lab : (x : Context) → ℕ → (Fin (𝔞 x) → Fin q) → Fin q) {E : Type} (eE : BitEncoding E)
    (esP : Program Context (List E) bits (listBitEncoding eE))
    (query : Program ((Context × ℕ) × List (Fin q)) (Fin q)
      (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding q))) (finBitEncoding q))
    (hcomb : ∀ x, ∀ l < 2 * (esP.run x).length, ∀ z₁ z₂ z₃, (𝔻 x) z₁ → (𝔻 x) z₂ → (𝔻 x) z₃ →
      lab x l (fun i => op (z₁ i) (z₂ i) (z₃ i)) = op (lab x l z₁) (lab x l z₂) (lab x l z₃))
    (hread : ∀ x, ∀ l < 2 * (esP.run x).length, ∀ a, (𝔻 x) a → query.run ((x, l), List.ofFn a) = lab x l a)
    (hsupp : ∀ x z, textBlockRecord C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A readers hreaders X
      wsOf cOf (st x) z ≠ 0 → (𝔻 x) z → GateDom (𝔻 x) (lab x) (esP.run x).length z) :
    RouteFoldDom C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL carries
      island wsOf cOf st RW harity bits where
  Dz x := GateDom (𝔻 x) (lab x) (esP.run x).length
  sub _ _ h := h.1
  closed x := gateDom_preserved (𝔻 x) (lab x) (esP.run x).length hmal
    (preservesRelation_comp op (𝕔 x) (fun _ _ _ => rfl) (RW x).hD) (hcomb x)
  supp := hsupp
  frameP := gateFrameProgram bits fallback op query domP eE esP
  domFor x := by
    rw [gateFrameProgram_run]
    exact gateFrame_for fallback hmal (hdomFor x) (preservesRelation_comp op (𝕔 x) (fun _ _ _ => rfl) (RW x).hD)
      (hcomb x) (hread x)

/-- **The domain of the walk cut by equalities of labels of the tuples of the text is a domain of the fold**
(Section 12): `RouteFoldDom.ofGate` at the labels `labT` of the tuples of the text read at the cast tuples,
the labels combining on the domain of the walk and read by `query` on its tuples. -/
def RouteFoldDom.ofGateText [NeZero q] (fallback : Fin q) (hmal : IsMalTsev op)
    (domP : Program Context (RecordFrameCode q) bits (recordFrameCodeBits q))
    (hdomFor : ∀ x, RecordFrameFor (𝔻 x) (domP.run x))
    (labT : (x : Context) → ℕ → RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → Fin q) {E : Type}
    (eE : BitEncoding E) (esP : Program Context (List E) bits (listBitEncoding eE))
    (query : Program ((Context × ℕ) × List (Fin q)) (Fin q)
      (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding q))) (finBitEncoding q))
    (hcomb : ∀ x, ∀ l < 2 * (esP.run x).length, ∀ z₁ z₂ z₃, (RW x).D z₁ → (RW x).D z₂ → (RW x).D z₃ →
      labT x l (fun i => op (z₁ i) (z₂ i) (z₃ i)) = op (labT x l z₁) (labT x l z₂) (labT x l z₃))
    (hread : ∀ x, ∀ l < 2 * (esP.run x).length, ∀ a, (RW x).D a → query.run ((x, l), List.ofFn a) = labT x l a)
    (hsupp : ∀ x z, textBlockRecord C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A readers hreaders X
      wsOf cOf (st x) z ≠ 0 → (𝔻 x) z → GateDom (𝔻 x) (fun l z => labT x l ((𝕔 x) z)) (esP.run x).length z) :
    RouteFoldDom C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL carries
      island wsOf cOf st RW harity bits :=
  RouteFoldDom.ofGate C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL carries
    island wsOf cOf st RW harity bits fallback hmal domP hdomFor (fun x l z => labT x l ((𝕔 x) z)) eE esP query
    (fun x l hl z₁ z₂ z₃ h₁ h₂ h₃ => hcomb x l hl _ _ _ h₁ h₂ h₃)
    (fun x l hl a ha => by
      rw [← hread x l hl _ ha, List.ofFn_congr (harity x) a]
      rfl)
    hsupp

/-- **The domain of the walk cut by equalities of the labels read by a query on the tuples of the text is a domain of
the fold** (Section 12): `RouteFoldDom.ofGateText` at the labels `query.run ((x, l), List.ofFn z)`. -/
def RouteFoldDom.ofQuery [NeZero q] (fallback : Fin q) (hmal : IsMalTsev op)
    (domP : Program Context (RecordFrameCode q) bits (recordFrameCodeBits q))
    (hdomFor : ∀ x, RecordFrameFor (𝔻 x) (domP.run x)) {E : Type} (eE : BitEncoding E)
    (esP : Program Context (List E) bits (listBitEncoding eE))
    (query : Program ((Context × ℕ) × List (Fin q)) (Fin q)
      (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding q))) (finBitEncoding q))
    (hcomb : ∀ x, ∀ l < 2 * (esP.run x).length, ∀ z₁ z₂ z₃, (RW x).D z₁ → (RW x).D z₂ → (RW x).D z₃ →
      query.run ((x, l), List.ofFn fun i => op (z₁ i) (z₂ i) (z₃ i)) =
        op (query.run ((x, l), List.ofFn z₁)) (query.run ((x, l), List.ofFn z₂)) (query.run ((x, l), List.ofFn z₃)))
    (hsupp : ∀ x z, textBlockRecord C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A readers hreaders X
      wsOf cOf (st x) z ≠ 0 → (𝔻 x) z → ∀ k < (esP.run x).length,
        query.run ((x, 2 * k), List.ofFn ((𝕔 x) z)) = query.run ((x, 2 * k + 1), List.ofFn ((𝕔 x) z))) :
    RouteFoldDom C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL carries
      island wsOf cOf st RW harity bits :=
  RouteFoldDom.ofGateText C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL
    carries island wsOf cOf st RW harity bits fallback hmal domP hdomFor (fun x l z => query.run ((x, l), List.ofFn z))
    eE esP query hcomb (fun _ _ _ _ _ => rfl) (fun x z h hD => (⟨hD, hsupp x z h hD⟩ : _ ∧ _))

end Data

end SymPlGH.Record.Direct
