module

public import SymPlGH.Even.Direct.Route.RouteFoldGate
public import SymPlGH.Even.Direct.Route.RouteZstarPositions
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryLifted

/-!
# The domain of the fold of the support at the route cut by the gate of the carried positions

Lemma 14.36 (`Z_*` is a conjunction of conditions `g(i) = i`, each the
pullback of the equality relation, computed by the quotient lemma, Lemma 12.4 with the value at a complete
assignment as the label), Lemma 14.36 (the relations of the fold live on `Z_*`).

On the walks of the support at the contexts, the gate of the carried positions (`routeZstarGateP`) read on the codes of
the tuples cuts the domain of the walk into a domain of the fold (`RouteFoldDom.ofZstar`): its equalities are those of
the labels of the gate read by their query (`crLabelP`), one equality for each carried position (`crCarriedProgram`). The
labels combine on the domain of the walk (`crLabelP_combine_walk`, from `crLabel_combine_route` at the layout of the
text of the walk), and a tuple of the cut domain is one of the domain of the walk passed by the gate on its codes
(`RouteFoldDom.ofZstar_Dz`, from `routeZstarGateP_iff_crLabelP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open SymPlGH.NativeOwner SymPlGH.Complexity
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity.Structured
open SymPlGH.Record (RecordFrameCode RecordFrameFor recordFrameCodeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)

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
  (bits : BitEncoding Context)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (h2 : 2 ≤ q)
  (ctProgram : Program Context (List CToken × WordProgram) bits
    (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)))
  (sdP : Program Context (SharedPositions (C₀.datum f conj) × (DecoProgram × List ((ℕ × ℕ) × ℕ))) bits
    (sharedDataBits (C₀.datum f conj)))
  (labP : Program Context (DecoProgram × (ℕ × ℕ)) bits (prodBitEncoding decoProgramBits (prodBitEncoding NB NB)))
  (codesP : Program (Context × List (Fin q)) (List (Fin (textLabelCount (C.datum f conj))))
    (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) (listBitEncoding (finBitEncoding
      (textLabelCount (C.datum f conj)))))

set_option hygiene false in
/-- The arity of the record of the text at a context. -/
local notation "𝔞" => fun x => textBlockArity C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) X wsOf cOf
  (st x)
set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => RouteD C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The lifted letters of the walks. -/
local notation "𝐓" => routeLiftedU C f conj s C₀
set_option hygiene false in
/-- The query of the labels of the gate. -/
local notation "𝐐" => crLabelP (routeLiftedU C f conj s C₀) τ X letterP letter_run (textLabelCode (C.datum f conj)) act
  hq h2 ctProgram sdP labP codesP
set_option hygiene false in
/-- The gate of the carried positions. -/
local notation "𝐙" => routeZstarGateP (routeLiftedU C f conj s C₀) τ X letterP letter_run
  (textLabelCode (C.datum f conj)) act ctProgram sdP labP

/-- **A program of the codes of the cast tuples reads the codes of the tuples of the walk** on its domain. -/
theorem codesP_walk
    (hcodes : ∀ x a, (𝔻 x) a → codesP.run (x, List.ofFn a) = List.ofFn ((RW x).cz ((𝕔 x) a)))
    (x : Context) (z : RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE) (hz : (RW x).D z) :
    codesP.run (x, List.ofFn z) = List.ofFn ((RW x).cz z) := by
  have h := hcodes x (fun i => z (Fin.cast (harity x) i)) hz
  rw [List.ofFn_congr (harity x).symm z]
  exact h

/-- **The gate passes the codes of a cast tuple of the domain exactly when the two labels read by the query agree at
every carried position** (Lemma 14.36; `routeZstarGateP_iff_crLabelP` at the codes of the walk). -/
theorem zstar_iff_walk (hτ : SlotTwist 𝐓 A act readers hreaders τ)
    (hct : ∀ x, ctProgram.run x = ((RW x).c.tokens, (RW x).ws))
    (hcodes : ∀ x a, (𝔻 x) a → codesP.run (x, List.ofFn a) = List.ofFn ((RW x).cz ((𝕔 x) a)))
    (x : Context) (z : Fin (𝔞 x) → Fin q) (hz : (𝔻 x) z) :
    𝐙.run (x, List.ofFn ((RW x).cz ((𝕔 x) z))) = true ↔
      ∀ k < ((crCarriedProgram sdP).run x).length,
        𝐐.run ((x, 2 * k), List.ofFn ((𝕔 x) z)) = 𝐐.run ((x, 2 * k + 1), List.ofFn ((𝕔 x) z)) := by
  rw [← codesP_walk C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL carries
    island wsOf cOf st RW harity bits codesP hcodes x _ hz]
  exact routeZstarGateP_iff_crLabelP 𝐓 τ X letterP letter_run (textLabelCode (C.datum f conj)) act hτ.act hτ.mul hq h2
    ctProgram sdP labP codesP x _ (RW x).c (RW x).ws (hct x)

/-- **The labels of the gate combine on the domain of the walk** (Lemma 14.36; the premise `hcomb` of the fold
cut by equalities of labels): the query reads the label `crLabel` at the codes of the walk (`crLabelProgram_run`,
`codesP_walk`), and these labels combine on the domain of the walk, read by the layout of its text and decoding into
its codes, when the marks of the gate are at reader variables (`crLabel_combine_route`). -/
theorem crLabelP_combine_walk (hτ : SlotTwist 𝐓 A act readers hreaders τ)
    (hct : ∀ x, ctProgram.run x = ((RW x).c.tokens, (RW x).ws))
    (hcodes : ∀ x a, (𝔻 x) a → codesP.run (x, List.ofFn a) = List.ofFn ((RW x).cz ((𝕔 x) a)))
    (houtP : ∀ x, (RW x).outP = EvenProg.outPC 𝐓 X (RW x).ws) (hΦall : ∀ t, t ∈ Φ)
    (hrdR : ∀ l a, (C.datum f conj).readerCount (𝐓.lo l a) = (C₀.datum f conj).readerCount a)
    (hcount : ∀ y, 0 < (C.datum f conj).readerCount y)
    (hmk : ∀ x, ∀ m ∈ (sdP.run x).2.2, ∃ a π, (CExpr.liftOffsets 𝐓 X (RW x).ws (RW x).c)[m.2]? = some (some a, π)) :
    ∀ x, ∀ l < 2 * ((crCarriedProgram sdP).run x).length, ∀ z₁ z₂ z₃, (RW x).D z₁ → (RW x).D z₂ → (RW x).D z₃ →
      𝐐.run ((x, l), List.ofFn fun i => op (z₁ i) (z₂ i) (z₃ i)) =
        op (𝐐.run ((x, l), List.ofFn z₁)) (𝐐.run ((x, l), List.ofFn z₂)) (𝐐.run ((x, l), List.ofFn z₃)) := by
  intro x l hl z₁ z₂ z₃ d₁ d₂ d₃
  have hc := fun z hz => codesP_walk C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island wsOf cOf st RW harity bits codesP hcodes x z hz
  have hmk' := hmk x
  rcases hsd : sdP.run x with ⟨S, Pc, mk⟩
  rcases hlb : labP.run x with ⟨tbl, rl, fr⟩
  rw [hsd] at hmk'
  rw [crCarriedProgram_run, hsd] at hl
  have hr := fun a => crLabelProgram_run 𝐓 τ X letterP letter_run (textLabelCode (C.datum f conj)) act hτ.act hτ.mul hq h2
    ctProgram sdP labP codesP x l a (RW x).c (RW x).ws S Pc mk tbl rl fr (hct x) hsd hlb
  rw [hr, hr, hr, hr]
  rw [hc _ ((RW x).hD _ _ _ d₁ d₂ d₃), hc _ d₁, hc _ d₂, hc _ d₃]
  have key : ∀ (outP : CExpr (C₀.datum f conj).signature → Equiv.Perm V)
      (_ : outP = EvenProg.outPC 𝐓 X (RW x).ws)
      (hτπ : ∀ g y, (τ (occTwist 𝐓 X (RW x).ws outP (RW x).hE M g) y).1 = (RW x).π g y.1)
      (closed : hop.Closed (𝐓.textLayout laws hq (RW x).e₀ (CExpr.selectOf X (RW x).ws (RW x).hE) Φ τ
        (occTwist 𝐓 X (RW x).ws outP (RW x).hE M) (RW x).π hτπ (RW x).hπ (RW x).G (RW x).hΦ words))
      (hz : ∀ z, (RW x).D z → 𝐓.TextDomain laws hq (RW x).e₀ (CExpr.selectOf X (RW x).ws (RW x).hE) Φ τ
        (occTwist 𝐓 X (RW x).ws outP (RW x).hE M) (RW x).π hτπ (RW x).hπ (RW x).G (RW x).hΦ words z),
      crLabel 𝐓 τ X (textLabelCode (C.datum f conj)) act hτ.act hτ.mul hq h2 (RW x).c (RW x).ws
          (List.ofFn ((RW x).cz fun i => op (z₁ i) (z₂ i) (z₃ i))) S Pc mk tbl rl fr l =
        op (crLabel 𝐓 τ X (textLabelCode (C.datum f conj)) act hτ.act hτ.mul hq h2 (RW x).c (RW x).ws
            (List.ofFn ((RW x).cz z₁)) S Pc mk tbl rl fr l)
          (crLabel 𝐓 τ X (textLabelCode (C.datum f conj)) act hτ.act hτ.mul hq h2 (RW x).c (RW x).ws
            (List.ofFn ((RW x).cz z₂)) S Pc mk tbl rl fr l)
          (crLabel 𝐓 τ X (textLabelCode (C.datum f conj)) act hτ.act hτ.mul hq h2 (RW x).c (RW x).ws
            (List.ofFn ((RW x).cz z₃)) S Pc mk tbl rl fr l) := by
    rintro outP rfl hτπ closed hz
    exact crLabel_combine_route 𝐓 X (RW x).ws (RW x).hE (textLabelCode (C.datum f conj)) act hτ.act hτ.mul laws M hq
      h2 Φ (RW x).π hτπ (RW x).hπ (RW x).G (RW x).hΦ words (RW x).dflt hτ.one hΦall
      (fun _ _ => ⟨fun _ => hΦall _, fun _ => hΦall _⟩) hop closed (RW x).D (RW x).hD (RW x).cz (RW x).hdec hz hrdR
      hcount S Pc mk tbl rl fr hmk' l hl z₁ z₂ z₃ d₁ d₂ d₃
  exact key _ (houtP x) (RW x).hτπ (RW x).closed (RW x).hDt

/-- **The domain of the walk cut by the gate of the carried positions is a domain of the fold**
(Section 12): `RouteFoldDom.ofQuery` at the labels of the gate read by their query (`crLabelP`), one equality for each
carried position (`crCarriedProgram`), combining on the domain of the walk (`crLabelP_combine_walk`), when the gate passes
the codes of the cast tuples of the support of the record of the text in the domain of the walk (`hsupp`). -/
def RouteFoldDom.ofZstar (fallback : Fin q) (hmal : IsMalTsev op)
    (domP : Program Context (RecordFrameCode q) bits (recordFrameCodeBits q))
    (hdomFor : ∀ x, RecordFrameFor (𝔻 x) (domP.run x)) (hτ : SlotTwist 𝐓 A act readers hreaders τ)
    (hct : ∀ x, ctProgram.run x = ((RW x).c.tokens, (RW x).ws))
    (hcodes : ∀ x a, (𝔻 x) a → codesP.run (x, List.ofFn a) = List.ofFn ((RW x).cz ((𝕔 x) a)))
    (houtP : ∀ x, (RW x).outP = EvenProg.outPC 𝐓 X (RW x).ws) (hΦall : ∀ t, t ∈ Φ)
    (hrdR : ∀ l a, (C.datum f conj).readerCount (𝐓.lo l a) = (C₀.datum f conj).readerCount a)
    (hcount : ∀ y, 0 < (C.datum f conj).readerCount y)
    (hmk : ∀ x, ∀ m ∈ (sdP.run x).2.2, ∃ a π, (CExpr.liftOffsets 𝐓 X (RW x).ws (RW x).c)[m.2]? = some (some a, π))
    (hsupp : ∀ x z, textBlockRecord C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A readers hreaders X
      wsOf cOf (st x) z ≠ 0 → (𝔻 x) z → 𝐙.run (x, List.ofFn ((RW x).cz ((𝕔 x) z))) = true) :
    RouteFoldDom C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL carries
      island wsOf cOf st RW harity bits :=
  haveI : NeZero q := ⟨fun h => (h ▸ fallback).elim0⟩
  RouteFoldDom.ofQuery C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL carries
    island wsOf cOf st RW harity bits fallback hmal domP hdomFor carriedPosBits (crCarriedProgram sdP) 𝐐
    (crLabelP_combine_walk C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL
      carries island wsOf cOf st RW harity bits letterP letter_run h2 ctProgram sdP labP codesP hτ hct hcodes houtP hΦall hrdR
      hcount hmk)
    (fun x z h hD => (zstar_iff_walk C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop
      couponOutL carries island wsOf cOf st RW harity bits letterP letter_run h2 ctProgram sdP labP codesP hτ hct hcodes x z
      hD).mp (hsupp x z h hD))

/-- **A tuple of the domain cut by the gate of the carried positions** is one of the domain of the walk whose cast
codes the gate passes (`zstar_iff_walk`). -/
theorem RouteFoldDom.ofZstar_Dz (fallback : Fin q) (hmal : IsMalTsev op)
    (domP : Program Context (RecordFrameCode q) bits (recordFrameCodeBits q))
    (hdomFor : ∀ x, RecordFrameFor (𝔻 x) (domP.run x)) (hτ : SlotTwist 𝐓 A act readers hreaders τ)
    (hct : ∀ x, ctProgram.run x = ((RW x).c.tokens, (RW x).ws))
    (hcodes : ∀ x a, (𝔻 x) a → codesP.run (x, List.ofFn a) = List.ofFn ((RW x).cz ((𝕔 x) a)))
    (houtP : ∀ x, (RW x).outP = EvenProg.outPC 𝐓 X (RW x).ws) (hΦall : ∀ t, t ∈ Φ)
    (hrdR : ∀ l a, (C.datum f conj).readerCount (𝐓.lo l a) = (C₀.datum f conj).readerCount a)
    (hcount : ∀ y, 0 < (C.datum f conj).readerCount y)
    (hmk : ∀ x, ∀ m ∈ (sdP.run x).2.2, ∃ a π, (CExpr.liftOffsets 𝐓 X (RW x).ws (RW x).c)[m.2]? = some (some a, π))
    (hsupp : ∀ x z, textBlockRecord C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A readers hreaders X
      wsOf cOf (st x) z ≠ 0 → (𝔻 x) z → 𝐙.run (x, List.ofFn ((RW x).cz ((𝕔 x) z))) = true)
    (x : Context) (z : Fin (𝔞 x) → Fin q)
    (h : (RouteFoldDom.ofZstar C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL
      carries island wsOf cOf st RW harity bits letterP letter_run h2 ctProgram sdP labP codesP fallback hmal domP hdomFor hτ
      hct hcodes houtP hΦall hrdR hcount hmk hsupp).Dz x z) :
    (𝔻 x) z ∧ 𝐙.run (x, List.ofFn ((RW x).cz ((𝕔 x) z))) = true :=
  ⟨h.1, (zstar_iff_walk C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL
    carries island wsOf cOf st RW harity bits letterP letter_run h2 ctProgram sdP labP codesP hτ hct hcodes x z h.1).mpr h.2⟩

/-- **A tuple of the domain of the walk at which the record of the text does not vanish is read by a consistent
labelling with a nonzero record** (Lemmas 14.24, 14.34 and 14.36): the record of the text is the block
record of the marginal of the record with lifts at the listed coordinates (`textBlockRecord_eq_blockRecord`), the codes
of a tuple of the domain are its unique decoding (`Decodes.unique`), the marginal is the sum of the record over the
labellings agreeing with the codes (`marginal_selectOf_eq_sum`), and a labelling with a nonzero record is consistent
(`cons_of_twRecord_ne_zero`). -/
theorem textBlockRecord_live (hA : TwistLaws (C.datum f conj) A act) (hT : TwistsLetters A 𝐓 laws)
    (hexp : ∀ x, CExpr.expandVars X (wsOf (st x)) (cOf (st x)) = CExpr.expandVars X (RW x).ws (RW x).c)
    (x : Context) (z : Fin (𝔞 x) → Fin q) (hz : (𝔻 x) z)
    (h : textBlockRecord C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A readers hreaders X wsOf cOf
      (st x) z ≠ 0) :
    ∃ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers (RW x).e₀,
      (C.datum f conj).LiftConsistentNode laws 𝐓.dim 𝐓.σ (𝐓.passage laws) (routeMat C₀ f conj) A act readers 1
          (RW x).e₀ ℓ ∧
        Agrees (textLabelCode (C.datum f conj)) hrL (RW x).e₀ ℓ (RW x).ps (List.ofFn ((RW x).cz ((𝕔 x) z))) ∧
        twRecord (C.datum f conj) laws 𝐓 (routeMat C₀ f conj) A readers (𝐓.liftedReader readers hreaders) (RW x).e₀ ℓ ≠
          0 := by
  rw [textBlockRecord_eq_blockRecord C s C₀ laws hq A readers hreaders X wsOf cOf (st x) (hexp x) (RW x).hE (harity x)
    z] at h
  have hdec := (RW x).hdec ((𝕔 x) z) hz
  unfold blockRecord at h
  split_ifs at h with hex
  · have heq := Decodes.unique (fun j a a' t h₁ h₂ =>
      (RecordCodeLegs.ofSlots (C.datum f conj) hq laws).atomBlock_injective (textLabelCode (C.datum f conj)) _ a a' t h₁
        h₂) (Classical.choose_spec hex) hdec
    rw [heq] at h
    have hm := marginal_selectOf_eq_sum (textLabelCode (C.datum f conj)) hrL (RW x).hE
      (twRecord (C.datum f conj) laws 𝐓 (routeMat C₀ f conj) A readers (𝐓.liftedReader readers hreaders) (RW x).e₀)
      ((RW x).cz ((𝕔 x) z))
    have h' : (∑ ℓ, if Agrees (textLabelCode (C.datum f conj)) hrL (RW x).e₀ ℓ (RW x).ps
        (List.ofFn ((RW x).cz ((𝕔 x) z))) then
          twRecord (C.datum f conj) laws 𝐓 (routeMat C₀ f conj) A readers (𝐓.liftedReader readers hreaders) (RW x).e₀ ℓ
        else 0) ≠ 0 := by
      rw [← hm]
      exact h
    obtain ⟨ℓ, -, hℓ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    by_cases hag : Agrees (textLabelCode (C.datum f conj)) hrL (RW x).e₀ ℓ (RW x).ps
      (List.ofFn ((RW x).cz ((𝕔 x) z)))
    · rw [ite_eq_left hag] at hℓ
      exact ⟨ℓ, (𝐓.cons_of_twRecord_ne_zero hA hT _ ℓ hℓ).1, hag, hℓ⟩
    · rw [ite_eq_right hag] at hℓ
      exact absurd rfl hℓ
  · exact absurd rfl h

/-- **The gate passes the support of the record of the text in the domain of the walk** (Lemmas 14.34 and 14.36):
when it passes every tuple read by a consistent labelling with a nonzero record (`hlive`), by `textBlockRecord_live`
(the premise `hsupp` of `RouteFoldDom.ofZstar`). -/
theorem zstar_supp_of_live (hA : TwistLaws (C.datum f conj) A act) (hT : TwistsLetters A 𝐓 laws)
    (hexp : ∀ x, CExpr.expandVars X (wsOf (st x)) (cOf (st x)) = CExpr.expandVars X (RW x).ws (RW x).c)
    (hlive : ∀ x (Y : List (Fin (textLabelCount (C.datum f conj))))
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers (RW x).e₀),
      (C.datum f conj).LiftConsistentNode laws 𝐓.dim 𝐓.σ (𝐓.passage laws) (routeMat C₀ f conj) A act readers 1
          (RW x).e₀ ℓ →
        Agrees (textLabelCode (C.datum f conj)) hrL (RW x).e₀ ℓ (RW x).ps Y →
        twRecord (C.datum f conj) laws 𝐓 (routeMat C₀ f conj) A readers (𝐓.liftedReader readers hreaders) (RW x).e₀ ℓ ≠
          0 → 𝐙.run (x, Y) = true) :
    ∀ x z, textBlockRecord C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A readers hreaders X
      wsOf cOf (st x) z ≠ 0 → (𝔻 x) z → 𝐙.run (x, List.ofFn ((RW x).cz ((𝕔 x) z))) = true := by
  intro x z h hz
  obtain ⟨ℓ, hc, hag, hne⟩ := textBlockRecord_live C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ
    words op hop couponOutL carries island wsOf cOf st RW harity hA hT hexp x z hz h
  exact hlive x _ ℓ hc hag hne

end Data

end SymPlGH.Record.Direct
