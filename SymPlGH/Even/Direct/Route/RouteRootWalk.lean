module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkInst
public import SymPlGH.Even.Direct.Route.RouteRootAt
public import SymPlGH.Even.Direct.Route.RouteDomAgrees

/-!
# The facts of the domain of the text at the root of the walk of the route

Lemmas 14.36 and 14.37, read in the labelled frame of
Section 13.

At the walk of the supports of the text of the route (`routeWalkAt`) the facts of the domain of the text at the root
of the walk (`RouteRootAt`) hold with the domain of the entry (`RouteDom`) as the domain of the codes, the consistent
completion of the codes and of the turn tuple of the oracle (`exists_consistent_agrees`) as the labelling, and the
turn tuple of the oracle as the turns (`routeRootAt_walk`):
* off the domain of the entry the record sums to zero over the labellings agreeing with the codes, a labelling with a
  nonzero record being consistent and reading a tuple of the domain (`LiftedLetters.sum_agrees_twRecord_eq_zero`);
* a consistent labelling reading a tuple of the domain with a nonzero record reads the turn tuple of the oracle
  (Section 12);
* the support of the record lies in the domain of the text, every occurrence of a labelling with a nonzero record
  carrying a permitted list (`LiftedLetters.support_subset_textDomain`, `permitted_occIdx_of_twRecord`);
* the codes of a point of the domain are in the domain of the entry and are its only codes (`blockDecodeProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

section Root

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws)
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  {q : ℕ} (hq : (C.datum f conj).slotWidth ≤ q)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d)
  (hrL : ∀ a, readers a ≤ d) (M : MoritaLines (C.datum f conj) laws)
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t))}
  (X : CompressedExpansion (C₀.datum f conj).signature)
  (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((C.datum f conj).sortFrame hq Finset.univ) op)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)
  (tl : Letter → Equiv.Perm V → Letter) (loT : Letter → Fin (C.datum f conj).letters)
  (un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters)
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((routeLiftedU C f conj s C₀).lo l a) = a)
  (hS : (routeLiftedU C f conj s C₀).ActsOnSorts readers hreaders act)
  (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
  (hreaders₀ : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) =
    (C₀.datum f conj).readerCount a)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (P : DecoProgram) (c : CExpr (C₀.datum f conj).signature) (mk : StartMarks)
  (Tm : List (ℕ × DecoSel (C₀.datum f conj) ℕ)) (Ws Wo : List GroupWordNode)
  (wp : CExpr (C₀.datum f conj).signature → List ℕ) (D₀ : List (Fin d) → DecoReading (C₀.datum f conj))
  {e₀ : OExpr (C₀.datum f conj).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars X (eraseDecorated P) c = some (⟨[], [], e₀⟩, ps))

variable
  (hlo : ∀ x l, loT (tl x l) = (routeLiftedU C f conj s C₀).lo l (X.letterOf x))
  (hdual : ∀ x l, tl (dualLetter x) ((routeLiftedU C f conj s C₀).σ (X.letterOf x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, (routeLiftedU C f conj s C₀).σ (X.letterOf (dualLetter x)) =
    ((routeLiftedU C f conj s C₀).σ (X.letterOf x))⁻¹)
  (Hout : (Y : List (Fin d)) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V →
      (rwAL C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ P c mk Ws D₀ hlo hdual hmate
        Y).Sel →
      (rwAL C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ P c mk Ws D₀ hlo hdual hmate
        Y).Sel)
  (Qw : CExpr (C₀.datum f conj).signature → SelWord (C.datum f conj) → Prop)
  (B : RouteWalkLeafFacts C f conj s laws C₀ A act readers hreaders code hrd hrL M X couponOutL carries island tl loT
    un hun hunlo hS hcount hreaders₀ hτ P c mk Tm Ws Wo wp D₀ hlo hdual hmate
    (fun Y => rwHO C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ P c mk Ws D₀ hlo hdual
      hmate Y (Hout Y)) Qw)
  (dflt : (r : Fin (Fintype.card ((routeLiftedU C f conj s C₀).RdVar e₀ (CExpr.selectOf X (eraseDecorated P) hE)))) →
    Fin ((C.datum f conj).slots ((C.datum f conj).sortFrameSort Finset.univ
      ((C.datum f conj).sortFrameCode Finset.univ ((C.datum f conj).letterSort
        ((routeLiftedU C f conj s C₀).rdLetter e₀ (CExpr.selectOf X (eraseDecorated P) hE) r))
        (Finset.mem_univ _)))))
  (refOff : ℕ × DecoLetter → Bool)


variable
  (hclosed : hop.Closed ((routeLiftedU C f conj s C₀).textLayout laws hq e₀ (CExpr.selectOf X (eraseDecorated P) hE)
    Finset.univ τ (occTwist (routeLiftedU C f conj s C₀) X (eraseDecorated P)
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE M)
    (rwPi C f conj s laws C₀ A act readers hreaders M X hτ P c hE)
    (rwPi_spec C f conj s laws C₀ A act readers hreaders M X hτ P c hE)
    (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
    (occPermitted (routeLiftedU C f conj s C₀) X (eraseDecorated P)
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE M (routeMat C₀ f conj) A readers hreaders)
    (fun _ => Finset.mem_univ _) []))
  (hD : PreservesRelation op (rwD C f conj s laws C₀ A act readers hreaders hq M X hτ P c hE))
  (hRD : ∀ z, rwD C f conj s laws C₀ A act readers hreaders hq M X hτ P c hE z →
    RouteDom readers code (fun k ρ => (C.datum f conj).LiftNatural laws
      (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ ((routeLiftedU C f conj s C₀).passage laws)
      (routeMat C₀ f conj) A ρ k) (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c
      (rwY C f conj s laws C₀ hq code X P c hE z))
  (hwb : ∀ g : CExpr (C₀.datum f conj).signature, IsWordNode g →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps' : List ℕ},
    CExpr.expandVars X (eraseDecorated P) g = some (E, ps') →
      ∀ p ∈ wp g, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2)
  (hwn : ∀ g : CExpr (C₀.datum f conj).signature, IsWordNode g → (wp g).Nodup)
  (hpos : ∀ a, 0 < readers a)
  (htvY : ∀ Y, (RouteDom readers code (fun k ρ => (C.datum f conj).LiftNatural laws
      (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ ((routeLiftedU C f conj s C₀).passage laws)
      (routeMat C₀ f conj) A ρ k) (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y) →
    TurnValuesAtK (TurnRefOK refOff
        (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp))
      (fun j => ((routeLiftedU C f conj s C₀).liftKinds 1 e₀).getD j .unit) (wordCoords (eraseDecorated P) X wp c) ps
      (turnStartVar mk.1 (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp))
      (turnValue (Equiv.Perm V) τ Wo P
        (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp)
        (liftLeaf (routeLiftedU C f conj s C₀) code
          (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y))
      (turnLit (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp)) Y
      (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
          (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y))
        (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp Y) c 0))
  (hrailY : ∀ m (_hm : m < (wordCoords (eraseDecorated P) X wp c).length),
    turnLit (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp) m = none →
    ¬ TurnRefOK refOff (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp) m →
    ∃ (w : FreeGroup ℕ) (s₀ : Σ t, Fin ((C.datum f conj).slots t)), ∀ Y, (RouteDom readers code
      (fun k ρ => (C.datum f conj).LiftNatural laws (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ
        ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A ρ k)
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y) →
      ∀ (t : Fin d) (x : Fin (C.datum f conj).letters) (i : Fin ((C.datum f conj).readerCount x)),
        (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
            (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y))
          (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp Y) c 0)[m]? = some t →
        (routeLiftedU C f conj s C₀).kindAt 1 e₀ (wordCoords (eraseDecorated P) X wp c)[m] = .reader x →
        t.val = i.val →
          (⟨(C.datum f conj).letterSort x, i⟩ : Σ s, Fin ((C.datum f conj).slots s)) =
            FreeGroup.lift (fun j => twSlotList τ (liftLeaf (routeLiftedU C f conj s C₀) code
              (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y j).1
                (liftLeaf (routeLiftedU C f conj s C₀) code
                  (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y j).2) w s₀)
  (hfitY : ∀ Y, (RouteDom readers code (fun k ρ => (C.datum f conj).LiftNatural laws
      (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ ((routeLiftedU C f conj s C₀).passage laws)
      (routeMat C₀ f conj) A ρ k) (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y) →
    OracleFits wp (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
        (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y))
      (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp Y)
      (fun g σ => Qw g (DecoSel.den (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
        (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y) σ)) c 0)
  (hcover₀ : ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity e₀ →
    (j ∈ ps ∨ j ∈ wordCoords (eraseDecorated P) X wp c) ∨
      (routeLiftedU C f conj s C₀).FreeCoord laws (routeMat C₀ f conj) A 1 e₀ j)
  (hcover : ∀ (g : CExpr (C₀.datum f conj).signature) (ρ : Equiv.Perm V)
      {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
      CExpr.expandVars X (eraseDecorated P) g = some (E, qs) →
    ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2 →
      (j ∈ qs ∨ j ∈ wordCoords (eraseDecorated P) X wp g) ∨
        (routeLiftedU C f conj s C₀).FreeCoord laws (routeMat C₀ f conj) A ρ E.2.2 j)
  (hcoup : ∀ (ρ : Equiv.Perm V) (k : Fin (C₀.datum f conj).signature.coupons)
    (ℓ : (Fin (∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq e₀
      (CExpr.selectOf X (eraseDecorated P) hE) j) → Fin q) →
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := (C₀.datum f conj).signature) k)),
    CExpr.CouponOccurs X (eraseDecorated P) c k →
    PosNodes (routeLiftedU C f conj s C₀) hreaders couponOutL τ
      (fun z => liftLeaf (routeLiftedU C f conj s C₀) code
        (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c
        (rwY C f conj s laws C₀ hq code X P c hE z))
      (LiftedLetters.textStart (routeLiftedU C f conj s C₀) laws hq e₀ (CExpr.selectOf X (eraseDecorated P) hE)
        Finset.univ τ (occTwist (routeLiftedU C f conj s C₀) X (eraseDecorated P)
          (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE M)
        (rwPi C f conj s laws C₀ A act readers hreaders M X hτ P c hE)
        (rwPi_spec C f conj s laws C₀ A act readers hreaders M X hτ P c hE)
        (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
        (occPermitted (routeLiftedU C f conj s C₀) X (eraseDecorated P)
          (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE M (routeMat C₀ f conj) A readers
          hreaders)
        (fun _ => Finset.mem_univ _) [] dflt)
      (rwD C f conj s laws C₀ A act readers hreaders hq M X hτ P c hE) ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) ℓ)

/-- **The facts of the domain of the text at the root of the walk of the route** (Section 13 and
Lemmas 14.36 and 14.37): the domain of the codes is the domain of the entry, the labelling at a
tuple of codes the consistent
completion of the codes and of the turn tuple of the oracle at the tuple (`exists_consistent_agrees`), the turns the
turn tuple of the oracle. The record sums to zero off the domain of the
entry (`LiftedLetters.sum_agrees_twRecord_eq_zero`); a consistent labelling reading a tuple of the domain with a
nonzero record reads the turn tuple of the oracle (`hliveA`, Section 14); the support of the record lies in the
domain of the text
(`LiftedLetters.support_subset_textDomain`); the codes of a point of the domain lie in the domain of the entry (`hRD`)
and are its only codes (`blockDecodeProgram_run`). -/
def routeRootAt_walk (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLiftedU C f conj s C₀) laws)
    (hliveA : ∀ Y, RouteDom readers code (fun k ρ => (C.datum f conj).LiftNatural laws
        (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ ((routeLiftedU C f conj s C₀).passage laws)
        (routeMat C₀ f conj) A ρ k) (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y → ∀ ℓ,
      (C.datum f conj).LiftConsistentNode laws (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ
          ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A act readers 1 e₀ ℓ →
        Agrees code hrL e₀ ℓ ps Y →
        twRecord (C.datum f conj) laws (routeLiftedU C f conj s C₀) (routeMat C₀ f conj) A readers
            ((routeLiftedU C f conj s C₀).liftedReader readers hreaders) e₀ ℓ ≠ 0 →
          Agrees code hrL e₀ ℓ (wordCoords (eraseDecorated P) X wp c)
            (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
                (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y))
              (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp Y) c 0)) :
    RouteRootAt (routeWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M X op hop couponOutL carries
      island tl loT un hun hunlo hS hcount hreaders₀ hτ P c mk Tm Ws Wo wp D₀ hE hlo hdual hmate Hout Qw B dflt refOff
      hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup) where
  Dom := RouteDom readers code (fun k ρ => (C.datum f conj).LiftNatural laws
    (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ ((routeLiftedU C f conj s C₀).passage laws)
    (routeMat C₀ f conj) A ρ k) (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c
  ℓL := fun Y => if h : ∃ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers e₀,
      (C.datum f conj).LiftConsistentNode laws (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ
        ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A act readers 1 e₀ ℓ ∧
      Agrees code hrL e₀ ℓ ps Y ∧
      Agrees code hrL e₀ ℓ (wordCoords (eraseDecorated P) X wp c)
        (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
            (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y))
          (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp Y) c 0)
    then Classical.choose h else rwLabelsOne hpos e₀
  τL := fun Y => oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
      (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y))
    (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp Y) c 0
  hoff := fun _ hy => LiftedLetters.sum_agrees_twRecord_eq_zero (routeLiftedU C f conj s C₀) hA hT code hrL X
    (eraseDecorated P) (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P))
    (fun g _ _ hg => outPC_expandVars (routeLiftedU C f conj s C₀) X (eraseDecorated P) g hg) hE hy
  hdef := fun y hy => by
    have hex : ∃ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers e₀,
        (C.datum f conj).LiftConsistentNode laws (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ
          ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A act readers 1 e₀ ℓ ∧
        Agrees code hrL e₀ ℓ ps (List.ofFn y) ∧
        Agrees code hrL e₀ ℓ (wordCoords (eraseDecorated P) X wp c)
          (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
              (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ (List.ofFn y)))
            (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp (List.ofFn y)) c 0) :=
      exists_consistent_agrees (C.datum f conj) laws (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ
        ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A act readers hpos code hrL X
        (eraseDecorated P) wp (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P))
        (fun g _ _ hg => outPC_expandVars (routeLiftedU C f conj s C₀) X (eraseDecorated P) g hg) hwb hwn hE hy
        (forall₂_kinds_of_turnValuesAtK (routeLiftedU C f conj s C₀) hreaders e₀ (htvY (List.ofFn y) hy))
    have h := Classical.choose_spec hex
    erw [dite_eq_left hex]
    exact h
  hlive := fun y hy => hliveA (List.ofFn y) hy
  hsupp := fun t ht => LiftedLetters.support_subset_textDomain (routeLiftedU C f conj s C₀) laws hq e₀
    (CExpr.selectOf X (eraseDecorated P) hE) Finset.univ τ
    (occTwist (routeLiftedU C f conj s C₀) X (eraseDecorated P)
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE M)
    (rwPi C f conj s laws C₀ A act readers hreaders M X hτ P c hE)
    (rwPi_spec C f conj s laws C₀ A act readers hreaders M X hτ P c hE)
    (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
    (occPermitted (routeLiftedU C f conj s C₀) X (eraseDecorated P)
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE M (routeMat C₀ f conj) A readers hreaders)
    (fun _ => Finset.mem_univ _) [] code hrL
    (twRecord (C.datum f conj) laws (routeLiftedU C f conj s C₀) (routeMat C₀ f conj) A readers
      ((routeLiftedU C f conj s C₀).liftedReader readers hreaders) e₀)
    (fun ℓ h o => permitted_occIdx_of_twRecord (routeLiftedU C f conj s C₀) X (eraseDecorated P)
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P))
      (fun g _ _ hg => outPC_expandVars (routeLiftedU C f conj s C₀) X (eraseDecorated P) g hg) hE M
      (routeMat C₀ f conj) A readers hreaders hA hT code hrL ℓ h o) t ht
  hDom := fun t ht => hRD t ht
  hℓL := fun _ _ => rfl
  hcz := fun t y hy => funext fun j => by
    have hc : kindBlockList (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) code
        ((routeLiftedU C f conj s C₀).liftKindAt 1 e₀ (CExpr.selectOf X (eraseDecorated P) hE j)).kindIndex (y j) =
        some (List.ofFn (blocksOf (LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq e₀
          (CExpr.selectOf X (eraseDecorated P) hE)) t j)) := by
      have h := hy j
      dsimp only at h
      unfold kindBlockList
      erw [h]
      rfl
    exact blockDecodeProgram_run (kindBlockList (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) code)
      (kindWidthMax (RecordCodeLegs.ofSlots (C.datum f conj) hq laws)) (kindBits (C.datum f conj).letters) (code 1)
      hc (fun c' hc' => kindBlockList_inj (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) code hc hc')
      (by
        rw [List.length_ofFn]
        exact Nat.le_succ_of_le (kindWidth_le_max (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) _))

end Root

end SymPlGH.Record.Direct
