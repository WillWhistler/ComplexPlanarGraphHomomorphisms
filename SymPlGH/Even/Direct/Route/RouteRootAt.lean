module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkAt

/-!
# The root of the walk of a text of the route

Lemma 14.36, read in the labelled frame of Section 13.

The facts of the domain of a text at the root of its walk (`RouteRootAt`): a domain of the codes of the listed
coordinates with consistent labellings agreeing with the codes and with turns, off which the record with lifts sums to
zero over the labellings agreeing with the codes, and on which every consistent labelling agreeing with the codes with
a nonzero record agrees with the turns; the support of the record of the text lies in the domain of the walk, whose
codes are in the domain of the codes and are the only codes of their tuples, and whose root labellings are the
labellings of the codes. Then the record of the text does not vanish at a tuple exactly when the tuple is in the domain
of the walk, the support of the root at the reading block holds and every label of the root is the label of its slot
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
  {C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)} {L : ExactFieldPresentation} {f : ℂ → L.K}
  {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (C.datum f conj).Laws} {q : ℕ}
  {C₀ : EvenDatumCore K' e names dimOf}
  {A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms}
  {readers : Fin (C₀.datum f conj).letters → ℕ}
  {hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a}
  {hq : (C.datum f conj).slotWidth ≤ q} {d : ℕ} {code : (C.datum f conj).Perms ↪ Fin d}
  {hrd : ∀ a, (C.datum f conj).readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
  {M : MoritaLines (C.datum f conj) laws}
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t))}
  {X : CompressedExpansion (C₀.datum f conj).signature} {Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj)}
  {Φ : Finset (C.datum f conj).sorts} {words : List GroupWordNode} {op : Fin q → Fin q → Fin q → Fin q}
  {hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op}
  {couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers}
  {carries : Fin (C₀.datum f conj).signature.coupons → Bool} {island : CExpr (C₀.datum f conj).signature → Bool}

/-- **The facts of the domain of a text at the root of its walk** (Section 13 and Lemma 14.36): a domain of the codes
of the listed coordinates with its consistent labellings agreeing with the codes and with turns; off it the record
with lifts sums to zero over the labellings agreeing with the codes; on it every consistent labelling agreeing with
the codes with a nonzero record agrees with the turns; the support of the record of the text lies in the domain of the
walk, whose codes are in the domain of the codes and are the only codes of their tuples, and whose root labellings are
the labellings of the codes. -/
structure RouteRootAt (W : RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
    hop couponOutL carries island) where
  Dom : List (Fin d) → Prop
  ℓL : List (Fin d) → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers W.e₀
  τL : List (Fin d) → List (Fin d)
  hoff : ∀ y : Fin W.ps.length → Fin d, ¬ Dom (List.ofFn y) →
    ∑ ℓ, (if Agrees code hrL W.e₀ ℓ W.ps (List.ofFn y) then
      twRecord (C.datum f conj) laws (routeLiftedU C f conj s C₀) (routeMat C₀ f conj) A readers
        ((routeLiftedU C f conj s C₀).liftedReader readers hreaders) W.e₀ ℓ else 0) = 0
  hdef : ∀ y : Fin W.ps.length → Fin d, Dom (List.ofFn y) →
    (C.datum f conj).LiftConsistentNode laws (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ
        ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A act readers 1 W.e₀ (ℓL (List.ofFn y)) ∧
      Agrees code hrL W.e₀ (ℓL (List.ofFn y)) W.ps (List.ofFn y) ∧
      Agrees code hrL W.e₀ (ℓL (List.ofFn y)) (wordCoords W.ws X W.wp W.c) (τL (List.ofFn y))
  hlive : ∀ y : Fin W.ps.length → Fin d, Dom (List.ofFn y) → ∀ ℓ,
    (C.datum f conj).LiftConsistentNode laws (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ
        ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A act readers 1 W.e₀ ℓ →
      Agrees code hrL W.e₀ ℓ W.ps (List.ofFn y) →
      twRecord (C.datum f conj) laws (routeLiftedU C f conj s C₀) (routeMat C₀ f conj) A readers
          ((routeLiftedU C f conj s C₀).liftedReader readers hreaders) W.e₀ ℓ ≠ 0 →
        Agrees code hrL W.e₀ ℓ (wordCoords W.ws X W.wp W.c) (τL (List.ofFn y))
  hsupp : ∀ t, blockRecord ((routeLiftedU C f conj s C₀).textWidth laws hq W.e₀ (CExpr.selectOf X W.ws W.hE))
    (fun j => (RecordCodeLegs.ofSlots (C.datum f conj) hq laws).kindBlocks code
      ((routeLiftedU C f conj s C₀).liftKindAt 1 W.e₀ (CExpr.selectOf X W.ws W.hE j)).kindIndex)
    (marginal (CExpr.selectOf X W.ws W.hE) (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord code
      (twRecord (C.datum f conj) laws (routeLiftedU C f conj s C₀) (routeMat C₀ f conj) A readers
        ((routeLiftedU C f conj s C₀).liftedReader readers hreaders) W.e₀))) t ≠ 0 → W.D t
  hDom : ∀ t, W.D t → Dom (List.ofFn (W.cz t))
  hℓL : ∀ t, W.D t → W.ℓ₀ t = ℓL (List.ofFn (W.cz t))
  hcz : ∀ t y, Decodes ((routeLiftedU C f conj s C₀).textWidth laws hq W.e₀ (CExpr.selectOf X W.ws W.hE))
    (fun j => (RecordCodeLegs.ofSlots (C.datum f conj) hq laws).kindBlocks code
      ((routeLiftedU C f conj s C₀).liftKindAt 1 W.e₀ (CExpr.selectOf X W.ws W.hE j)).kindIndex) y t → W.cz t = y

variable {W : RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL
    carries island}

/-- **The support of the record of a text is the support of the root of its walk at the reading block with every label
of the root at the label of its slot** (Lemma 14.36): the support of the root row at the reading block
with the root list `1` (`routeSupport_iff_root`), the root list fixing every slot exactly when the labels of the root
are those of their slots (`routeRoot_rootLabels_iff`). -/
theorem RouteRootAt.supp_iff (RR : RouteRootAt W) (WL : WordLines M) (hsize : ∀ b, 0 < M.size b)
    (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
      (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k)
    (hact1 : ∀ t, act t 1 = 1) (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws) {r : ℕ} (hqr : q ≤ r) (dfl : Fin r)
    (t : RouteTuples C f conj s laws C₀ hq X W.ws W.hE) :
    blockRecord ((routeLiftedU C f conj s C₀).textWidth laws hq W.e₀ (CExpr.selectOf X W.ws W.hE))
        (fun j => (RecordCodeLegs.ofSlots (C.datum f conj) hq laws).kindBlocks code
          ((routeLiftedU C f conj s C₀).liftKindAt 1 W.e₀ (CExpr.selectOf X W.ws W.hE j)).kindIndex)
        (marginal (CExpr.selectOf X W.ws W.hE) (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord code
          (twRecord (C.datum f conj) laws (routeLiftedU C f conj s C₀) (routeMat C₀ f conj) A readers
            ((routeLiftedU C f conj s C₀).liftedReader readers hreaders) W.e₀))) t ≠ 0 ↔
      W.D t ∧ W.root.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize code hrd hrL X W.ws W.wp Asel W.O W.AL W.D M.readingBlock t ∧
        ∀ i : Fin (C.datum f conj).slotWidth,
          (rootLabels hq hqr (topCL code act W.inProgram W.outP W.c (List.ofFn (W.cz t)) 1)).getD i dfl =
            slotLabel hq hqr (slotOf (C.datum f conj) i) :=
  (routeSupport_iff_root (routeLiftedU C f conj s C₀) laws M (routeMat C₀ f conj) A act hreaders hq code hrd hrL hτ X
    W.ws W.wp Asel W.inProgram W.outP W.hinP W.houtP W.hE W.D W.cz W.hdec W.AL couponOutL couponLetters W.O hact1 W.hnat
    W.hunt W.off₀ W.σ₀ W.hden₀ W.ℓ₀ W.hℓ₀ W.hcover₀ WL hsize hA hT RR.Dom RR.ℓL RR.τL RR.hoff RR.hdef RR.hlive RR.hsupp
    RR.hDom RR.hℓL RR.hcz t).trans
    (and_congr_right fun hD => and_congr_right fun _ =>
      routeRoot_rootLabels_iff (routeLiftedU C f conj s C₀) laws A act hreaders hq code hτ X W.ws W.inProgram W.outP W.hinP
        W.houtP W.hE W.D W.cz W.hunt hqr dfl t hD)

end Root

end SymPlGH.Record.Direct
