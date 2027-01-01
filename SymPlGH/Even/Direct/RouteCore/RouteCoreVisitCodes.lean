module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreAtFam
public import SymPlGH.Even.Direct.RouteCore.RouteCorePlaces

/-!
# The visited island cores of the walk of the text on the tuples of the record and on the tuples of codes

Lemmas 14.36 and 14.37. At a context of a family the walk of the text on the tuples
of the record is the walk of the island cores on the tuples of codes read through the codes of the cast tuples
(`routeCoreWalkFam`, `routeCoreRootFam`). So every node reached by the walk of the text on the tuples of the record is
a node reached on the tuples of codes read through the codes (`routeCoreVisit_codes`); an island core reached there is
a visited core of the text (`routeCoreVisit_mem`), and it is the core of the walk on the tuples of codes ending at the
same token (`routeCoreVisit_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

section CoreFamily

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
  {Ctx : Type} (Pf : Ctx → DecoProgram) (cf : Ctx → CExpr (C₀.datum f conj).signature) (mkf : Ctx → StartMarks)
  (Tmf : Ctx → List (ℕ × DecoSel (C₀.datum f conj) ℕ)) (Wsf Wof : Ctx → List GroupWordNode)
  (wpf : Ctx → CExpr (C₀.datum f conj).signature → List ℕ)
  (D₀f : Ctx → List (Fin d) → DecoReading (C₀.datum f conj))
  {e₀f : Ctx → OExpr (C₀.datum f conj).signature [] []} {psf : Ctx → List ℕ}
  (hEf : ∀ ξ, CExpr.expandVars X (eraseDecorated (Pf ξ)) (cf ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ))

variable
  (hlo : ∀ x l, loT (tl x l) = (routeLiftedU C f conj s C₀).lo l (X.letterOf x))
  (hdual : ∀ x l, tl (dualLetter x) ((routeLiftedU C f conj s C₀).σ (X.letterOf x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, (routeLiftedU C f conj s C₀).σ (X.letterOf (dualLetter x)) =
    ((routeLiftedU C f conj s C₀).σ (X.letterOf x))⁻¹)
  (Hout : ∀ ξ, (Y : List (Fin d)) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V →
      (rwAL C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ)
        (D₀f ξ) hlo hdual hmate Y).Sel →
      (rwAL C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ)
        (D₀f ξ) hlo hdual hmate Y).Sel)
  (Qw : Ctx → CExpr (C₀.datum f conj).signature → SelWord (C.datum f conj) → Prop)
  (B : ∀ ξ, RouteWalkLeafFacts C f conj s laws C₀ A act readers hreaders code hrd hrL M X couponOutL carries island tl
    loT
    un hun hunlo hS hcount hreaders₀ hτ (Pf ξ) (cf ξ) (mkf ξ) (Tmf ξ) (Wsf ξ) (Wof ξ) (wpf ξ) (D₀f ξ) hlo hdual hmate
      (fun Y => rwHO C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ (Pf ξ) (cf ξ) (mkf ξ)
        (Wsf ξ) (D₀f ξ) hlo hdual hmate Y (Hout ξ Y)) (Qw ξ))
  (dflt : ∀ ξ, (r : Fin (Fintype.card ((routeLiftedU C f conj s C₀).RdVar (e₀f ξ) (CExpr.selectOf X (eraseDecorated
    (Pf ξ)) (hEf ξ))))) →
    Fin ((C.datum f conj).slots ((C.datum f conj).sortFrameSort Finset.univ
      ((C.datum f conj).sortFrameCode Finset.univ ((C.datum f conj).letterSort
        ((routeLiftedU C f conj s C₀).rdLetter (e₀f ξ) (CExpr.selectOf X (eraseDecorated (Pf ξ)) (hEf ξ)) r))
        (Finset.mem_univ _)))))
  (refOff : Ctx → ℕ × DecoLetter → Bool)
  (hclosed : ∀ ξ, hop.Closed ((routeLiftedU C f conj s C₀).textLayout laws hq (e₀f ξ) (CExpr.selectOf X
    (eraseDecorated (Pf ξ)) (hEf ξ))
    Finset.univ τ (occTwist (routeLiftedU C f conj s C₀) X (eraseDecorated (Pf ξ))
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated (Pf ξ))) (hEf ξ) M)
    (rwPi C f conj s laws C₀ A act readers hreaders M X hτ (Pf ξ) (cf ξ) (hEf ξ))
    (rwPi_spec C f conj s laws C₀ A act readers hreaders M X hτ (Pf ξ) (cf ξ) (hEf ξ))
    (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
    (occPermitted (routeLiftedU C f conj s C₀) X (eraseDecorated (Pf ξ))
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated (Pf ξ))) (hEf ξ) M (routeMat C₀ f conj) A readers
        hreaders)
    (fun _ => Finset.mem_univ _) []))
  (hD : ∀ ξ, PreservesRelation op (rwD C f conj s laws C₀ A act readers hreaders hq M X hτ (Pf ξ) (cf ξ) (hEf ξ)))
  (hRD : ∀ ξ, ∀ z, rwD C f conj s laws C₀ A act readers hreaders hq M X hτ (Pf ξ) (cf ξ) (hEf ξ) z →
    RouteDom readers code (fun k ρ => (C.datum f conj).LiftNatural laws
      (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ ((routeLiftedU C f conj s C₀).passage laws)
      (routeMat C₀ f conj) A ρ k) (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated (Pf ξ))) (cf ξ)
      (rwY C f conj s laws C₀ hq code X (Pf ξ) (cf ξ) (hEf ξ) z))
  (hwb : ∀ ξ, ∀ g : CExpr (C₀.datum f conj).signature, IsWordNode g →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps' : List ℕ},
    CExpr.expandVars X (eraseDecorated (Pf ξ)) g = some (E, ps') →
      ∀ p ∈ (wpf ξ) g, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2)
  (hwn : ∀ ξ, ∀ g : CExpr (C₀.datum f conj).signature, IsWordNode g → ((wpf ξ) g).Nodup)
  (hpos : ∀ a, 0 < readers a)
  (htvY : ∀ ξ, ∀ Y, (RouteDom readers code (fun k ρ => (C.datum f conj).LiftNatural laws
      (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ ((routeLiftedU C f conj s C₀).passage laws)
      (routeMat C₀ f conj) A ρ k) (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated (Pf ξ))) (cf ξ) Y) →
    TurnValuesAtK (TurnRefOK (refOff ξ)
        (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ) (Pf ξ) (wpf
          ξ)))
      (fun j => ((routeLiftedU C f conj s C₀).liftKinds 1 (e₀f ξ)).getD j .unit) (wordCoords (eraseDecorated (Pf ξ)) X
        (wpf ξ) (cf ξ)) (psf ξ)
      (turnStartVar (mkf ξ).1 (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated (Pf ξ)) hreaders₀ (cf
        ξ) (Tmf ξ) (Pf ξ) (wpf ξ)))
      (turnValue (Equiv.Perm V) τ (Wof ξ) (Pf ξ)
        (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ) (Pf ξ) (wpf
          ξ))
        (liftLeaf (routeLiftedU C f conj s C₀) code
          (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated (Pf ξ))) (cf ξ) Y))
      (turnLit (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ) (Pf
        ξ) (wpf ξ))) Y
      (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl (Pf ξ))
          (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
        (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ (Pf ξ) (cf ξ) (Tmf ξ) (Wof ξ) (wpf ξ) Y) (cf ξ)
          0))
  (hrailY : ∀ ξ, ∀ m (_hm : m < (wordCoords (eraseDecorated (Pf ξ)) X (wpf ξ) (cf ξ)).length),
    turnLit (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ) (Pf ξ)
      (wpf ξ)) m = none →
    ¬ TurnRefOK (refOff ξ) (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ)
      (Tmf ξ) (Pf ξ) (wpf ξ)) m →
    ∃ (w : FreeGroup ℕ) (s₀ : Σ t, Fin ((C.datum f conj).slots t)), ∀ Y, (RouteDom readers code
      (fun k ρ => (C.datum f conj).LiftNatural laws (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ
        ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A ρ k)
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated (Pf ξ))) (cf ξ) Y) →
      ∀ (t : Fin d) (x : Fin (C.datum f conj).letters) (i : Fin ((C.datum f conj).readerCount x)),
        (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl (Pf ξ))
            (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
          (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ (Pf ξ) (cf ξ) (Tmf ξ) (Wof ξ) (wpf ξ) Y) (cf
            ξ) 0)[m]? = some t →
        (routeLiftedU C f conj s C₀).kindAt 1 (e₀f ξ) (wordCoords (eraseDecorated (Pf ξ)) X (wpf ξ) (cf ξ))[m] =
          .reader x →
        t.val = i.val →
          (⟨(C.datum f conj).letterSort x, i⟩ : Σ s, Fin ((C.datum f conj).slots s)) =
            FreeGroup.lift (fun j => twSlotList τ (liftLeaf (routeLiftedU C f conj s C₀) code
              (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated (Pf ξ))) (cf ξ) Y j).1
                (liftLeaf (routeLiftedU C f conj s C₀) code
                  (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated (Pf ξ))) (cf ξ) Y j).2) w s₀)
  (hfitY : ∀ ξ, ∀ Y, (RouteDom readers code (fun k ρ => (C.datum f conj).LiftNatural laws
      (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ ((routeLiftedU C f conj s C₀).passage laws)
      (routeMat C₀ f conj) A ρ k) (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated (Pf ξ))) (cf ξ) Y) →
    OracleFits (wpf ξ) (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl (Pf ξ))
        (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
      (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ (Pf ξ) (cf ξ) (Tmf ξ) (Wof ξ) (wpf ξ) Y)
      (fun g σ => (Qw ξ) g (DecoSel.den (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl (Pf ξ))
        (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y)
          σ)) (cf ξ) 0)
  (hcover₀ : ∀ ξ, ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity (e₀f ξ) →
    (j ∈ (psf ξ) ∨ j ∈ wordCoords (eraseDecorated (Pf ξ)) X (wpf ξ) (cf ξ)) ∨
      (routeLiftedU C f conj s C₀).FreeCoord laws (routeMat C₀ f conj) A 1 (e₀f ξ) j)
  (hcover : ∀ ξ, ∀ (g : CExpr (C₀.datum f conj).signature) (ρ : Equiv.Perm V)
      {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
      CExpr.expandVars X (eraseDecorated (Pf ξ)) g = some (E, qs) →
    ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2 →
      (j ∈ qs ∨ j ∈ wordCoords (eraseDecorated (Pf ξ)) X (wpf ξ) g) ∨
        (routeLiftedU C f conj s C₀).FreeCoord laws (routeMat C₀ f conj) A ρ E.2.2 j)
  (hcoup : ∀ ξ, ∀ (ρ : Equiv.Perm V) (k : Fin (C₀.datum f conj).signature.coupons)
    (ℓ : (Fin (∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (e₀f ξ)
      (CExpr.selectOf X (eraseDecorated (Pf ξ)) (hEf ξ)) j) → Fin q) →
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := (C₀.datum f conj).signature) k)),
    CExpr.CouponOccurs X (eraseDecorated (Pf ξ)) (cf ξ) k →
    PosNodes (routeLiftedU C f conj s C₀) hreaders couponOutL τ
      (fun z => liftLeaf (routeLiftedU C f conj s C₀) code
        (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated (Pf ξ))) (cf ξ)
        (rwY C f conj s laws C₀ hq code X (Pf ξ) (cf ξ) (hEf ξ) z))
      (LiftedLetters.textStart (routeLiftedU C f conj s C₀) laws hq (e₀f ξ) (CExpr.selectOf X (eraseDecorated (Pf ξ))
        (hEf ξ))
        Finset.univ τ (occTwist (routeLiftedU C f conj s C₀) X (eraseDecorated (Pf ξ))
          (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated (Pf ξ))) (hEf ξ) M)
        (rwPi C f conj s laws C₀ A act readers hreaders M X hτ (Pf ξ) (cf ξ) (hEf ξ))
        (rwPi_spec C f conj s laws C₀ A act readers hreaders M X hτ (Pf ξ) (cf ξ) (hEf ξ))
        (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
        (occPermitted (routeLiftedU C f conj s C₀) X (eraseDecorated (Pf ξ))
          (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated (Pf ξ))) (hEf ξ) M (routeMat C₀ f conj) A
            readers
          hreaders)
        (fun _ => Finset.mem_univ _) [] (dflt ξ))
      (rwD C f conj s laws C₀ A act readers hreaders hq M X hτ (Pf ξ) (cf ξ) (hEf ξ)) ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) ℓ)

set_option hygiene false in
/-- The walk at a context. -/
local notation "𝕎" => routeWalkFam C f conj s laws C₀ A act readers hreaders hq code hrd hrL M X op hop couponOutL
  carries island tl loT un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof wpf D₀f hEf hlo hdual hmate Hout Qw
  B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup


variable {arity : Ctx → ℕ}
  (harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (𝕎 x).e₀
    (CExpr.selectOf X (𝕎 x).ws (𝕎 x).hE) j)

set_option hygiene false in
/-- The cast of the tuples of the record to the tuples of the text at a context. -/
local notation "𝕔" x => routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X
  (SelAlg.explicit (C.datum f conj)) Finset.univ [] op hop couponOutL carries island arity 𝕎 harity x

set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => RouteD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X
  (SelAlg.explicit (C.datum f conj)) Finset.univ [] op hop couponOutL carries island arity 𝕎 harity x

set_option hygiene false in
/-- The typed decorated program at a context. -/
local notation "ℙ𝕋" x => typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl (Pf x)

set_option hygiene false in
/-- The typed reading of the walk at a context and a tuple of codes. -/
local notation "𝔻𝕋" x => rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ (Pf x) (cf x) (mkf x)
  (Wsf x) (D₀f x)

set_option hygiene false in
/-- The typed oracle of the walk at a context and a tuple of codes. -/
local notation "𝕆𝕣" x => rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ (Pf x) (cf x) (Tmf x) (Wof x)
  (wpf x)

set_option hygiene false in
/-- The walk of the island cores of a context on the tuples of codes. -/
local notation "𝕎ℤ" x => routeCoreWalkFam C f conj s laws C₀ A act readers hreaders hq code hrd hrL M X op hop
  couponOutL carries island tl loT un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof wpf D₀f hEf hlo hdual
  hmate Hout Qw B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup x

set_option hygiene false in
/-- The root of the walk of a text on the tuples of codes. -/
local notation "ℝℤ" x => routeCoreRootFam C f conj s laws C₀ A act readers hreaders hq code hrd hrL M X op hop
  couponOutL carries island tl loT un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof wpf D₀f hEf hlo hdual
  hmate Hout Qw B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup x

set_option hygiene false in
/-- The codes of the cast tuples of a context. -/
local notation "𝕫𝕔" x => fun a => (𝕎 x).cz ((𝕔 x) a)


set_option hygiene false in
/-- The selection algebras of the walk of the text at the cast tuples of a context. -/
local notation "𝔸" x => routeAL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X
  (SelAlg.explicit (C.datum f conj)) Finset.univ [] op hop couponOutL carries island arity 𝕎 harity x

set_option hygiene false in
/-- The output handles of the walk of the text at the cast tuples of a context. -/
local notation "ℍ" x => routeHoutL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X
  (SelAlg.explicit (C.datum f conj)) Finset.univ [] op hop couponOutL carries island arity 𝕎 harity x

set_option hygiene false in
/-- The root of the walk of the text at the cast tuples of a context. -/
local notation "ℝ" x => routeWalkRoot C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X
  (SelAlg.explicit (C.datum f conj)) Finset.univ [] op hop couponOutL carries island arity 𝕎 harity x

/-- **An island core reached by the walk of the text on the tuples of the record is a visited core of the text**
(`rowVisit_mem_visitedCores` at the root of the walk, the expression of the text at the right lift `1`). -/
theorem routeCoreVisit_mem (x : Ctx)
    {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun a => ((𝔸 x) a).Sel) d}
    {t : ℕ} (hv : RowVisitsAt code act (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t)
    {cl U : CExpr (C₀.datum f conj).signature} (hn : v.node = .comp cl U) (hI : island (.comp cl U) = true)
    (σ₀ : Equiv.Perm V) :
    (EvenProg.rootAt t (.comp cl U), U, t + cl.tokens.length, v.ρ) ∈
      visitedCores (𝕎 x).inProgram (𝕎 x).outP carries island (𝕎 x).c 1 σ₀ :=
  EvenProg.rowVisit_mem_visitedCores hv hn hI σ₀

/-- **Two island cores reached on the tuples of codes ending at the same token are equal**: a core reached on the
tuples of the record and a core reached on the tuples of codes with the same root token, read through the codes, are
the same core at the same first token (`RowVisitsAt.eq_of_end`). -/
theorem routeCoreVisit_eq (x : Ctx)
    {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun a => ((𝔸 x) a).Sel) d}
    {t : ℕ} (hv : RowVisitsAt code act (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t)
    {vR : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (psf x).length → Fin d)
      (fun z => ((𝕎ℤ x).AL z).Sel) d} {tq : ℕ}
    (hvR : RowVisitsAt code act (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).ws (𝕎ℤ x).AL (𝕎ℤ x).HoutL carries island (ℝℤ x) vR tq)
    (hroot : EvenProg.rootAt t v.node = EvenProg.rootAt tq vR.node) :
    v = vR.comap (𝕫𝕔 x) ∧ t = tq := by
  obtain ⟨w, hw, rfl⟩ := RowVisitsAt.exists_comap (𝕫𝕔 x) (AL := (𝕎ℤ x).AL) (HoutL := (𝕎ℤ x).HoutL) (v₀ := ℝℤ x) hv
  have h1 := EvenProg.tokens_length_pos w.node
  have h2 := EvenProg.tokens_length_pos vR.node
  have he : t + w.node.tokens.length = tq + vR.node.tokens.length := by
    have e : (RowVisit.comap (𝕫𝕔 x) w).node = w.node := rfl
    rw [e] at hroot
    simp only [EvenProg.rootAt] at hroot
    omega
  obtain ⟨rfl, rfl⟩ := RowVisitsAt.eq_of_end _ (ℝℤ x) rfl hw hvR he
  exact ⟨rfl, rfl⟩

end CoreFamily

end SymPlGH.Record.Direct
