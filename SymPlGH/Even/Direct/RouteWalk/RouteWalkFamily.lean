module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkInst

/-!
# The walks of the texts of the route along a family of contexts

See Lemmas 14.36 and 14.37: at every context `ξ` of a family, the walk of the supports at the
text of the context (`routeWalkAt`) on its compressed program `Pf ξ` and its compressed expression `cf ξ`, with the
inputs of the walk at every context (`routeWalkFam`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

section Family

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

/-- **The walk of the supports at the text of every context of a family** (Lemma 14.36; `routeWalkAt` at the compressed
program and the compressed expression of the context). -/
def routeWalkFam (ξ : Ctx) :
    RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X (SelAlg.explicit (C.datum f conj))
      Finset.univ [] op hop couponOutL carries island :=
  routeWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M X op hop couponOutL carries island tl loT un
    hun hunlo hS hcount hreaders₀ hτ (Pf ξ) (cf ξ) (mkf ξ) (Tmf ξ) (Wsf ξ) (Wof ξ) (wpf ξ) (D₀f ξ) (hEf ξ)
    hlo hdual hmate (Hout ξ) (Qw ξ) (B ξ) (dflt ξ) (refOff ξ) (hclosed ξ) (hD ξ) (hRD ξ) (hwb ξ) (hwn ξ) hpos (htvY ξ)
      (hrailY ξ) (hfitY ξ) (hcover₀ ξ) (hcover ξ) (hcoup ξ)

set_option hygiene false in
/-- The walk at a context. -/
local notation "𝕎" => routeWalkFam C f conj s laws C₀ A act readers hreaders hq code hrd hrL M X op hop couponOutL
  carries island tl loT un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof wpf D₀f hEf hlo hdual hmate Hout Qw
  B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup

end Family

end SymPlGH.Record.Direct
