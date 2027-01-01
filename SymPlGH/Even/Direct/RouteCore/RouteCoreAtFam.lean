module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkFamily
public import SymPlGH.Even.Direct.RouteCore.RouteCoreCover
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWalkComap
public import SymPlGH.Evaluation.Odd.Record.Core.CoreReadTurns
public import SymPlGH.Evaluation.Odd.Record.Core.CoreReadDomain
public import SymPlGH.Evaluation.Odd.Record.Core.CoreReadBounds
public import SymPlGH.Evaluation.Odd.Record.Row.RowVisitComap

/-!
# The facts of the visited island cores of the walks of a family from their readings on the tuples of codes

Lemmas 14.36 and 14.37. At a context of a family the walk of the island cores
on the tuples of codes (`routeCoreWalkFam`) is the walk of the cores of the walk of the text on the tuples of the
record read through the codes of the cast tuples. The island oracle of a core agrees with the typed oracle of the walk
below the word nodes of the text, so its turn tuples are those of the oracle of the walk (`routeCore_turnsK_eq`,
`routeCore_selTurns_eq`), and the places and the shapes of the readings of a core on the tuples of codes give the
facts of the core at the route (`routeCoreAtOfCodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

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

/-- **The walk of the island cores of a context on the tuples of codes** (Lemmas 14.36 and 14.37): the codes,
the action and the permutations of the input and output words and the word program of the walk of the text, its
selection algebras at the typed readings of the tuples of codes and its output handles retyping their outputs. -/
def routeCoreWalkFam (x : Ctx) : CoreWalk (C.datum f conj) (C₀.datum f conj).signature (Equiv.Perm V) d
    ((routeLiftedU C f conj s C₀).moveSel readers hreaders) (Fin (psf x).length → Fin d) :=
  ⟨code, act, (𝕎 x).inProgram, (𝕎 x).outP, (𝕎 x).ws,
    fun z => rwAL C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ (Pf x) (cf x) (mkf x)
      (Wsf x) (D₀f x) hlo hdual hmate (List.ofFn z),
    fun z => rwHO C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ (Pf x) (cf x) (mkf x)
      (Wsf x) (D₀f x) hlo hdual hmate (List.ofFn z) (Hout x (List.ofFn z))⟩

set_option hygiene false in
/-- The walk of the island cores of a context on the tuples of codes. -/
local notation "𝕎ℤ" x => routeCoreWalkFam C f conj s laws C₀ A act readers hreaders hq code hrd hrL M X op hop
  couponOutL carries island tl loT un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof wpf D₀f hEf hlo hdual
  hmate Hout Qw B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup x

/-- **The root of the walk of a text on the tuples of codes**: the expression of the text at the offset `0`, the right
lift `1`, the tuple of codes and the empty input selection. -/
def routeCoreRootFam (x : Ctx) :
    RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (psf x).length → Fin d)
      (fun z => ((𝕎ℤ x).AL z).Sel) d :=
  ⟨cf x, 0, 1, fun z => List.ofFn z, fun z => ((𝕎ℤ x).AL z).lit []⟩

set_option hygiene false in
/-- The root of the walk of a text on the tuples of codes. -/
local notation "ℝℤ" x => routeCoreRootFam C f conj s laws C₀ A act readers hreaders hq code hrd hrL M X op hop
  couponOutL carries island tl loT un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof wpf D₀f hEf hlo hdual
  hmate Hout Qw B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup x

set_option hygiene false in
/-- The codes of the cast tuples of a context. -/
local notation "𝕫𝕔" x => fun a => (𝕎 x).cz ((𝕔 x) a)

set_option hygiene false in
/-- The turn tuples of the oracle of the walk of the text at the tuples of codes. -/
local notation "𝕋ℤ" x => fun (c : CExpr (C₀.datum f conj).signature) (off : ℕ) (_ : Equiv.Perm V)
  (z : Fin (psf x).length → Fin d) => oracleTurns hrd (SelAlg.explicit (C.datum f conj))
    (fun k => (decoAlg (ℙ𝕋 x) ((𝔻𝕋 x) (List.ofFn z))).den ((𝕆𝕣 x) (List.ofFn z) k)) c off

variable {Kmax Omax : ℕ} {eΞ : BitEncoding (CoreShape Kmax Omax)} {bits : BitEncoding Ctx} {r : ℕ} {Θ : Type}
  {eΘ : BitEncoding Θ} (Kd : DescLabels bits q r arity (stripDescBits eΞ) eΘ)
  {lawsE : (C.datum f conj).Laws} (ME : MoritaLines (C.datum f conj) lawsE) (hsizeE : ∀ b, 0 < ME.size b)
  (Λ : Type) [CommGroup Λ] (val : Λ →* L.Kˣ)

/-- **The facts of a visited core at the route from its readings on the tuples of codes** (Lemmas 14.36 and 14.37):
a core reached by the walk of the text on the tuples of codes, with the places and the shapes of its readings at the
walk of the cores on the tuples of codes (`routeCoreWalkFam`) on a domain containing the codes of the cast tuples of
the domain, at the turn tuples of an island oracle equal to the typed oracle of the walk below the word nodes of the
text, read off its first `KT + 1` slots at the leaves, these being its turn tuples at the reached leaves, with
labels agreeing on the domain with the labels at the codes. The visit, the walk and
the evaluator are read on the tuples of the record through the codes of the cast tuples (`RowVisitsAt.comap`,
`CoreReadPlaces.comap`, `CoreReadShapes.comap`), the turn tuples are those of the oracle of the walk of the text
(`CoreReadPlaces.congr_turns`, `oracleTurns_congr_den`, at offsets inside the word nodes of the text by
`coreReached_off_le`), and the domain and the labels are those of the record (`CoreReadPlaces.mono_dom`,
`CoreReadPlaces.congr_labels`). -/
def routeCoreAtOfCodes (x : Ctx) {leafL : ℕ → Bool} {carriesC : Fin (C₀.datum f conj).signature.coupons → Bool}
    {kindAt : ℕ → ℕ} {y : ℕ × CExpr (C₀.datum f conj).signature × ℕ × Equiv.Perm V} (t : ℕ)
    (vR : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (psf x).length → Fin d)
      (fun z => ((𝕎ℤ x).AL z).Sel) d)
    (hvz : RowVisitsAt code act (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).ws (𝕎ℤ x).AL (𝕎ℤ x).HoutL carries island (ℝℤ x) vR t)
    (cl U : CExpr (C₀.datum f conj).signature) (hn : vR.node = .comp cl U)
    (hy : y = (EvenProg.rootAt t vR.node, U, t + cl.tokens.length, vR.ρ)) (β : ℕ)
    (Ev : CoreEval (𝕎ℤ x) ME hsizeE Λ val) (ok : Equiv.Perm V → Fin ME.blocks → Prop) (localL stripL : ℕ → Bool)
    (nC : ℕ) (ξ : ℕ → CoreShape Kmax Omax) (posD : ℕ → Fin ME.blocks → ℕ) (tokOfBlock : ℕ → ℕ)
    (hdir : coreDirN Ev.P + 1 ≤ r) (hr : ∀ b, (C.datum f conj).readerCount b ≤ d) (KT : ℕ)
    (OZ : (z : Fin (psf x).length → Fin d) → ℕ → (decoAlg (ℙ𝕋 x) ((𝔻𝕋 x) (List.ofFn z))).Sel)
    (hOr : ∀ z k, k < nWord (cf x) → OZ z k = (𝕆𝕣 x) (List.ofFn z) k)
    (Dz : (Fin (psf x).length → Fin d) → Prop) (hDz : ∀ a, (𝔻 x) a → Dz ((𝕫𝕔 x) a))
    (labZ : ℕ × ℕ × (CoreShape Kmax Omax × Option ℕ) → (Fin (psf x).length → Fin d) → Fin r)
    (labDZ : Θ → (Fin (psf x).length → Fin d) → Fin r)
    (hlab : ∀ dsc a, (𝔻 x) a → Kd.labR x dsc a = labZ dsc ((𝕫𝕔 x) a))
    (hlabD : ∀ t' a, (𝔻 x) a → Kd.labD x t' a = labDZ t' ((𝕫𝕔 x) a))
    (HPz : CoreReadPlaces (𝕎ℤ x) Ev ok Dz localL stripL leafL nC carriesC
      (fun c off _ z => oracleTurns hr _ (OZ z) c off) (fun c off _ z => oracleTurnsK hr _ (OZ z) KT c off) ξ
      (descPos (Kd.readP.run x) y.1) posD tokOfBlock (Kd.readP.run x) Kd.valsProgram.run labZ (Kd.dirP.run x) labDZ hdir
      (CoreVisit.armCR (𝕎ℤ x) (EvenProg.rowCoreVisit (𝕎ℤ x) vR) cl U, t + cl.tokens.length, β))
    (HSz : CoreReadShapes (𝕎ℤ x) Ev Dz localL stripL leafL nC carriesC
      (fun c off _ z => oracleTurns hr _ (OZ z) c off) (fun c off _ z => oracleTurnsK hr _ (OZ z) KT c off) ξ
      tokOfBlock (EvenProg.rowCoreVisit (𝕎ℤ x) vR) cl U (t + cl.tokens.length) β)
    (hKP : ∀ w tv st, CoreReachedAt (𝕎ℤ x) Ev leafL nC carriesC
        (CoreVisit.armCR (𝕎ℤ x) (EvenProg.rowCoreVisit (𝕎ℤ x) vR) cl U, t + cl.tokens.length, β) (w, tv, st) →
      coreKind localL stripL leafL w.row.node = .leaf → ∀ z, Dz z →
        oracleTurnsK hr _ (OZ z) KT w.row.node w.row.off = oracleTurns hr _ (OZ z) w.row.node w.row.off)
    (hkind : ∀ p, CoreReachedAt (𝕎ℤ x) Ev leafL nC carriesC
        (CoreVisit.armCR (𝕎ℤ x) (EvenProg.rowCoreVisit (𝕎ℤ x) vR) cl U, t + cl.tokens.length, β) p →
      (kindAt (EvenProg.rootAt p.2.1 p.1.row.node) = 0 → coreKind localL stripL leafL p.1.row.node = .leaf) ∧
      (kindAt (EvenProg.rootAt p.2.1 p.1.row.node) = 1 → ∃ f₁ g₁, p.1.row.node = .comp f₁ g₁ ∧
        coreKind localL stripL leafL (.comp f₁ g₁) = .local ∧
        tokOfBlock (coreArmBlock (𝕎ℤ x) Ev leafL nC carriesC p.2.2 f₁) = EvenProg.rootAt p.2.1 p.1.row.node))
    (hin : ∃ inL : (Fin (arity x) → Fin q) → Σ a : Fin (C₀.datum f conj).letters, Fin (readers a),
      (∀ a, (𝔻 x) a → ((𝕎ℤ x).AL ((𝕫𝕔 x) a)).den (vR.σ ((𝕫𝕔 x) a)) = [inL a]) ∧
      ∃ dsc, (Kd.readP.run x)[descPos (Kd.readP.run x) y.1 y.1]? = some dsc ∧
        ∀ a, (𝔻 x) a → (Kd.labR x dsc a : ℕ) =
          valueCode readers d (CoreShape.inLetter (Kmax := Kmax) (Omax := Omax)) (coreInValue (d := d) (inL a)))
    (hcl : ∃ dsc, (Kd.readP.run x)[descPos (Kd.readP.run x) y.1 (y.2.2.1 - 1)]? = some dsc ∧
      ∃ k : Fin (Kmax + 1),
        (∀ a, (𝔻 x) a → ((vR.y ((𝕫𝕔 x) a)).take (nVars cl) ++
          oracleTurns hrd (SelAlg.explicit (C.datum f conj)) ((𝕎 x).O ((𝕔 x) a)) cl vR.off).length = k) ∧
        ∀ a, (𝔻 x) a → (Kd.labR x dsc a : ℕ) = valueCode readers d (CoreShape.closure (Omax := Omax) k)
          (coreClosureValue (EvenProg.rowCoreVisit ((𝕎ℤ x).comap (𝕫𝕔 x)) (vR.comap (𝕫𝕔 x))) cl
            (oracleTurns hrd (SelAlg.explicit (C.datum f conj)) ((𝕎 x).O ((𝕔 x) a)) cl vR.off) a)) :
    RouteCoreAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X (SelAlg.explicit (C.datum f conj))
      Finset.univ [] op hop couponOutL carries island arity 𝕎 harity Kd ME hsizeE Λ val x leafL carriesC kindAt y where
  t := t
  vr := vR.comap (𝕫𝕔 x)
  hv := hvz.comap (𝕫𝕔 x)
  cl := cl
  U := U
  hn := hn
  hy := hy
  β := β
  Ev := Ev.comap (𝕎ℤ x) (𝕫𝕔 x)
  ok := ok
  localL := localL
  stripL := stripL
  nC := nC
  ξ := ξ
  posD := posD
  tokOfBlock := tokOfBlock
  hdir := hdir
  HP := by
    have hb : ∀ w tv st, CoreReachedAt (𝕎ℤ x) Ev leafL nC carriesC
        (CoreVisit.armCR (𝕎ℤ x) (EvenProg.rowCoreVisit (𝕎ℤ x) vR) cl U, t + cl.tokens.length, β) (w, tv, st) →
        w.row.off + nWord w.row.node ≤ nWord (cf x) := fun w tv st h => by
      have h' := coreReached_off_le (Wk := 𝕎ℤ x) (Ev := Ev) hvz.row_visits hn h
      simpa [routeCoreRootFam] using h'
    have HP' := (HPz.congr_turns (turnsL' := 𝕋ℤ x) (turnsP' := 𝕋ℤ x)
      (fun w tv st f₁ g₁ hR hw _ z _ => by
        show oracleTurns hr _ (OZ z) f₁ w.row.off = _
        refine oracleTurns_congr_den hr hrd f₁ w.row.off fun k _ hk' => ?_
        have h1 := hb w tv st hR
        rw [hw] at h1
        simp only [nWord] at h1
        rw [hOr z k (by omega)]
        rfl)
      (fun w tv st hR hk z hz => by
        show oracleTurnsK hr _ (OZ z) KT w.row.node w.row.off = _
        rw [hKP w tv st hR hk z hz]
        refine oracleTurns_congr_den hr hrd w.row.node w.row.off fun k _ hk' => ?_
        have h1 := hb w tv st hR
        rw [hOr z k (by omega)]
        rfl))
    exact ((HP'.comap (𝕫𝕔 x)).mono_dom hDz).congr_labels (fun dsc a ha => hlab dsc a ha)
      (fun t' a ha => hlabD t' a ha)
  HS := by
    have hb : ∀ w tv st, CoreReachedAt (𝕎ℤ x) Ev leafL nC carriesC
        (CoreVisit.armCR (𝕎ℤ x) (EvenProg.rowCoreVisit (𝕎ℤ x) vR) cl U, t + cl.tokens.length, β) (w, tv, st) →
        w.row.off + nWord w.row.node ≤ nWord (cf x) := fun w tv st h => by
      have h' := coreReached_off_le (Wk := 𝕎ℤ x) (Ev := Ev) hvz.row_visits hn h
      simpa [routeCoreRootFam] using h'
    have HS' := (HSz.congr_turns (turnsL' := 𝕋ℤ x) (turnsP' := 𝕋ℤ x)
      (fun w tv st f₁ g₁ hR hw _ z _ => by
        show oracleTurns hr _ (OZ z) f₁ w.row.off = _
        refine oracleTurns_congr_den hr hrd f₁ w.row.off fun k _ hk' => ?_
        have h1 := hb w tv st hR
        rw [hw] at h1
        simp only [nWord] at h1
        rw [hOr z k (by omega)]
        rfl)
      (fun w tv st hR hk z hz => by
        show oracleTurnsK hr _ (OZ z) KT w.row.node w.row.off = _
        rw [hKP w tv st hR hk z hz]
        refine oracleTurns_congr_den hr hrd w.row.node w.row.off fun k _ hk' => ?_
        have h1 := hb w tv st hR
        rw [hOr z k (by omega)]
        rfl))
    exact (HS'.comap (𝕫𝕔 x)).mono_dom hDz
  hkind p hp := by
    obtain ⟨pz, hpz, rfl⟩ := CoreReachedAt.exists_comap (𝕎ℤ x) Ev (𝕫𝕔 x) leafL nC carriesC
      (p₀ := (CoreVisit.armCR (𝕎ℤ x) (EvenProg.rowCoreVisit (𝕎ℤ x) vR) cl U, t + cl.tokens.length, β)) hp
    exact hkind pz hpz
  hin := hin
  hcl := hcl

end CoreFamily

end SymPlGH.Record.Direct
