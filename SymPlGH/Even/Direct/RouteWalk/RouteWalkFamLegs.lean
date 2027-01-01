module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkFamily
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkLegTD

/-!
# The walks of the texts of a family as walks at the typed datum

See Lemmas 14.36 and 14.37, read at the lifts of the letters (Lemmas 13.25 and 14.37): the walk at every context of a
family (`routeWalkFam`) is defined on the compressed program of the context, with the relifting algebras and the output
handles at the typed reading of the codes of its tuples, so it is the walk at the typed datum (`RouteLegTD`) once the
environment of the leaves gives the base of an expression at every tuple of the domain, with the walk facts there
(`routeFamLegTD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  SmallToks ntok WRes wgRsBits)

section Legs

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

variable {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {lawsT : (C.datum f conj).Laws}
  {MT : MoritaLines (C.datum f conj) lawsT} {hsizeT : ∀ b, 0 < MT.size b} (Tb : EvenTables MT hsizeT Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ)
  (leafRP leafOP : Program (WEnvL Tb Gl (C₀.datum f conj) (Equiv.Perm V) d ×
      WFrame (LiftSt (Equiv.Perm V) (C.datum f conj).Perms)
        (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))))
    (WRes (Fin MT.blocks → Tb.Entry) (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))))
    (prodBitEncoding (wenvLBits Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d)
      (wgFrBits (liftStBits (C.datum f conj) (Equiv.Perm V)) (aToksBits (C.datum f conj) (Equiv.Perm V))))
    (wgRsBits (aToksBits (C.datum f conj) (Equiv.Perm V)) Tb LB))
  (islandColP : Program (WEnvL Tb Gl (C₀.datum f conj) (Equiv.Perm V) d ×
      (WFrame (LiftSt (Equiv.Perm V) (C.datum f conj).Perms)
        (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))) ×
      List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V)))) (Fin MT.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d)
      (prodBitEncoding (wgFrBits (liftStBits (C.datum f conj) (Equiv.Perm V))
        (aToksBits (C.datum f conj) (Equiv.Perm V))) (aToksBits (C.datum f conj) (Equiv.Perm V)))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) (bits : BitEncoding Ctx)
  (envInP : Program (Ctx × List (Fin d))
    (((CExpr (C₀.datum f conj).signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding bits (listBitEncoding (finBitEncoding d)))
    (EvenProg.envLInBits Tb LB Gl (R₀ := C₀.datum f conj) (d := d)))
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ}
  (code₀ : (C₀.datum f conj).Perms ↪ Fin d₀) (Cw ew : ℕ)

set_option hygiene false in
/-- The walk at every context. -/
local notation "𝕎𝔽" => routeWalkFam C f conj s laws C₀ A act readers hreaders hq code hrd hrL M X op hop couponOutL
  carries island tl loT un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof wpf D₀f hEf hlo hdual hmate Hout Qw
  B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup

set_option hygiene false in
/-- The walk at a context. -/
local notation "𝕎" ξ:max => routeWalkFam C f conj s laws C₀ A act readers hreaders hq code hrd hrL M X op hop
  couponOutL carries island tl loT un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof wpf D₀f hEf hlo hdual hmate
  Hout Qw B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup ξ

set_option hygiene false in
/-- The tuples of the text at a context. -/
local notation "𝕋" ξ:max => RouteTuples C f conj s laws C₀ hq X (𝕎 ξ).ws (𝕎 ξ).hE

set_option hygiene false in
/-- The codes of a tuple of the text at a context. -/
local notation "𝕐" ξ:max z:max => rwY C f conj s laws C₀ hq code X (Pf ξ) (cf ξ) (hEf ξ) z

set_option hygiene false in
/-- The values of the decorations at the codes `Y` at a context. -/
local notation "𝕍" ξ:max Y:max => fun h => (pairValue hτ.act hτ.mul (Wsf ξ) (liftLeaf (routeLiftedU C f conj s C₀) code
  (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated (Pf ξ))) (cf ξ) Y) h).left

set_option hygiene false in
/-- The twists of the decorations at a context. -/
local notation "𝕂" ξ:max => routeKappaL (routeLiftedU C f conj s C₀) X (eraseDecorated (Pf ξ)) (cf ξ) (mkf ξ) (Wsf ξ)
  (Pf ξ)

set_option hygiene false in
/-- The relifting algebra at the codes `Y` at a context. -/
local notation "𝔸𝕃" ξ:max Y:max => rwAL C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ
  (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) hlo hdual hmate Y

set_option hygiene false in
/-- The typed program at a context. -/
local notation "ℙ𝕋" ξ:max => typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl (Pf ξ)

set_option hygiene false in
/-- The environment of the leaves at a context, at the codes `y` and the base `b`. -/
local notation "𝔼" ξ:max y:max b:max => (EvenProg.envLP Tb LB Gl (routeLiftedU C f conj s C₀) X letterP letter_run code
  act code₀).run ((((𝕎 ξ).c, Pf ξ), y), b)

set_option hygiene false in
/-- The walk facts at the environment of the leaves. -/
local notation "𝕃𝕎" => TDLegWalk Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀) readers
  hreaders un hun act leafRP leafOP islandColP islandTokProgram carries X code
  (moveRtProgram (routeLiftedU C f conj s C₀) readers hreaders un hun act)

/-- **The walk of the text at every context of a family is the walk at the typed datum**
(Lemmas 13.25, 14.36 and 14.37):
the walk at a context (`routeWalkFam`) has the word program, the permutations, the offset `0`, the empty root selection,
the relifting algebras and the output handles of its compressed program at the typed reading of the codes of every tuple
(`rwAL`), so `RouteLegTD.ofBase` applies with these fields by their definitions, from the base `b ξ z` of the
environment at the codes of every tuple of the domain, its facts as the base of an expression at the typed reading of
the tuple (`hEB`) and the walk facts at the environment of the leaves (`W`). -/
def routeFamLegTD
    (b : ∀ ξ, (𝕋 ξ) → EvenProg.TDBase Tb Gl)
    (henv : ∀ ξ z, envInP.run (ξ, List.ofFn ((𝕎 ξ).cz z)) = ((((𝕎 ξ).c, Pf ξ), List.ofFn ((𝕎 ξ).cz z)), b ξ z))
    (hact1 : ∀ t, act t 1 = 1) (hact' : ∀ g, act 1 g = g)
    (yB : ∀ ξ, (𝕋 ξ) → List (Fin d)) (cB : ∀ ξ, (𝕋 ξ) → CExpr (C.datum f conj).signature)
    (PB : ∀ ξ, (𝕋 ξ) → DecoProgram) (KB : ∀ ξ, (𝕋 ξ) → ℕ) (lens : ∀ ξ, (𝕋 ξ) → List ℕ)
    (vals : ∀ ξ, (𝕋 ξ) → List (C.datum f conj).Perms)
    (hEB : ∀ ξ z, (𝕎 ξ).D z → EvenProg.EnvBase Tb Gl code (yB ξ z) (cB ξ z) (ℙ𝕋 ξ)
      (tdReading (D₀f ξ (𝕐 ξ z)) loT un hcount (𝕍 ξ (𝕐 ξ z)) (Pf ξ) act (𝕂 ξ)) (lens ξ z) (vals ξ z) (KB ξ z)
      (EvenProg.tdEnv Tb Gl code (PB ξ z) (cB ξ z) (yB ξ z) (b ξ z)))
    (W : ∀ ξ z, (𝕎 ξ).D z → (𝕃𝕎) (fun z => 𝔸𝕃 ξ (𝕐 ξ z)) (fun _ σ => σ.1) Cw ew (List.ofFn ((𝕎 ξ).cz z))
      (𝕎 ξ).c (Pf ξ) z (𝕎 ξ).HoutL island (𝔼 ξ (List.ofFn ((𝕎 ξ).cz z)) (b ξ z)))
    (ξ : Ctx) :
    RouteLegTD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X (SelAlg.explicit (C.datum f conj))
      Finset.univ [] op hop couponOutL carries island 𝕎𝔽 Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits
      envInP letterP letter_run code₀ Cw ew hunlo hS hτ ξ :=
  RouteLegTD.ofBase (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act)
    (readers := readers) (hreaders := hreaders) (hq := hq) (code := code) (hrd := hrd) (hrL := hrL) (M := M) (τ := τ)
    (X := X) (Asel := SelAlg.explicit (C.datum f conj)) (Φ := Finset.univ) (words := []) (op := op) (hop := hop)
    (couponOutL := couponOutL) (carries := carries) (island := island) (RW := 𝕎𝔽) (Tb := Tb) (LB := LB) (Gl := Gl)
    (un := un) (hun := hun) (leafRP := leafRP) (leafOP := leafOP) (islandColP := islandColP)
    (islandTokProgram := islandTokProgram) (bits := bits) (envInP := envInP) (letterP := letterP) (letter_run := letter_run)
    (code₀ := code₀) (Cw := Cw) (ew := ew) (hunlo := hunlo) (hS := hS) (hτ := hτ) (x := ξ) (P₀ := Pf ξ)
    (b := b ξ) (PT := ℙ𝕋 ξ)
    (DT := fun z => tdReading (D₀f ξ (𝕐 ξ z)) loT un hcount (𝕍 ξ (𝕐 ξ z)) (Pf ξ) act (𝕂 ξ))
    (tl := tl) (loT := loT) (hcount := hcount) (D₀ := fun z => D₀f ξ (𝕐 ξ z)) (vals' := fun z => 𝕍 ξ (𝕐 ξ z))
    (κ := 𝕂 ξ) (hlo := hlo) (hdual := hdual) (hmate := hmate) (HoutL := (𝕎 ξ).HoutL) (hws := rfl) (hinP := rfl)
    (houtP := rfl) (hoff₀ := rfl) (hAL := fun _ => rfl) (hσ₀ := fun _ => rfl) (hHoutL := HEq.rfl) (henv := henv ξ)
    (hact1 := hact1) (hact' := hact') (yB := yB ξ) (cB := cB ξ) (PB := PB ξ) (KB := KB ξ) (lens := lens ξ)
    (vals := vals ξ) (hEB := hEB ξ) (W := W ξ) (hPT := rfl) (hDT := fun _ => rfl)

end Legs

end SymPlGH.Record.Direct
