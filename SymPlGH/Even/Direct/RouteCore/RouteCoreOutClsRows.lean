module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreBaseTurns
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkFieldsLines
public import SymPlGH.Evaluation.Odd.Record.Core.CoreOutClsMoves
public import SymPlGH.Evaluation.Odd.Record.Row.RowOutClsComap
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The output classes of the walk of an island core of a context are preserved

Lemma 14.36 (in its proof a relabelled table is the pullback of a native support and is preserved), Lemma 14.37 (the
enlarged recursion), Lemmas 14.36 and 14.37, with Lemma 12.4.

At a visited island core of a context, read on the tuples of the record through the codes of the cast tuples, the
output class of every visit reached from the enlarged root and read by the evaluator is the output class of its row
(`coreOutCls_eq_outCls_of_reached`), a node reached by the walk of the cores without islands. That row is the row of
the walk of the text read through the cast (`RowVisits.exists_comap`), whose output classes are preserved when its
output letters are lines at every lift (`routeFields_closedO_lines`); they are, at the visits of the core
(`hlines`). Read through the cast, which commutes with the operation, the output classes stay preserved
(`RowVisit.outCls_comap_dom`), the premise `hoc` of the segments of the cores (`routeCore_hoc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (PB NB BB tableB lensOf WInfo wIsB windowsOf nameLetterProgram)
open SymPlGH.Record.Direct.CutGraph (kPSB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  SmallToks ntok WRes wgRsBits colBits plBits pcolBits svColBits NoDupRef letterBits permsBits swBits eBits TDBase)

section RouteCoreAtX

attribute [local instance] Classical.propDecidable

variable {Vt : Type} [Fintype Vt] [DecidableEq Vt] {K' : Type} [Field K'] {e' : K' →+* ℂ} {nms : List ℕ}
  {dimOf : ℕ → ℕ}
  (TDd : EvenDatumCore K' e' (typedNames Vt nms) (typedDimOf dimOf)) {L : ExactFieldPresentation} [StarRing L.K] (fd :
      ℂ → L.K)
  (cj : L.K →+* L.K) (sV : Letter → Equiv.Perm Vt) (laws : (TDd.datum fd cj).Laws)
  (Cd : EvenDatumCore K' e' nms dimOf)
  (railT : Letter → Bool)
  {table : ℕ → (u v : Word) → Option (OExpr (Cd.datum fd cj).signature (u.map Cd.lo) (v.map Cd.lo))}

set_option hygiene false in
/-- The expansion of the route at its table. -/
local notation "XF" => (Cd.routeExpansion fd cj railT table)

variable
  (A : Equiv.Perm Vt → Matrix (TDd.datum fd cj).Reg (TDd.datum fd cj).Reg L.K)
  (act : Equiv.Perm Vt → (TDd.datum fd cj).Perms → (TDd.datum fd cj).Perms)
  (hreaders : ∀ l a, (TDd.datum fd cj).readerCount ((routeLiftedU TDd fd cj sV Cd).lo l a) = (Cd.datum fd
      cj).readerCount a)
  {q : ℕ} (hq : (TDd.datum fd cj).slotWidth ≤ q)
  {d : ℕ} (code : (TDd.datum fd cj).Perms ↪ Fin d) (hrd : ∀ a, (TDd.datum fd cj).readerCount a ≤ d)
  (hrL : ∀ a, (Cd.datum fd cj).readerCount a ≤ d) (M : MoritaLines (TDd.datum fd cj) laws)
  {τ : Equiv.Perm Vt → Equiv.Perm (Σ t, Fin ((TDd.datum fd cj).slots t))}
  (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((TDd.datum fd cj).sortFrame hq Finset.univ) op)
  (couponOutL : Equiv.Perm Vt → Fin (Cd.datum fd cj).signature.coupons → (TDd.datum fd cj).Perms → TSel (Cd.datum fd
      cj).readerCount →
    TSel (Cd.datum fd cj).readerCount)
  (carries : Fin (Cd.datum fd cj).signature.coupons → Bool) (island : CExpr (Cd.datum fd cj).signature → Bool)
  (un : Fin (TDd.datum fd cj).letters → Fin (Cd.datum fd cj).letters)
  (hun : ∀ x, (TDd.datum fd cj).readerCount x = (Cd.datum fd cj).readerCount (un x))
  (hunlo : ∀ l a, un ((routeLiftedU TDd fd cj sV Cd).lo l a) = a)
  (hS : (routeLiftedU TDd fd cj sV Cd).ActsOnSorts (Cd.datum fd cj).readerCount hreaders act)
  (hcount : ∀ a, (Cd.datum fd cj).readerCount (un a) = (TDd.datum fd cj).readerCount a)
  (hreaders₀ : ∀ l a, (TDd.datum fd cj).readerCount ((routeLiftedU TDd fd cj sV Cd).lo l a) =
    (Cd.datum fd cj).readerCount a)
  (hτ : SlotTwist (routeLiftedU TDd fd cj sV Cd) A act (Cd.datum fd cj).readerCount hreaders τ)
  {Ctx : Type} (Pf : Ctx → DecoProgram) (cf : Ctx → CExpr (Cd.datum fd cj).signature) (mkf : Ctx → StartMarks)
  (Tmf : Ctx → List (ℕ × DecoSel (Cd.datum fd cj) ℕ)) (Wsf Wof : Ctx → List GroupWordNode)
  (wpf : Ctx → CExpr (Cd.datum fd cj).signature → List ℕ)
  (D₀f : Ctx → List (Fin d) → DecoReading (Cd.datum fd cj))
  {e₀f : Ctx → OExpr (Cd.datum fd cj).signature [] []} {psf : Ctx → List ℕ}
  (hEf : ∀ ξ, CExpr.expandVars (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)) (cf ξ) = some (⟨[], [],
      e₀f ξ⟩, psf ξ))

variable
  (hlo : ∀ x l, TDd.lo ((routeTypedLetter nms sV) x l) = (routeLiftedU TDd fd cj sV Cd).lo l ((Cd.routeExpansion fd cj
      railT table).letterOf x))
  (hdual : ∀ x l, (routeTypedLetter nms sV) (dualLetter x) ((routeLiftedU TDd fd cj sV Cd).σ ((Cd.routeExpansion fd cj
      railT table).letterOf x) * l) = dualLetter ((routeTypedLetter nms sV) x l))
  (hmate : ∀ x, (routeLiftedU TDd fd cj sV Cd).σ ((Cd.routeExpansion fd cj railT table).letterOf (dualLetter x)) =
    ((routeLiftedU TDd fd cj sV Cd).σ ((Cd.routeExpansion fd cj railT table).letterOf x))⁻¹)
  (Hout : ∀ ξ, (Y : List (Fin d)) → CExpr (Cd.datum fd cj).signature → List (Fin d) → ℕ → Equiv.Perm Vt →
      (rwAL TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT table)
          (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hτ (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ)
        (D₀f ξ) hlo hdual hmate Y).Sel →
      (rwAL TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT table)
          (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hτ (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ)
        (D₀f ξ) hlo hdual hmate Y).Sel)
  (Qw : Ctx → CExpr (Cd.datum fd cj).signature → SelWord (TDd.datum fd cj) → Prop)
  (B : ∀ ξ, RouteWalkLeafFacts TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders code hrd hrL M
      (Cd.routeExpansion fd cj railT table) couponOutL carries island (routeTypedLetter nms sV)
    TDd.lo
    un hun hunlo hS hcount hreaders₀ hτ (Pf ξ) (cf ξ) (mkf ξ) (Tmf ξ) (Wsf ξ) (Wof ξ) (wpf ξ) (D₀f ξ) hlo hdual hmate
      (fun Y => rwHO TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT
          table) (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hτ (Pf ξ) (cf ξ) (mkf ξ)
        (Wsf ξ) (D₀f ξ) hlo hdual hmate Y (Hout ξ Y)) (Qw ξ))
  (dflt : ∀ ξ, (r : Fin (Fintype.card ((routeLiftedU TDd fd cj sV Cd).RdVar (e₀f ξ) (CExpr.selectOf (Cd.routeExpansion
      fd cj railT table) (eraseDecorated
    (Pf ξ)) (hEf ξ))))) →
    Fin ((TDd.datum fd cj).slots ((TDd.datum fd cj).sortFrameSort Finset.univ
      ((TDd.datum fd cj).sortFrameCode Finset.univ ((TDd.datum fd cj).letterSort
        ((routeLiftedU TDd fd cj sV Cd).rdLetter (e₀f ξ) (CExpr.selectOf (Cd.routeExpansion fd cj railT table)
            (eraseDecorated (Pf ξ)) (hEf ξ)) r))
        (Finset.mem_univ _)))))
  (refOff : Ctx → ℕ × DecoLetter → Bool)
  (hclosed : ∀ ξ, hop.Closed ((routeLiftedU TDd fd cj sV Cd).textLayout laws hq (e₀f ξ) (CExpr.selectOf
      (Cd.routeExpansion fd cj railT table)
    (eraseDecorated (Pf ξ)) (hEf ξ))
    Finset.univ τ (occTwist (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ))
      (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)))
          (hEf ξ) M)
    (rwPi TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders M (Cd.routeExpansion fd cj railT table) hτ
        (Pf ξ) (cf ξ) (hEf ξ))
    (rwPi_spec TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders M (Cd.routeExpansion fd cj railT
        table) hτ (Pf ξ) (cf ξ) (hEf ξ))
    (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
    (occPermitted (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ))
      (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)))
          (hEf ξ) M (routeMat Cd fd cj) A (Cd.datum fd cj).readerCount
        hreaders)
    (fun _ => Finset.mem_univ _) []))
  (hD : ∀ ξ, PreservesRelation op (rwD TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq M
      (Cd.routeExpansion fd cj railT table) hτ (Pf ξ) (cf ξ) (hEf ξ)))
  (hRD : ∀ ξ, ∀ z, rwD TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq M (Cd.routeExpansion fd cj
      railT table) hτ (Pf ξ) (cf ξ) (hEf ξ) z →
    RouteDom (Cd.datum fd cj).readerCount code (fun k ρ => (TDd.datum fd cj).LiftNatural laws
      (routeLiftedU TDd fd cj sV Cd).dim (routeLiftedU TDd fd cj sV Cd).σ ((routeLiftedU TDd fd cj sV Cd).passage laws)
      (routeMat Cd fd cj) A ρ k) (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table)
          (eraseDecorated (Pf ξ))) (cf ξ)
      (rwY TDd fd cj sV laws Cd hq code (Cd.routeExpansion fd cj railT table) (Pf ξ) (cf ξ) (hEf ξ) z))
  (hwb : ∀ ξ, ∀ g : CExpr (Cd.datum fd cj).signature, IsWordNode g →
    ∀ {E : Σ u v, OExpr (Cd.datum fd cj).signature u v} {ps' : List ℕ},
    CExpr.expandVars (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)) g = some (E, ps') →
      ∀ p ∈ (wpf ξ) g, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2)
  (hwn : ∀ ξ, ∀ g : CExpr (Cd.datum fd cj).signature, IsWordNode g → ((wpf ξ) g).Nodup)
  (hpos : ∀ a, 0 < (Cd.datum fd cj).readerCount a)
  (htvY : ∀ ξ, ∀ Y, (RouteDom (Cd.datum fd cj).readerCount code (fun k ρ => (TDd.datum fd cj).LiftNatural laws
      (routeLiftedU TDd fd cj sV Cd).dim (routeLiftedU TDd fd cj sV Cd).σ ((routeLiftedU TDd fd cj sV Cd).passage laws)
      (routeMat Cd fd cj) A ρ k) (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table)
          (eraseDecorated (Pf ξ))) (cf ξ) Y) →
    TurnValuesAtK (TurnRefOK (refOff ξ)
        (routeTurnData (routeLiftedU TDd fd cj sV Cd) (routeTypedLetter nms sV) (Cd.routeExpansion fd cj railT table)
            (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ) (Pf ξ) (wpf
          ξ)))
      (fun j => ((routeLiftedU TDd fd cj sV Cd).liftKinds 1 (e₀f ξ)).getD j .unit) (wordCoords (eraseDecorated (Pf ξ))
          (Cd.routeExpansion fd cj railT table)
        (wpf ξ) (cf ξ)) (psf ξ)
      (turnStartVar (mkf ξ).1 (routeTurnData (routeLiftedU TDd fd cj sV Cd) (routeTypedLetter nms sV)
          (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)) hreaders₀ (cf
        ξ) (Tmf ξ) (Pf ξ) (wpf ξ)))
      (turnValue (Equiv.Perm Vt) τ (Wof ξ) (Pf ξ)
        (routeTurnData (routeLiftedU TDd fd cj sV Cd) (routeTypedLetter nms sV) (Cd.routeExpansion fd cj railT table)
            (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ) (Pf ξ) (wpf
          ξ))
        (liftLeaf (routeLiftedU TDd fd cj sV Cd) code
          (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf
              ξ))) (cf ξ) Y))
      (turnLit (routeTurnData (routeLiftedU TDd fd cj sV Cd) (routeTypedLetter nms sV) (Cd.routeExpansion fd cj railT
          table) (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ) (Pf
        ξ) (wpf ξ))) Y
      (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT
          table).letterOf (routeTypedLetter nms sV) (Pf ξ))
          (rwDT TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT table)
              TDd.lo un hcount hτ (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
        (rwOr TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT table)
            hreaders₀ hτ (Pf ξ) (cf ξ) (Tmf ξ) (Wof ξ) (wpf ξ) Y) (cf ξ)
          0))
  (hrailY : ∀ ξ, ∀ m (_hm : m < (wordCoords (eraseDecorated (Pf ξ)) (Cd.routeExpansion fd cj railT table) (wpf ξ) (cf
      ξ)).length),
    turnLit (routeTurnData (routeLiftedU TDd fd cj sV Cd) (routeTypedLetter nms sV) (Cd.routeExpansion fd cj railT
        table) (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ) (Pf ξ)
      (wpf ξ)) m = none →
    ¬ TurnRefOK (refOff ξ) (routeTurnData (routeLiftedU TDd fd cj sV Cd) (routeTypedLetter nms sV) (Cd.routeExpansion
        fd cj railT table) (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ)
      (Tmf ξ) (Pf ξ) (wpf ξ)) m →
    ∃ (w : FreeGroup ℕ) (s₀ : Σ t, Fin ((TDd.datum fd cj).slots t)), ∀ Y, (RouteDom (Cd.datum fd cj).readerCount code
      (fun k ρ => (TDd.datum fd cj).LiftNatural laws (routeLiftedU TDd fd cj sV Cd).dim (routeLiftedU TDd fd cj sV Cd).σ
        ((routeLiftedU TDd fd cj sV Cd).passage laws) (routeMat Cd fd cj) A ρ k)
      (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)))
          (cf ξ) Y) →
      ∀ (t : Fin d) (x : Fin (TDd.datum fd cj).letters) (i : Fin ((TDd.datum fd cj).readerCount x)),
        (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT
            table).letterOf (routeTypedLetter nms sV) (Pf ξ))
            (rwDT TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT
                table) TDd.lo un hcount hτ (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
          (rwOr TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT table)
              hreaders₀ hτ (Pf ξ) (cf ξ) (Tmf ξ) (Wof ξ) (wpf ξ) Y) (cf
            ξ) 0)[m]? = some t →
        (routeLiftedU TDd fd cj sV Cd).kindAt 1 (e₀f ξ) (wordCoords (eraseDecorated (Pf ξ)) (Cd.routeExpansion fd cj
            railT table) (wpf ξ) (cf ξ))[m] =
          .reader x →
        t.val = i.val →
          (⟨(TDd.datum fd cj).letterSort x, i⟩ : Σ sV, Fin ((TDd.datum fd cj).slots sV)) =
            FreeGroup.lift (fun j => twSlotList τ (liftLeaf (routeLiftedU TDd fd cj sV Cd) code
              (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf
                  ξ))) (cf ξ) Y j).1
                (liftLeaf (routeLiftedU TDd fd cj sV Cd) code
                  (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated
                      (Pf ξ))) (cf ξ) Y j).2) w s₀)
  (hfitY : ∀ ξ, ∀ Y, (RouteDom (Cd.datum fd cj).readerCount code (fun k ρ => (TDd.datum fd cj).LiftNatural laws
      (routeLiftedU TDd fd cj sV Cd).dim (routeLiftedU TDd fd cj sV Cd).σ ((routeLiftedU TDd fd cj sV Cd).passage laws)
      (routeMat Cd fd cj) A ρ k) (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table)
          (eraseDecorated (Pf ξ))) (cf ξ) Y) →
    OracleFits (wpf ξ) (decoAlg (typedDecoProgram (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT
        table).letterOf (routeTypedLetter nms sV) (Pf ξ))
        (rwDT TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT table)
            TDd.lo un hcount hτ (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
      (rwOr TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT table)
          hreaders₀ hτ (Pf ξ) (cf ξ) (Tmf ξ) (Wof ξ) (wpf ξ) Y)
      (fun g σ => (Qw ξ) g (DecoSel.den (typedDecoProgram (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj
          railT table).letterOf (routeTypedLetter nms sV) (Pf ξ))
        (rwDT TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT table)
            TDd.lo un hcount hτ (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y)
          σ)) (cf ξ) 0)
  (hcover₀ : ∀ ξ, ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity (e₀f ξ) →
    (j ∈ (psf ξ) ∨ j ∈ wordCoords (eraseDecorated (Pf ξ)) (Cd.routeExpansion fd cj railT table) (wpf ξ) (cf ξ)) ∨
      (routeLiftedU TDd fd cj sV Cd).FreeCoord laws (routeMat Cd fd cj) A 1 (e₀f ξ) j)
  (hcover : ∀ ξ, ∀ (g : CExpr (Cd.datum fd cj).signature) (ρ : Equiv.Perm Vt)
      {E : Σ u v, OExpr (Cd.datum fd cj).signature u v} {qs : List ℕ},
      CExpr.expandVars (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)) g = some (E, qs) →
    ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2 →
      (j ∈ qs ∨ j ∈ wordCoords (eraseDecorated (Pf ξ)) (Cd.routeExpansion fd cj railT table) (wpf ξ) g) ∨
        (routeLiftedU TDd fd cj sV Cd).FreeCoord laws (routeMat Cd fd cj) A ρ E.2.2 j)
  (hcoup : ∀ ξ, ∀ (ρ : Equiv.Perm Vt) (k : Fin (Cd.datum fd cj).signature.coupons)
    (ℓ : (Fin (∑ j, LiftedLetters.textWidth (routeLiftedU TDd fd cj sV Cd) laws hq (e₀f ξ)
      (CExpr.selectOf (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)) (hEf ξ)) j) → Fin q) →
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (TDd.datum fd cj).Perms (Cd.datum fd cj).readerCount
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := (Cd.datum fd cj).signature) k)),
    CExpr.CouponOccurs (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)) (cf ξ) k →
    PosNodes (routeLiftedU TDd fd cj sV Cd) hreaders couponOutL τ
      (fun z => liftLeaf (routeLiftedU TDd fd cj sV Cd) code
        (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)))
            (cf ξ)
        (rwY TDd fd cj sV laws Cd hq code (Cd.routeExpansion fd cj railT table) (Pf ξ) (cf ξ) (hEf ξ) z))
      (LiftedLetters.textStart (routeLiftedU TDd fd cj sV Cd) laws hq (e₀f ξ) (CExpr.selectOf (Cd.routeExpansion fd cj
          railT table) (eraseDecorated (Pf ξ))
        (hEf ξ))
        Finset.univ τ (occTwist (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated
            (Pf ξ))
          (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf
              ξ))) (hEf ξ) M)
        (rwPi TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders M (Cd.routeExpansion fd cj railT table)
            hτ (Pf ξ) (cf ξ) (hEf ξ))
        (rwPi_spec TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders M (Cd.routeExpansion fd cj railT
            table) hτ (Pf ξ) (cf ξ) (hEf ξ))
        (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
        (occPermitted (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ))
          (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf
              ξ))) (hEf ξ) M (routeMat Cd fd cj) A
            (Cd.datum fd cj).readerCount
          hreaders)
        (fun _ => Finset.mem_univ _) [] (dflt ξ))
      (rwD TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq M (Cd.routeExpansion fd cj railT table)
          hτ (Pf ξ) (cf ξ) (hEf ξ)) ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) ℓ)

set_option hygiene false in
/-- The walk at a context. -/
local notation "𝕎" => (routeWalkFam TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd hrL M
    (XF) op hop couponOutL
  carries island (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof wpf D₀f
      hEf hlo hdual hmate Hout Qw
  B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup)

variable {arity : Ctx → ℕ}
  (harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU TDd fd cj sV Cd) laws hq (routeWalkFam TDd fd cj
      sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd hrL M (Cd.routeExpansion fd cj railT table)
      op hop couponOutL carries island (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf
      Tmf Wsf Wof wpf D₀f hEf hlo hdual hmate Hout Qw B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY
      hcover₀ hcover hcoup x).e₀
    (CExpr.selectOf (Cd.routeExpansion fd cj railT table) (routeWalkFam TDd fd cj sV laws Cd A act (Cd.datum fd
        cj).readerCount hreaders hq code hrd hrL M (Cd.routeExpansion fd cj railT table) op hop couponOutL carries
        island (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof wpf D₀f hEf
        hlo hdual hmate Hout Qw B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup x).ws
        (routeWalkFam TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd hrL M
        (Cd.routeExpansion fd cj railT table) op hop couponOutL carries island (routeTypedLetter nms sV) TDd.lo un hun
        hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof wpf D₀f hEf hlo hdual hmate Hout Qw B dflt refOff hclosed
        hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup x).hE) j)

set_option hygiene false in
/-- The cast of the tuples of the record to the tuples of the text at a context. -/
local notation "𝕔" x => (routeCast TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd hrL M τ
    (XF)
  (SelAlg.explicit (TDd.datum fd cj)) Finset.univ [] op hop couponOutL carries island arity 𝕎 harity x)

set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => (RouteD TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd hrL M τ
    (XF)
  (SelAlg.explicit (TDd.datum fd cj)) Finset.univ [] op hop couponOutL carries island arity 𝕎 harity x)

set_option hygiene false in
/-- The typed decorated program at a context. -/
local notation "ℙ𝕋" x => (typedDecoProgram (routeLiftedU TDd fd cj sV Cd) (XF).letterOf (routeTypedLetter nms sV) (Pf
    x))

set_option hygiene false in
/-- The typed reading of the walk at a context and a tuple of codes. -/
local notation "𝔻𝕋" x => (rwDT TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (XF) TDd.lo un hcount
    hτ (Pf x) (cf x) (mkf x)
  (Wsf x) (D₀f x))

set_option hygiene false in
/-- The typed oracle of the walk at a context and a tuple of codes. -/
local notation "𝕆𝕣" x => (rwOr TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (XF) hreaders₀ hτ (Pf
    x) (cf x) (Tmf x) (Wof x)
  (wpf x))

set_option hygiene false in
local notation "𝕎ℤ" x => (routeCoreWalkFam TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd
    hrL M (XF) op hop
  couponOutL carries island (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof
      wpf D₀f hEf hlo hdual
  hmate Hout Qw B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup x)

set_option hygiene false in
local notation "ℝℤ" x => (routeCoreRootFam TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd
    hrL M (XF) op hop
  couponOutL carries island (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof
      wpf D₀f hEf hlo hdual
  hmate Hout Qw B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup x)

set_option hygiene false in
local notation "𝕫𝕔" x => fun a => (𝕎 x).cz ((𝕔 x) a)

variable {Bm : Equiv.Perm Vt → Matrix (TDd.datum fd cj).Reg (TDd.datum fd cj).Reg L.K} {rail : Letter → Bool}
  {TR : ReplayTable L.K} {NT₀ : NodeTables (Cd.datum fd cj).signature} {states : Set MacroState}
  (RI : RouteIslandC Cd TDd fd cj sV laws Bm M rail table TR NT₀ states)
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ)

open scoped Notation.RTr_2 Notation.R0r_2 Notation.HV_2 Notation.TL_2 Notation.XR_2 Notation.KR_2
set_option hygiene false in
/-- The program of the environment of an entry of the route. -/
local notation "ENVR" => (routeEnvInP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks KR (TL) hreaders (XR)
  (nameLetterProgram nms) (routeLetter_val Cd) (routeTypedLetter nms sV) tlP htl act slot0 loProgram railP hrail leafFlagP
  eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP c₀)
open scoped Notation.FACTS_2
set_option hygiene false in
/-- The turns of the entry at a tuple. -/
local notation "TZR" => fun z : Fin (psf x).length → Fin d => entryTurns railP eI exprP PcP phiP sharedP origTP
    trLabel stripLP
  (x, List.ofFn z)
set_option hygiene false in
/-- The values of the members of the turns of the entry at a tuple. -/
local notation "VZR" => fun z : Fin (psf x).length → Fin d => entryVals code (TL) (XR) act railP eI exprP PcP phiP
    sharedP origTP
  (x, List.ofFn z)
set_option hygiene false in
/-- The bound of the turn slots of the local and leaf entries of the route. -/
local notation "KTR" => (RI.turnKR railT)
set_option hygiene false in
/-- The merged table of the turn slots of the entry at a tuple. -/
local notation "MZR" => fun z : Fin (psf x).length → Fin d => routeMerged (sharedP.run (x, List.ofFn z)) (PcP.run (x,
    List.ofFn z))
  (phiP.run (x, List.ofFn z)) railP.run (sharedP.run (x, List.ofFn z)).turns (origTP.run (x, List.ofFn z))
open scoped Notation.CAP_2
set_option hygiene false in
local notation "OZR" => fun z => routeOracleExt Cd fd cj railT RI.keptTable (TL) hreaders (eraseDecorated (Pf x)) (Pf x)
  ((TZR) z) ((VZR) z) RI.leafL (cf x)
open scoped Notation.CUP_2
set_option hygiene false in
/-- The expansions at the shape keys over the compressed programs of the contexts. -/
local notation "EXK" => (expOfKeyU (XR) (fun ξ => eraseDecorated (Pf ξ)))
set_option hygiene false in
/-- The turn coordinates at the shape keys over the compressed programs of the contexts. -/
local notation "COK" => (coordsOfKeyU (XR) (fun ξ => eraseDecorated (Pf ξ)) (fun ξ => RI.routeWP railT (Pf ξ)))
set_option hygiene false in
local notation "KmaxR" => (RI.leafNVR railT + (KTR) * RI.leafNWR railT + (KTR) + 1)
open scoped Notation.UW_2

variable
  (leafRP leafOP : Program (WEnvL Tb Gl (Cd.datum fd cj) (Equiv.Perm Vt) d × WFrame (LiftSt (Equiv.Perm Vt) (TDd.datum
      fd cj).Perms) (List (Tok (TDd.datum fd cj) × ((Equiv.Perm Vt) × (Equiv.Perm Vt)))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok (TDd.datum fd cj) × ((Equiv.Perm Vt) × (Equiv.Perm Vt)))))
    (prodBitEncoding (wenvLBits Tb LB Gl (Cd.datum fd cj) (Equiv.Perm Vt) d) (wgFrBits (liftStBits (TDd.datum fd cj)
        (Equiv.Perm Vt)) (aToksBits (TDd.datum fd cj) (Equiv.Perm Vt))))
    (wgRsBits (aToksBits (TDd.datum fd cj) (Equiv.Perm Vt)) Tb LB))
  (islandColP : Program (WEnvL Tb Gl (Cd.datum fd cj) (Equiv.Perm Vt) d × (WFrame (LiftSt (Equiv.Perm Vt) (TDd.datum
      fd cj).Perms) (List (Tok (TDd.datum fd cj) × ((Equiv.Perm Vt) × (Equiv.Perm Vt)))) ×
      List (Tok (TDd.datum fd cj) × ((Equiv.Perm Vt) × (Equiv.Perm Vt))))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl (Cd.datum fd cj) (Equiv.Perm Vt) d) (prodBitEncoding (wgFrBits (liftStBits
        (TDd.datum fd cj) (Equiv.Perm Vt)) (aToksBits (TDd.datum fd cj)
      (Equiv.Perm Vt)))
      (aToksBits (TDd.datum fd cj) (Equiv.Perm Vt)))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (eI : BitEncoding Ctx) {d₀ : ℕ} (code₀ : (Cd.datum fd cj).Perms ↪ Fin d₀)
  (mate : ∀ x : Letter, sV (x.1, !x.2) = (sV x)⁻¹)
  (sliceLP : Program (WEnvL Tb Gl (Cd.datum fd cj) (Equiv.Perm Vt) d × ℕ) (List CToken) (prodBitEncoding (wenvLBits Tb
      LB Gl (Cd.datum fd cj) (Equiv.Perm Vt) d) NB)
    (listBitEncoding ctokenBits))

variable (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (leafP : Program ((TDd.datum fd cj).Perms × SelWord (TDd.datum fd cj)) (Fin M.blocks → Tb.Entry) (prodBitEncoding
      permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × (TDd.datum fd cj).Perms × SelWord (TDd.datum fd cj) × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits Tb LB))
  (capFbP : Program (Word × (TDd.datum fd cj).Perms × SelWord (TDd.datum fd cj) × SelWord (TDd.datum fd cj) × Fin
      M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits Tb LB))
  (clP : Program ℕ (Fin (TDd.datum fd cj).letters) NB (finBitEncoding (TDd.datum fd cj).letters))
  (trFbP : Program (Word × ℕ × (TDd.datum fd cj).Perms × SelWord (TDd.datum fd cj) × Fin M.blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits Tb LB)) (FbW Ks : ℕ)
  (tlP : Program (Letter × (Equiv.Perm Vt)) Letter (prodBitEncoding PB (liftBits (Equiv.Perm Vt))) PB)
  (htl : ∀ x l, tlP.run (x, l) = routeTypedLetter nms sV x l)
  (slot0 : (a : Fin (Cd.datum fd cj).letters) → Fin ((Cd.datum fd cj).readerCount a))
  (loProgram : Program Letter (Fin (Cd.datum fd cj).letters) letterBits (finBitEncoding (Cd.datum fd cj).letters))
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (hrail : ∀ a, railP.run (dualLetter a) = railP.run a)
  (leafFlagP : Program ℕ Bool NB BB)
  (exprP : Program (Ctx × List (Fin d)) (CExpr (Cd.datum fd cj).signature) (entryInBits eI d) compressBits)
  (PcP : Program (Ctx × List (Fin d)) DecoProgram (entryInBits eI d) decoProgramBits)
  (phiP : Program (Ctx × List (Fin d)) (List (ℕ × ℕ)) (entryInBits eI d) tableB)
  (sharedP : Program (Ctx × List (Fin d)) (SharedPositions (Cd.datum fd cj)) (entryInBits eI d) (sharedPositionsBits
      (Cd.datum fd cj)))
  (origTP origIP : Program (Ctx × List (Fin d)) (List (ℕ × List (KeyPiece (Cd.datum fd cj)))) (entryInBits eI d) (kPSB
      (Cd.datum fd cj)))
  (marksProgram : Program (Ctx × List (Fin d)) (List ((ℕ × ℕ) × ℕ)) (entryInBits eI d)
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (trLabel : ℕ) (c₀ : CExpr (TDd.datum fd cj).signature)

set_option hygiene false in
/-- The start reading of a context at a tuple of codes. -/
local notation "𝐃₀ℤ" => fun z : Fin (psf x).length → Fin d => D₀f x (List.ofFn z)

set_option hygiene false in
/-- The values of the shared group words of a context at the leaves of a tuple of codes. -/
local notation "𝐯ℤ" => fun (z : Fin (psf x).length → Fin d) (h : ℕ) => (pairValue hτ.act hτ.mul (Wsf x)
  (liftLeaf (routeLiftedU TDd fd cj sV Cd) code (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (XF)
    (eraseDecorated (Pf x))) (cf x) (List.ofFn z)) h).left

set_option hygiene false in
/-- The twists of the decorations of a context from the typing table of its start marks. -/
local notation "𝛋ℤ" => (routeKappaL (routeLiftedU TDd fd cj sV Cd) (XF) (eraseDecorated (Pf x)) (cf x) (mkf x) (Wsf x)
  (Pf x))

set_option hygiene false in
/-- The output handles of the walk of a context at a tuple of codes, retyping their outputs. -/
local notation "𝐇ℤ" => fun z : Fin (psf x).length → Fin d => rwHO TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount
  hreaders code (XF) (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hτ (Pf x) (cf x) (mkf x) (Wsf x) (D₀f x)
  hlo hdual hmate (List.ofFn z) (Hout x (List.ofFn z))

open scoped Notation.EL_2 Notation.PT_3
set_option hygiene false in
local notation "DZ" => fun z => tdReading (𝐃₀ℤ z) TDd.lo un hcount (𝐯ℤ z) (Pf x) act 𝛋ℤ
set_option hygiene false in
local notation "HCZ" z => (refCons_typed (TL) un (XR).letterOf (routeTypedLetter nms sV) (Pf x) (DZ z)
  (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) (routeTypedLetter_dual TDd fd cj sV Cd mate)
  (lo_routeTypedLetter TDd fd cj sV Cd) hunlo)
set_option hygiene false in
local notation "ARZ" => fun z => liftSelReliftTD (XR).letterOf (routeTypedLetter nms sV) TDd.lo hτ (Pf x) (𝐃₀ℤ z) un
    hcount
  (𝐯ℤ z) 𝛋ℤ hun hunlo (lo_routeTypedLetter TDd fd cj sV Cd) (routeTypedLetter_dual TDd fd cj sV Cd mate)
  (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) hS
open scoped Notation.ILF_2 Notation.IXF_2

set_option hygiene false in
/-- The environment of the walk at the lifts of the expression at a tuple. -/
local notation "EZ" z => (EvenProg.envLP Tb LB Gl (TL) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code act
    code₀).run
  ((((cf x), (Pf x)), List.ofFn z), bZ z)

set_option hygiene false in
/-- The shapes of the readings at the tokens, on the environment of the walk at the lifts. -/
local notation "SHP" => (EvenProg.routeShapeProgram Tb LB Gl (R0r) HV d (KmaxR) (RI.leafKOR railT) code₀ locLP stripLP leafLP
  (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR railT)
      (RI.locKeysR railT) (COK)) (routeWordLenProgram Tb LB Gl (R0r) d))

set_option hygiene false in
local notation "WkR" => (routeCoreWalkR (R0r) d (TL) (R0r).readerCount hreaders un hun act (XF)
  (routeTypedLetter nms sV) TDd.lo hτ (Pf x) 𝐃₀ℤ hcount 𝐯ℤ 𝛋ℤ hunlo (lo_routeTypedLetter TDd fd cj sV Cd)
  (routeTypedLetter_dual TDd fd cj sV Cd mate) (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) hS code 𝐇ℤ)

local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

set_option hygiene false in
/-- The keyed handle program of the local maps at the lifts. -/
local notation "LOCP" => (EvenProg.locHPKL Tb LB Gl (R0r) HV d hr Pt code hrL (XR) wt Cons lift ty lmatL (RI.locKeysR
    railT) (KTR) KR UW)

set_option hygiene false in
/-- The keyed handle program of the leaves at the lifts. -/
local notation "LEAFP" => (EvenProg.leafHPKU Tb LB Gl (R0r) HV d hr Pt code hrL un hun wt Cons
  prowL (RI.leafKeysR railT) (RI.leafNVR railT) (RI.leafNWR railT) (KTR) (RI.leafKOR railT) KR UW (EXK) (COK))

set_option hygiene false in
/-- The keyed handles of the local maps at the tuples. -/
local notation "LHK" => fun z => localHKL code hr hrL (eraseDecorated (Pf x)) (RI.routeWP railT (Pf x)) (decoAlg PT
    (DZ z)) Pt
    (XR) ((OZR) z) wt Cons
  lift ty lmatL

set_option hygiene false in
/-- The keyed handles of the leaves at the tuples. -/
local notation "PHK" => fun z => leafHKL code hr hrL (eraseDecorated (Pf x)) (RI.routeWP railT (Pf x)) (decoAlg PT (DZ
    z)) Pt
    (XR) ((OZR) z) wt Cons
  (ARZ z) prowL (KTR)

set_option hygiene false in
/-- The untyping of the letters. -/
local notation "UNL" => fun x : (Σ a : Fin (RTr).letters, Fin ((RTr).readerCount a)) =>
  (⟨un x.1, finCongr (hun x.1) x.2⟩ : Σ a : Fin (R0r).letters, Fin ((R0r).readerCount a))

set_option hygiene false in
local notation "EvR" => (routeCoreEval (R0r) d (TL) (R0r).readerCount hreaders Pt WkR RI.closeL RI.localL RI.stripL LHK
    SHZ PHK)

open scoped Notation.E0_5


variable {TDd fd cj sV laws Cd railT A act hreaders hq code hrd hrL M op hop couponOutL carries island un hun hunlo
  hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof wpf D₀f hEf hlo hdual hmate Hout Qw B dflt refOff hclosed hD hRD hwb
  hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup harity RI Tb LB Gl leafRP leafOP islandColP islandTokProgram eI code₀
  mate sliceLP trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks tlP htl slot0 loProgram railP hrail leafFlagP exprP PcP phiP
  sharedP origTP origIP marksProgram trLabel c₀}


set_option hygiene false in
/-- The walk of the cores of a context on the tuples of the record, through the codes of the cast tuples. -/
local notation "WkT" => (routeCoreWalkR (R0r) d (TL) (R0r).readerCount hreaders un hun act (XF)
  (routeTypedLetter nms sV) TDd.lo hτ (Pf x) (fun a => 𝐃₀ℤ ((𝕫𝕔 x) a)) hcount (fun a => 𝐯ℤ ((𝕫𝕔 x) a)) 𝛋ℤ hunlo
  (lo_routeTypedLetter TDd fd cj sV Cd) (routeTypedLetter_dual TDd fd cj sV Cd mate)
  (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) hS code (fun a => 𝐇ℤ ((𝕫𝕔 x) a)))

set_option hygiene false in
/-- The visible classes of the reached pairs of the route. -/
local notation "VCR" => (routeLoopCaps TDd Cd fd cj sV laws A mate hA1 hf₀ hf).visibleReached
  (Cd.datum fd cj).readerCount
  hreaders M hA hT hL

/-- **The output classes of the visits of the walk of a visited island core of a context are preserved** (proof of
Lemma 14.36; the premise `hoc` of the segment of the core): at every visit reached from the second arm of the island
node `vR`, reached by the walk of the cores without islands, whose kind is read by the evaluator, when the output
letters of the visits of the core are lines at every lift and the moves by `1` keep the inputs of the nodes reached
by the walk of the cores and the outputs of the first arms of their composites. -/
theorem routeCore_hoc (hcountT : ∀ a, 0 < (TDd.datum fd cj).readerCount a)
    (couponLetters : ∀ ρ k g (tu : TSel (Cd.datum fd cj).readerCount),
      tu.letters = (Cd.datum fd cj).signature.input k →
        (couponOutL ρ k g tu).letters = (Cd.datum fd cj).signature.output k)
    (hact1 : ∀ t, act t 1 = 1)
    (hA : TwistLaws (TDd.datum fd cj) A act) (hT : TwistsLetters A (routeLifted TDd fd cj sV) laws) (hA1 : A 1 = 1)
    (hf₀ : ∀ z ∈ Cd.complexData.entries, L.complexEmbedding (fd z) = z)
    (hf : ∀ z ∈ TDd.complexData.entries, L.complexEmbedding (fd z) = z) (φK : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φK x) = e' x) (H : TypedCouponsOf TDd sV Cd) (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (TDd.datum fd cj) hq laws) A act).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    {dual : Fin (2 * nms.length) → Fin (2 * nms.length)} (hL : (routeLifted TDd fd cj sV).TotalLines M dual)
    {x : Ctx} {vR : RowVisit (R0r).signature HV (Fin (psf x).length → Fin d) (fun z => (ARZ z).Sel) d}
    (hv : RowVisits (WkR).code (WkR).act (WkR).inProgram (WkR).outP (WkR).ws (WkR).AL (WkR).HoutL carries (fun _ => false)
      (ℝℤ x) vR)
    {cl U : CExpr (R0r).signature} (hn : vR.node = .comp cl U) (hocc : occReadNode carries cl U = false)
    {localL stripL leafL : ℕ → Bool} (hU : EnlargedC localL stripL leafL U)
    (hdisj : ∀ l, leafL l = true → localL l = false ∧ stripL l = false)
    (hmove1R : ∀ v, RowVisits (WkT).code (WkT).act (WkT).inProgram (WkT).outP (WkT).ws (WkT).AL (WkT).HoutL carries
      (fun _ => false) ((ℝℤ x).comap (𝕫𝕔 x)) v → ∀ a, (𝔻 x) a →
        ((WkT).AL a).move 1 (permLift ((WkT).inProgram v.node) v.ρ) (v.σ a) = v.σ a)
    (hcR : ∀ v, RowVisits (WkT).code (WkT).act (WkT).inProgram (WkT).outP (WkT).ws (WkT).AL (WkT).HoutL carries
      (fun _ => false) ((ℝℤ x).comap (𝕫𝕔 x)) v → ∀ f g, v.node = .comp f g → ∀ a, (𝔻 x) a →
        v.CompRelift (R0r).readerCount (WkT).code (WkT).act (WkT).inProgram (WkT).outP (WkT).ws (WkT).AL (WkT).HoutL f g a)
    (hlines : ∀ w, CoreReached (WkT) leafL carries (CoreVisit.armCR (WkT) (CoreVisit.ofRow (WkT) (vR.comap (𝕫𝕔 x))) cl
      U) w → coreKind localL stripL leafL w.row.node ≠ .none →
      ∀ {E : Σ u v, OExpr (R0r).signature u v} {ps : List ℕ}, CExpr.expandVars (XF) (WkT).ws w.row.node = some (E, ps) →
        ∀ a ∈ E.2.1, ∀ l, M.isLine ((routeLiftedU TDd fd cj sV Cd).lo l a)) :
    ∀ v, CoreReached (WkT) leafL carries (CoreVisit.armCR (WkT) (CoreVisit.ofRow (WkT) (vR.comap (𝕫𝕔 x))) cl U) v →
      coreKind localL stripL leafL v.row.node ≠ .none → ∀ col K, PreservesRelation op
        (coreOutCls (routeLiftedU TDd fd cj sV Cd) (R0r).readerCount hreaders VCR (WkT) (𝔻 x) localL stripL leafL v col
          K) := by
  intro w hw hk col K
  have h₀ : RowVisits (WkT).code (WkT).act (WkT).inProgram (WkT).outP (WkT).ws (WkT).AL (WkT).HoutL carries
      (fun _ => false) ((ℝℤ x).comap (𝕫𝕔 x)) (vR.comap (𝕫𝕔 x)) := hv.comap (𝕫𝕔 x)
  have hroot : ∃ E ps, CExpr.expandVars (XF) (WkT).ws ((ℝℤ x).comap (𝕫𝕔 x)).node = some (E, ps) :=
    ⟨_, _, (𝕎 x).hE⟩
  have hletv : ∀ v, RowVisits (WkT).code (WkT).act (WkT).inProgram (WkT).outP (WkT).ws (WkT).AL (WkT).HoutL carries
      (fun _ => false) ((ℝℤ x).comap (𝕫𝕔 x)) v → ∀ a, (𝔻 x) a →
      ∀ {E : Σ u v, OExpr (R0r).signature u v} {ps : List ℕ}, CExpr.expandVars (XF) (WkT).ws v.node = some (E, ps) →
        TSel.letters (v.outSel (R0r).readerCount (WkT).code (WkT).act (WkT).inProgram (WkT).outP (WkT).ws (WkT).AL
          (WkT).HoutL a) = E.2.1 := by
    intro v hv' a ha E ps hE
    obtain ⟨v₁, hv₁, rfl⟩ := RowVisits.exists_comap (𝕫𝕔 x) (AL := (WkR).AL) (HoutL := (WkR).HoutL) hv'
    exact routeFields_outLetters (C := TDd) (f := fd) (conj := cj) (s := sV) (laws := laws) (C₀ := Cd) (A := A)
      (act := act) (readers := (Cd.datum fd cj).readerCount) (hreaders := hreaders) (hpos := hpos)
      (hcount := hcountT) (hq := hq) (code := code) (hrd := hrd) (hrL := hrL) (M := M) (hτ := hτ) (X := XF)
      (ws := (𝕎 x).ws) (wp := (𝕎 x).wp) (Asel := SelAlg.explicit (TDd.datum fd cj)) (inProgram := (𝕎 x).inProgram)
      (outP := (𝕎 x).outP) (hinP := (𝕎 x).hinP) (houtP := (𝕎 x).houtP) (hE := (𝕎 x).hE) (Φ := Finset.univ)
      (π := (𝕎 x).π) (hτπ := (𝕎 x).hτπ) (hπ := (𝕎 x).hπ) (G := (𝕎 x).G) (hΦ := (𝕎 x).hΦ) (words := [])
      (hΦall := fun _ => Finset.mem_univ _) (hτΦ := fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
      (hop := hop) (closed := (𝕎 x).closed) (dflt := (𝕎 x).dflt) (D := (𝕎 x).D) (hD := (𝕎 x).hD)
      (hDt := (𝕎 x).hDt) (cz := (𝕎 x).cz) (hdec := (𝕎 x).hdec) (AL := (𝕎 x).AL) (HoutL := (𝕎 x).HoutL)
      (couponOutL := couponOutL) (couponLetters := couponLetters) (O := (𝕎 x).O) (Qo := (𝕎 x).Qo) (Q := (𝕎 x).Q)
      (hQc := (𝕎 x).hQc) (hQt := (𝕎 x).hQt) (hQ1 := (𝕎 x).hQ1) (hact1 := hact1) (hwb := (𝕎 x).hwb)
      (hout := (𝕎 x).hout) (hcoup := (𝕎 x).hcoup) (hnat := (𝕎 x).hnat) (hunt := (𝕎 x).hunt) (off₀ := (𝕎 x).off₀)
      (σ₀ := (𝕎 x).σ₀) (hQ₀ := (𝕎 x).hQ₀) (hden₀ := (𝕎 x).hden₀) (hfit₀ := (𝕎 x).hfit₀) (ℓ₀ := (𝕎 x).ℓ₀)
      (hℓ₀ := (𝕎 x).hℓ₀) (sv := (𝕎 x).sv) (Wm := (𝕎 x).Wm) (lit := (𝕎 x).lit) (refOK := (𝕎 x).refOK)
      (htv := (𝕎 x).htv) (hrail := (𝕎 x).hrail) (hcover₀ := (𝕎 x).hcover₀) (carries := carries)
      (island := fun _ => false) (v₁.comap (𝕎 x).cz) (hv₁.comap (𝕎 x).cz) ((𝕔 x) a) ha hE
  have hinPT : ∀ (c : CExpr (R0r).signature) {E : Σ u v, OExpr (R0r).signature u v} {ps : List ℕ},
      CExpr.expandVars (XF) (WkT).ws c = some (E, ps) → (WkT).inProgram c = wordPerm (routeLiftedU TDd fd cj sV Cd).σ E.1 :=
    fun c _ _ hE => inPC_eq_wordPerm _ _ _ c hE
  have hTv : ∀ v, RowVisits (WkT).code (WkT).act (WkT).inProgram (WkT).outP (WkT).ws (WkT).AL (WkT).HoutL carries
      (fun _ => false) ((ℝℤ x).comap (𝕫𝕔 x)) v → ∀ f g, v.node = .tensor f g → ∀ a, (𝔻 x) a →
        v.TensorMoves (R0r).readerCount (WkT).code (WkT).act (WkT).inProgram (WkT).outP (WkT).ws (WkT).AL f g a :=
    fun v hv f g hn a ha => RowVisit.tensorMoves_of_moveOne hact1 hn a (hmove1R v hv a ha)
      (hmove1R _ (RowVisits.tensorL hv hn) a ha) (hmove1R _ (RowVisits.tensorR hv hn) a ha)
  rw [coreOutCls_eq_outCls_of_reached (T := routeLiftedU TDd fd cj sV Cd) (hreaders := hreaders) (VC := VCR)
    (Wk := WkT) (D := 𝔻 x) (X := XF) h₀ hn hocc hU hroot hinPT hcR hTv hletv hdisj hw localL stripL col K]
  obtain ⟨-, hrw, -⟩ := coreReached_rowFacts (T := routeLiftedU TDd fd cj sV Cd) (hreaders := hreaders) (Wk := WkT)
    (D := 𝔻 x) (X := XF) h₀ hn hocc hU hroot hinPT hcR hTv hletv hdisj hw
  obtain ⟨v₁, hv₁, he⟩ := RowVisits.exists_comap (𝕫𝕔 x) (AL := (WkR).AL) (HoutL := (WkR).HoutL) hrw
  have hnode : w.row.node = v₁.node := by rw [he]; rfl
  have hP := routeFields_closedO_lines (C := TDd) (f := fd) (conj := cj) (s := sV) (laws := laws) (C₀ := Cd) (A := A)
      (act := act) (readers := (Cd.datum fd cj).readerCount) (hreaders := hreaders) (hpos := hpos)
      (hcount := hcountT) (hq := hq) (code := code) (hrd := hrd) (hrL := hrL) (M := M) (hτ := hτ) (X := XF)
      (ws := (𝕎 x).ws) (wp := (𝕎 x).wp) (Asel := SelAlg.explicit (TDd.datum fd cj)) (inProgram := (𝕎 x).inProgram)
      (outP := (𝕎 x).outP) (hinP := (𝕎 x).hinP) (houtP := (𝕎 x).houtP) (hE := (𝕎 x).hE) (Φ := Finset.univ)
      (π := (𝕎 x).π) (hτπ := (𝕎 x).hτπ) (hπ := (𝕎 x).hπ) (G := (𝕎 x).G) (hΦ := (𝕎 x).hΦ) (words := [])
      (hΦall := fun _ => Finset.mem_univ _) (hτΦ := fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
      (hop := hop) (closed := (𝕎 x).closed) (dflt := (𝕎 x).dflt) (D := (𝕎 x).D) (hD := (𝕎 x).hD)
      (hDt := (𝕎 x).hDt) (cz := (𝕎 x).cz) (hdec := (𝕎 x).hdec) (AL := (𝕎 x).AL) (HoutL := (𝕎 x).HoutL)
      (couponOutL := couponOutL) (couponLetters := couponLetters) (O := (𝕎 x).O) (Qo := (𝕎 x).Qo) (Q := (𝕎 x).Q)
      (hQc := (𝕎 x).hQc) (hQt := (𝕎 x).hQt) (hQ1 := (𝕎 x).hQ1) (hact1 := hact1) (hwb := (𝕎 x).hwb)
      (hout := (𝕎 x).hout) (hcoup := (𝕎 x).hcoup) (hnat := (𝕎 x).hnat) (hunt := (𝕎 x).hunt) (off₀ := (𝕎 x).off₀)
      (σ₀ := (𝕎 x).σ₀) (hQ₀ := (𝕎 x).hQ₀) (hden₀ := (𝕎 x).hden₀) (hfit₀ := (𝕎 x).hfit₀) (ℓ₀ := (𝕎 x).ℓ₀)
      (hℓ₀ := (𝕎 x).hℓ₀) (sv := (𝕎 x).sv) (Wm := (𝕎 x).Wm) (lit := (𝕎 x).lit) (refOK := (𝕎 x).refOK)
      (htv := (𝕎 x).htv) (hrail := (𝕎 x).hrail) (hcover₀ := (𝕎 x).hcover₀) (carries := carries)
      (island := fun _ => false) (hA := hA) (hT := hT) (mate := mate) (hA1 := hA1) (hf₀ := hf₀) (hf := hf)
      (φ := φK) (hφ := hφ) (H := H) (hmal := hmal) (hfam := hfam) (hL := hL) (v := v₁.comap (𝕎 x).cz)
      (hv := hv₁.comap (𝕎 x).cz) (hlines := fun hE => hlines w hw hk (by rw [hnode]; exact hE)) (col := col)
      (Kc := K)
  have hD' : PreservesRelation op (𝔻 x) := preservesRelation_comp op (𝕔 x) (fun _ _ _ => rfl) (𝕎 x).hD
  have hPc := preservesRelation_comp op (𝕔 x) (fun _ _ _ => rfl) hP
  have e := fun a => RowVisit.outCls_comap_dom (T := routeLiftedU TDd fd cj sV Cd)
    (readers := (Cd.datum fd cj).readerCount) (hreaders := hreaders) (code := code) (act := act) (inProgram := (𝕎 x).inProgram)
    (outP := (𝕎 x).outP) (ws := (𝕎 x).ws) (VC := VCR) (AL := (𝕎 x).AL) (HoutL := (𝕎 x).HoutL) (𝕔 x)
    (v₁.comap (𝕎 x).cz) (D := (𝕎 x).D) (D' := 𝔻 x) (fun _ h => h) col K a
  rw [he]
  intro a b c ha hb hc
  have ha' := (e a).mp ha
  have hb' := (e b).mp hb
  have hc' := (e c).mp hc
  exact (e _).mpr ⟨hD' _ _ _ ha'.1 hb'.1 hc'.1, hPc _ _ _ ha'.2 hb'.2 hc'.2⟩

end RouteCoreAtX

end SymPlGH.Record.Direct
