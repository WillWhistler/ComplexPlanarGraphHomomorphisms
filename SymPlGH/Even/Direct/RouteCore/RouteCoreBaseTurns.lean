module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreAtRoute
public import SymPlGH.Even.Direct.RouteCore.RouteCoreOutLength
public import SymPlGH.Even.Direct.Route.RouteHandleRouteKL
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The base of the environment of an entry at a tuple of codes: its oracle turns and its windows

Lemma 14.37, at the lifts of the letters
(Section 14).

At a context of a family on the expansion of the route at its table, the base read off by the environment program of
an entry at a tuple of codes holds the windows of the typed program (`routeCoreBase_wins`), and, when the pieces of
the moves are pure, the entries of the table read their runs at the lifts and the word nodes of the expression fit
the letters, split their values and have values of one letter at the leaves, its oracle table holds at every offset
the tokens of the oracle of the entry at the kept table (`routeCoreBase_turns`, from `routeEnvIn_facts`,
`otAt_tdOTabMix_route` and `otAt_oracleExt`). At a visited island core the output selected word has the length of
its output word (`routeCore_hsvT`), and the input selected word of a reached node has the input letters of its
expansion at the codes of the cast tuples (`routeCore_hinW`). Along the walk of the cores of a context on a domain
inside the image of the domain of the text under its codes, the second arm of a composite reads the relifted output
of the first (`routeCore_hcR`), the arms of a tensor product read the moved parts of the input (`routeCore_hTv`) and
the output selected words have the output letters of the expansions (`routeCore_hletv`), the invariant of the walk of
the text holding along the walk of the cores (`routeCore_walkQ`).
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

without_info_trees
set_option hygiene false in
/-- The expansion of the route at its table. -/
local notation "XF" => Cd.routeExpansion fd cj railT table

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

without_info_trees
set_option hygiene false in
/-- The walk at a context. -/
local notation "𝕎" => routeWalkFam TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd hrL M
    (XF) op hop couponOutL
  carries island (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof wpf D₀f
      hEf hlo hdual hmate Hout Qw
  B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup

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

without_info_trees
set_option hygiene false in
/-- The cast of the tuples of the record to the tuples of the text at a context. -/
local notation "𝕔" x => routeCast TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd hrL M τ
    (XF)
  (SelAlg.explicit (TDd.datum fd cj)) Finset.univ [] op hop couponOutL carries island arity 𝕎 harity x

without_info_trees
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => RouteD TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd hrL M τ (XF)
  (SelAlg.explicit (TDd.datum fd cj)) Finset.univ [] op hop couponOutL carries island arity 𝕎 harity x

without_info_trees
set_option hygiene false in
/-- The typed decorated program at a context. -/
local notation "ℙ𝕋" x => typedDecoProgram (routeLiftedU TDd fd cj sV Cd) (XF).letterOf (routeTypedLetter nms sV) (Pf x)

without_info_trees
set_option hygiene false in
/-- The typed reading of the walk at a context and a tuple of codes. -/
local notation "𝔻𝕋" x => rwDT TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (XF) TDd.lo un hcount
    hτ (Pf x) (cf x) (mkf x)
  (Wsf x) (D₀f x)

without_info_trees
set_option hygiene false in
/-- The typed oracle of the walk at a context and a tuple of codes. -/
local notation "𝕆𝕣" x => rwOr TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (XF) hreaders₀ hτ (Pf
    x) (cf x) (Tmf x) (Wof x)
  (wpf x)

without_info_trees
set_option hygiene false in
local notation "𝕎ℤ" x => routeCoreWalkFam TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd
    hrL M (XF) op hop
  couponOutL carries island (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof
      wpf D₀f hEf hlo hdual
  hmate Hout Qw B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup x

without_info_trees
set_option hygiene false in
local notation "ℝℤ" x => routeCoreRootFam TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd
    hrL M (XF) op hop
  couponOutL carries island (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof
      wpf D₀f hEf hlo hdual
  hmate Hout Qw B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup x

without_info_trees
set_option hygiene false in
local notation "𝕫𝕔" x => fun a => (𝕎 x).cz ((𝕔 x) a)

variable {Bm : Equiv.Perm Vt → Matrix (TDd.datum fd cj).Reg (TDd.datum fd cj).Reg L.K} {rail : Letter → Bool}
  {TR : ReplayTable L.K} {NT₀ : NodeTables (Cd.datum fd cj).signature} {states : Set MacroState}
  (RI : RouteIslandC Cd TDd fd cj sV laws Bm M rail table TR NT₀ states)
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ)

without_info_trees
open scoped Notation.RTr_2
without_info_trees
open scoped Notation.R0r_2
without_info_trees
open scoped Notation.HV_2
without_info_trees
open scoped Notation.TL_2
without_info_trees
open scoped Notation.XR_2
without_info_trees
open scoped Notation.KR_2
without_info_trees
set_option hygiene false in
/-- The program of the environment of an entry of the route. -/
local notation "ENVR" => routeEnvInP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks KR (TL) hreaders (XR)
  (nameLetterProgram nms) (routeLetter_val Cd) (routeTypedLetter nms sV) tlP htl act slot0 loProgram railP hrail leafFlagP
  eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP c₀
without_info_trees
open scoped Notation.FACTS_2
without_info_trees
set_option hygiene false in
/-- The turns of the entry at a tuple. -/
local notation "TZR" => fun z : Fin (psf x).length → Fin d => entryTurns railP eI exprP PcP phiP sharedP origTP
    trLabel stripLP
  (x, List.ofFn z)
without_info_trees
set_option hygiene false in
/-- The values of the members of the turns of the entry at a tuple. -/
local notation "VZR" => fun z : Fin (psf x).length → Fin d => entryVals code (TL) (XR) act railP eI exprP PcP phiP
    sharedP origTP
  (x, List.ofFn z)
without_info_trees
set_option hygiene false in
/-- The bound of the turn slots of the local and leaf entries of the route. -/
local notation "KTR" => RI.turnKR railT
without_info_trees
set_option hygiene false in
/-- The merged table of the turn slots of the entry at a tuple. -/
local notation "MZR" => fun z : Fin (psf x).length → Fin d => routeMerged (sharedP.run (x, List.ofFn z)) (PcP.run (x,
    List.ofFn z))
  (phiP.run (x, List.ofFn z)) railP.run (sharedP.run (x, List.ofFn z)).turns (origTP.run (x, List.ofFn z))
without_info_trees
open scoped Notation.CAP_2
without_info_trees
set_option hygiene false in
local notation "OZR" => fun z => routeOracleExt Cd fd cj railT RI.keptTable (TL) hreaders (eraseDecorated (Pf x)) (Pf x)
  ((TZR) z) ((VZR) z) RI.leafL (cf x)
without_info_trees
open scoped Notation.CUP_2
without_info_trees
set_option hygiene false in
/-- The expansions at the shape keys over the compressed programs of the contexts. -/
local notation "EXK" => expOfKeyU (XR) (fun ξ => eraseDecorated (Pf ξ))
without_info_trees
set_option hygiene false in
/-- The turn coordinates at the shape keys over the compressed programs of the contexts. -/
local notation "COK" => coordsOfKeyU (XR) (fun ξ => eraseDecorated (Pf ξ)) (fun ξ => RI.routeWP railT (Pf ξ))
without_info_trees
set_option hygiene false in
local notation "KmaxR" => RI.leafNVR railT + (KTR) * RI.leafNWR railT + (KTR) + 1
without_info_trees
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

without_info_trees
set_option hygiene false in
/-- The start reading of a context at a tuple of codes. -/
local notation "𝐃₀ℤ" => fun z : Fin (psf x).length → Fin d => D₀f x (List.ofFn z)

without_info_trees
set_option hygiene false in
/-- The values of the shared group words of a context at the leaves of a tuple of codes. -/
local notation "𝐯ℤ" => fun (z : Fin (psf x).length → Fin d) (h : ℕ) => (pairValue hτ.act hτ.mul (Wsf x)
  (liftLeaf (routeLiftedU TDd fd cj sV Cd) code (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (XF)
    (eraseDecorated (Pf x))) (cf x) (List.ofFn z)) h).left

without_info_trees
set_option hygiene false in
/-- The twists of the decorations of a context from the typing table of its start marks. -/
local notation "𝛋ℤ" => routeKappaL (routeLiftedU TDd fd cj sV Cd) (XF) (eraseDecorated (Pf x)) (cf x) (mkf x) (Wsf x)
  (Pf x)

without_info_trees
set_option hygiene false in
/-- The output handles of the walk of a context at a tuple of codes, retyping their outputs. -/
local notation "𝐇ℤ" => fun z : Fin (psf x).length → Fin d => rwHO TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount
  hreaders code (XF) (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hτ (Pf x) (cf x) (mkf x) (Wsf x) (D₀f x)
  hlo hdual hmate (List.ofFn z) (Hout x (List.ofFn z))

without_info_trees
open scoped Notation.EL_2
without_info_trees
open scoped Notation.PT_3
without_info_trees
set_option hygiene false in
local notation "DZ" => fun z => tdReading (𝐃₀ℤ z) TDd.lo un hcount (𝐯ℤ z) (Pf x) act 𝛋ℤ
without_info_trees
set_option hygiene false in
local notation "HCZ" z => refCons_typed (TL) un (XR).letterOf (routeTypedLetter nms sV) (Pf x) (DZ z)
  (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) (routeTypedLetter_dual TDd fd cj sV Cd mate)
  (lo_routeTypedLetter TDd fd cj sV Cd) hunlo
without_info_trees
set_option hygiene false in
local notation "ARZ" => fun z => liftSelReliftTD (XR).letterOf (routeTypedLetter nms sV) TDd.lo hτ (Pf x) (𝐃₀ℤ z) un
    hcount
  (𝐯ℤ z) 𝛋ℤ hun hunlo (lo_routeTypedLetter TDd fd cj sV Cd) (routeTypedLetter_dual TDd fd cj sV Cd mate)
  (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) hS
without_info_trees
open scoped Notation.ILF_2
without_info_trees
open scoped Notation.IXF_2

without_info_trees
set_option hygiene false in
/-- The environment of the walk at the lifts of the expression at a tuple. -/
local notation "EZ" z => (EvenProg.envLP Tb LB Gl (TL) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code act
    code₀).run
  ((((cf x), (Pf x)), List.ofFn z), bZ z)

without_info_trees
set_option hygiene false in
/-- The shapes of the readings at the tokens, on the environment of the walk at the lifts. -/
local notation "SHP" => EvenProg.routeShapeProgram Tb LB Gl (R0r) HV d (KmaxR) (RI.leafKOR railT) code₀ locLP stripLP leafLP
  (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR railT)
      (RI.locKeysR railT) (COK)) (routeWordLenProgram Tb LB Gl (R0r) d)

without_info_trees
set_option hygiene false in
local notation "WkR" => routeCoreWalkR (R0r) d (TL) (R0r).readerCount hreaders un hun act (XF)
  (routeTypedLetter nms sV) TDd.lo hτ (Pf x) 𝐃₀ℤ hcount 𝐯ℤ 𝛋ℤ hunlo (lo_routeTypedLetter TDd fd cj sV Cd)
  (routeTypedLetter_dual TDd fd cj sV Cd mate) (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) hS code 𝐇ℤ

without_info_trees
local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the local maps at the lifts. -/
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl (R0r) HV d hr Pt code hrL (XR) wt Cons lift ty lmatL (RI.locKeysR
    railT) (KTR) KR UW

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the leaves at the lifts. -/
local notation "LEAFP" => EvenProg.leafHPKU Tb LB Gl (R0r) HV d hr Pt code hrL un hun wt Cons
  prowL (RI.leafKeysR railT) (RI.leafNVR railT) (RI.leafNWR railT) (KTR) (RI.leafKOR railT) KR UW (EXK) (COK)

without_info_trees
set_option hygiene false in
/-- The keyed handles of the local maps at the tuples. -/
local notation "LHK" => fun z => localHKL code hr hrL (eraseDecorated (Pf x)) (RI.routeWP railT (Pf x)) (decoAlg PT
    (DZ z)) Pt
    (XR) ((OZR) z) wt Cons
  lift ty lmatL

without_info_trees
set_option hygiene false in
/-- The keyed handles of the leaves at the tuples. -/
local notation "PHK" => fun z => leafHKL code hr hrL (eraseDecorated (Pf x)) (RI.routeWP railT (Pf x)) (decoAlg PT (DZ
    z)) Pt
    (XR) ((OZR) z) wt Cons
  (ARZ z) prowL (KTR)

without_info_trees
set_option hygiene false in
/-- The untyping of the letters. -/
local notation "UNL" => fun x : (Σ a : Fin (RTr).letters, Fin ((RTr).readerCount a)) =>
  (⟨un x.1, finCongr (hun x.1) x.2⟩ : Σ a : Fin (R0r).letters, Fin ((R0r).readerCount a))

without_info_trees
set_option hygiene false in
local notation "EvR" => routeCoreEval (R0r) d (TL) (R0r).readerCount hreaders Pt WkR RI.closeL RI.localL RI.stripL LHK
    SHZ PHK

without_info_trees
open scoped Notation.E0_5


variable {TDd fd cj sV laws Cd railT A act hreaders hq code hrd hrL M op hop couponOutL carries island un hun hunlo
  hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof wpf D₀f hEf hlo hdual hmate Hout Qw B dflt refOff hclosed hD hRD hwb
  hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup harity RI Tb LB Gl leafRP leafOP islandColP islandTokProgram eI code₀
  mate sliceLP trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks tlP htl slot0 loProgram railP hrail leafFlagP exprP PcP phiP
  sharedP origTP origIP marksProgram trLabel c₀}

include mate in
/-- **The oracle table of the base of an entry at a tuple of codes holds the oracle of the entry at the kept table**
(Lemma 14.37): at the base `b` read off by the environment program at the tuple, when the
pieces of the moves are pure, the entries of the table read their runs at the lifts, the word nodes of the
expression fit the letters, split their values and have values of one letter at the leaves, and the expression
expands, every offset of the oracle table holds the tokens of the oracle of the entry (`routeEnvIn_facts`,
`otAt_tdOTabMix_route`, `otAt_oracleExt`). -/
theorem routeCoreBase_turns {x : Ctx} {stripLP : Program ℕ Bool NB BB} (hstripL : ∀ l, stripLP.run l = RI.stripL l)
    (z : Fin (psf x).length → Fin d) {b : EvenProg.TDBase Tb Gl}
    (henv : (ENVR).run (x, List.ofFn z) = ((((cf x), (Pf x)), List.ofFn z), b))
    (hleafF : ∀ l, leafFlagP.run l = RI.leafL l)
    (hpure : ∀ o ∈ moveOrigins (phiP.run (x, List.ofFn z)) (origTP.run (x, List.ofFn z)), ∀ tq ∈ o.2,
      PiecePure (Pf x) railP.run tq)
    (htabT : ∀ l u v e, table l u v = some e →
      (RI.leafL l = false → ReadsInRunAt (TL) e) ∧ (RI.leafL l = true → ∃ Z, LeafReads (TL) (XF).letterOf e Z))
    (hletM : WordNodesFit (TL) (XF) (eraseDecorated (Pf x)) (fun _ J off => NodeLetterFit (XF)
      (eraseDecorated (Pf x)) (turnCoords (XF) (CUP) (eraseDecorated (Pf x))) ((MZR) z).1 (Pf x) J off) 1 (cf x) 0)
    (hsplit : WordNodesFit (TL) (XF) (eraseDecorated (Pf x)) (fun _ J off =>
      ((wordKinds RI.stripL trLabel J).getD 0 0 ≠ 0 → PathTerm ((((MZR) z).1.lookup off).getD (.lit []))) ∧
      ((wordKinds RI.stripL trLabel J).getD 0 0 = 1 ∨ (wordKinds RI.stripL trLabel J).getD 0 0 = 2 →
        MidAligned (Pf x) ((((MZR) z).1.lookup off).getD (.lit [])))) 1 (cf x) 0)
    (honeM : WordNodesFit (TL) (XF) (eraseDecorated (Pf x)) (fun _ J off => leafFlagOf RI.leafL J = true →
      RefsOneLetter (Pf x) ((((MZR) z).1.lookup off).getD (.lit []))) 1 (cf x) 0)
    (hc : ∃ (E : Σ u v, OExpr (R0r).signature u v) (ps : List ℕ),
      CExpr.expandVars (XR) (eraseDecorated (Pf x)) (cf x) = some (E, ps)) :
    ∀ off, EvenProg.otAt b.2.2.1 off = DecoSel.tokens ((OZR) z off) := by
  intro off
  obtain ⟨E0c, ps0c, hE0c⟩ := hc
  have hcapP : ∀ w, wordPerm (TL).σ ((WordNode.dualWord w ++ w).map (XR).letterOf) = 1 := fun w => by
    rw [List.map_append, wordPerm_append, wordPerm_dualWord (T := (TL)) (lo := (XR).letterOf)
      (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) w, mul_inv_cancel]
  rw [(FACTS henv).2.2.2 RI.leafL hleafF hpure]
  exact otAt_oracleExt (otAt_tdOTabMix_route (TL) (XR) (eraseDecorated (Pf x)) _ hreaders (Pf x) ((TZR) z)
    ((VZR) z) RI.leafL (cf x) (wordNodesFit_routeNodeLifts (TL) (XR) (eraseDecorated (Pf x)) (Pf x) ((TZR) z)
      ((VZR) z) RI.leafL (CUP) (CAP) railT (fun _ => rfl) (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a)
      (fun a => readSlots_letterCapOf _ _ a) hcapP (fun l u v e he => htabT l u v e (RI.keptTable_some he).1)
      (cf x) 1 0 hE0c
      (wordNodesFit_letterFit_entryTurns (T := (TL)) (X := (XR)) (railP := railP) (eI := eI) (exprP := exprP)
        (PcP := PcP) (phiP := phiP) (sharedP := sharedP) (origTP := origTP) (trLabel := trLabel)
        (stripLP := stripLP) (x, List.ofFn z) (FACTS henv).2.1 (FACTS henv).1
        RI.stripL hstripL (CUP) (CAP) railT (fun _ => rfl) (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a)
        (fun a => readSlots_letterCapOf _ _ a) (Cd.lo_dual_datum (f := fd) (conj := cj)) (eraseDecorated (Pf x)) 1
        (RI.wordNodesFit_letterFit_keptTable railT (TL) (eraseDecorated (Pf x)) ((MZR) z).1 (Pf x) 1 (cf x) 0
          hletM)
        (wordNodesFit_changeX (eraseDecorated (Pf x)) (fun _ _ _ h => h) 1 1 (cf x) 0 hsplit))
      (wordNodesFit_oneLetter_entryTurns (T := (TL)) (X := (XR)) (railP := railP) (eI := eI) (exprP := exprP)
        (PcP := PcP) (phiP := phiP) (sharedP := sharedP) (origTP := origTP) (trLabel := trLabel)
        (stripLP := stripLP) (x, List.ofFn z) (FACTS henv).2.1 RI.stripL RI.leafL hstripL
        (fun l h => (RI.leaf_disj l h).2) (eraseDecorated (Pf x)) (Pf x) 1
        (wordNodesFit_changeX (eraseDecorated (Pf x)) (fun _ _ _ h => h) 1 1 (cf x) 0 honeM)))) off

/-- **The leaves output the output letters of their expansions under the conditions of the frames of a context**
(Section 14): at every tuple of the domain, every leaf of the expression expanding at the kept table, read under the
condition `C'` of the frames of the walk at the tuple, outputs at the relifting algebra the output letters of its
expansion. The premise `hleafC` of `routeCore_hsvT` at the frames of the context. -/
def RouteCoreAtXCtx.LeafOut {x : Ctx} {r : ℕ}
    {Kd : DescLabels eI q r arity (stripDescBits (finTypeBits (CoreShape (KmaxR) (RI.leafKOR railT))))
      (dirDescBits M.blocks)}
    {Pt : ProbeTables M hsize Λ val}
    {locLP stripLP leafLP : Program ℕ Bool NB BB}
    {K0 K1 Cw ew : ℕ}
    {stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB)}
    {hr : ∀ a, (RTr).readerCount a ≤ d}
    {wt : Λ → ℕ}
    {Cons : HV → ∀ {u v : List (Fin (R0r).letters)} (e : RExpr (R0r).signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (RTr).Perms (R0r).readerCount e → Prop}
    {lift : Fin (R0r).letters → HV}
    {ty : List (Fin (R0r).letters) → HV → List (Fin (RTr).letters)}
    {lmatL : HV → ∀ {u v : List (Fin (R0r).letters)} (e : RExpr (R0r).signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (RTr).Perms (R0r).readerCount e → (RTr).Perms → HV → M.LMat}
    {prowL : HV → ∀ {u v : List (Fin (R0r).letters)} (e : RExpr (R0r).signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (RTr).Perms (R0r).readerCount e →
      (RTr).Perms → HV → ∀ tv : List (Σ a : Fin (R0r).letters, Fin ((R0r).readerCount a)), tv.map Sigma.fst = v → Fin
        M.blocks →
        M.PRow}
    {inLP : Program (VisitIn (RTr) (EL × ℕ) (List (Tok (RTr) × (HV × HV))) HV) (List (Σ a : Fin (R0r).letters, Fin
      ((R0r).readerCount a)))
      (vilBits (R := RTr) (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) NB) (aToksBits (RTr) HV) HV) (lettersBits
        (R0r).readerCount)}
    {hcap : shapeCap (R0r).readerCount d (KmaxR) (RI.leafKOR railT) (coreDirN Pt) ≤ r}
    {σ₀ : HV}
    {ξIn : CoreShape (KmaxR) (RI.leafKOR railT)}
    {dD : ℕ × ℕ × Fin M.blocks}
    {sP : Program Ctx (List (ℕ × ℕ × (CoreShape (KmaxR) (RI.leafKOR railT) × Option ℕ))) eI
      (listBitEncoding (stripDescBits (finTypeBits (CoreShape (KmaxR) (RI.leafKOR railT)))))}
    {valsS : List (Fin r)}
    {stripQ : Program ((Ctx × ℕ) × List (Fin d)) (Fin r) (labelQueryBits eI d) (finBitEncoding r)}
    {hlocL : ∀ l, locLP.run l = (RI.closeL l || RI.localL l)}
    {hstripL : ∀ l, stripLP.run l = RI.stripL l}
    {hleafL : ∀ l, leafLP.run l = RI.leafL l}
    {ok : HV → Fin M.blocks → Prop}
    (C : RouteCoreAtXCtx (TDd := TDd) (fd := fd) (cj := cj) (sV := sV)
    (laws := laws) (Cd := Cd) (railT := railT) (A := A) (act := act) (hreaders := hreaders) (hq := hq) (code := code)
    (hrd := hrd) (hrL := hrL) (M := M) (op := op) (hop := hop) (couponOutL := couponOutL) (carries := carries)
    (island := island) (un := un) (hun := hun) (hunlo := hunlo) (hS := hS) (hcount := hcount) (hreaders₀ := hreaders₀)
    (hτ := hτ) (Pf := Pf) (cf := cf) (mkf := mkf) (Tmf := Tmf) (Wsf := Wsf) (Wof := Wof) (wpf := wpf) (D₀f := D₀f)
    (hEf := hEf) (hlo := hlo) (hdual := hdual) (hmate := hmate) (Hout := Hout) (Qw := Qw) (B := B) (dflt := dflt)
    (refOff := refOff) (hclosed := hclosed) (hD := hD) (hRD := hRD) (hwb := hwb) (hwn := hwn) (hpos := hpos)
    (htvY := htvY) (hrailY := hrailY) (hfitY := hfitY) (hcover₀ := hcover₀) (hcover := hcover) (hcoup := hcoup)
    (RI := RI) (Tb := Tb) (LB := LB) (Gl := Gl) (leafRP := leafRP) (leafOP := leafOP) (islandColP := islandColP)
    (islandTokProgram := islandTokProgram) (eI := eI) (code₀ := code₀) (mate := mate) (sliceLP := sliceLP) (trProgram := trProgram)
    (leafP := leafP) (LK := LK) (cupFbP := cupFbP) (capFbP := capFbP) (clP := clP) (trFbP := trFbP) (FbW := FbW)
    (Ks := Ks) (tlP := tlP) (htl := htl) (slot0 := slot0) (loProgram := loProgram) (railP := railP) (hrail := hrail)
    (leafFlagP := leafFlagP) (exprP := exprP) (PcP := PcP) (phiP := phiP) (sharedP := sharedP) (origTP := origTP)
    (origIP := origIP) (marksProgram := marksProgram) (trLabel := trLabel) (c₀ := c₀) (harity := harity) (x := x) (Pt := Pt) (locLP
      := locLP) (stripLP := stripLP) (leafLP := leafLP) (K0 := K0) (K1 := K1) (Cw := Cw) (ew := ew) (stripVPL :=
      stripVPL) (hr := hr) (wt := wt) (Cons := Cons) (lift := lift) (ty := ty) (lmatL := lmatL) (prowL := prowL) (inLP
      := inLP) (hcap := hcap) (σ₀ := σ₀) (ξIn := ξIn) (dD := dD) (sP := sP) (valsS := valsS) (stripQ := stripQ) (hlocL
      := hlocL) (hstripL := hstripL) (hleafL := hleafL) (ok := ok) (Kd := Kd)) : Prop :=
  ∀ z (hz : C.D z) s, IsLeafC s → ∀ {E : Σ u v, OExpr (R0r).signature u v} {ps : List ℕ},
    CExpr.expandVars (XR) (eraseDecorated (Pf x)) s = some (E, ps) →
    ∀ (y' : List (Fin d)) (off : ℕ) (ρ : HV) (τ' : (ARZ z).Sel), (C.frames z hz).C' s y' off ρ τ' →
      ((ARZ z).den (𝐇ℤ z s y' off ρ τ')).map Sigma.fst = E.2.1

/-- **The output selected word of a visited island core has the length of its output word** at every tuple of a
domain (Section 14; the premise `hsvT` of `RouteCoreAtXCtx.coreOf`): `TDLegFrames.length_outOL_core` at the frames of
the walk at the tuple, from the root of the walk of the text (the expression, the offset `0`, the right lift `1`, the
tuple and the empty input selection), when the expression expands at the kept table and every leaf outputs under the
condition `C'` of the frames the output letters of its expansion. -/
theorem routeCore_hsvT {x : Ctx} {stripLP : Program ℕ Bool NB BB} {Cw ew : ℕ}
    {D : (Fin (psf x).length → Fin d) → Prop} {bZ : (Fin (psf x).length → Fin d) → EvenProg.TDBase Tb Gl}
    (frames : ∀ z, D z → TDLegFrames Tb LB Gl (R0r) HV d (TL) (R0r).readerCount hreaders un hun act leafRP leafOP
      islandColP islandTokProgram carries eI (ENVR) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code code₀
        (moveRtProgram (TL) (R0r).readerCount hreaders un hun act) PT DZ (ARZ)
        (fun _ σ => σ.1) Cw ew x (List.ofFn z) (cf x) (Pf x) (bZ z) z 𝐇ℤ island)
    (hc : ∃ (E : Σ u v, OExpr (R0r).signature u v) (ps : List ℕ),
      CExpr.expandVars (XR) (eraseDecorated (Pf x)) (cf x) = some (E, ps))
    (hleafC : ∀ z (hz : D z) s, IsLeafC s → ∀ {E : Σ u v, OExpr (R0r).signature u v} {ps : List ℕ},
      CExpr.expandVars (XR) (eraseDecorated (Pf x)) s = some (E, ps) →
      ∀ (y' : List (Fin d)) (off : ℕ) (ρ : HV) (τ' : (ARZ z).Sel), (frames z hz).C' s y' off ρ τ' →
        ((ARZ z).den (𝐇ℤ z s y' off ρ τ')).map Sigma.fst = E.2.1) :
    ∀ (vR : RowVisit (R0r).signature HV (Fin (psf x).length → Fin d) (fun z => (ARZ z).Sel) d) (tq : ℕ)
      (cl U : CExpr (R0r).signature),
      RowVisitsAt code act (EvenProg.inPC (TL) (XF) (eraseDecorated (Pf x))) (EvenProg.outPC (TL) (XF)
        (eraseDecorated (Pf x))) (eraseDecorated (Pf x)) (ARZ) 𝐇ℤ carries island (ℝℤ x) vR tq →
      vR.node = .comp cl U → island (.comp cl U) = true → ∀ z, D z →
        ((ARZ z).den (outOL code act (EvenProg.inPC (TL) (XR) (eraseDecorated (Pf x)))
          (EvenProg.outPC (TL) (XR) (eraseDecorated (Pf x))) (eraseDecorated (Pf x)) (ARZ z) (𝐇ℤ z) vR.node (vR.y z)
            vR.off vR.ρ (vR.σ z))).length = outLenC (eraseDecorated (Pf x)) (.comp cl U) := by
  intro vR tq cl U hv hn hI z hz
  have hv' : RowVisitsAt code act (EvenProg.inPC (TL) (XR) (eraseDecorated (Pf x)))
      (EvenProg.outPC (TL) (XR) (eraseDecorated (Pf x))) (eraseDecorated (Pf x)) (ARZ) 𝐇ℤ carries island (ℝℤ x) vR
      tq := by
    rw [inPC_congr (eraseDecorated (Pf x)) (TL) (X := XR) (X' := XF) rfl,
      outPC_congr (eraseDecorated (Pf x)) (TL) (X := XR) (X' := XF) rfl]
    exact hv
  rw [← hn]
  exact TDLegFrames.length_outOL_core (fun _ => rfl) (frames z hz) hc (hleafC z hz) (ℝℤ x) rfl rfl rfl rfl rfl hv' hn
    hI

/-- **The input selected word of a node reached by the walk of the text has the input letters of its expansion** at
the codes of the cast tuples of the domain (Lemma 14.36; the premise `hinW` of `RouteCoreAtXCtx.coreOf`):
`routeCoreStart_inLetters` at the walk of the context, the visit read through the codes of the cast
(`RowVisitsAt.comap`). -/
theorem routeCore_hinW (hcountT : ∀ a, 0 < (TDd.datum fd cj).readerCount a)
    (couponLetters : ∀ ρ k g (tu : TSel (Cd.datum fd cj).readerCount),
      tu.letters = (Cd.datum fd cj).signature.input k →
        (couponOutL ρ k g tu).letters = (Cd.datum fd cj).signature.output k)
    (hact1 : ∀ t, act t 1 = 1) (x : Ctx) :
    ∀ (vR : RowVisit (R0r).signature HV (Fin (psf x).length → Fin d) (fun z => (ARZ z).Sel) d) (tq : ℕ),
      RowVisitsAt code act (EvenProg.inPC (TL) (XF) (eraseDecorated (Pf x))) (EvenProg.outPC (TL) (XF)
        (eraseDecorated (Pf x))) (eraseDecorated (Pf x)) (ARZ) 𝐇ℤ carries island (ℝℤ x) vR tq →
      ∀ {E : Σ u v, OExpr (R0r).signature u v} {ps : List ℕ},
        CExpr.expandVars (XF) (eraseDecorated (Pf x)) vR.node = some (E, ps) →
        ∀ a, (𝔻 x) a → TSel.letters ((ARZ ((𝕫𝕔 x) a)).den (vR.σ ((𝕫𝕔 x) a))) = E.1 :=
  fun _ _ hv _ _ hE a ha => routeCoreStart_inLetters (C := TDd) (f := fd) (conj := cj) (s := sV) (laws := laws)
    (C₀ := Cd) (A := A) (act := act) (readers := (Cd.datum fd cj).readerCount) (hreaders := hreaders) (hq := hq)
    (code := code) (hrd := hrd) (hrL := hrL) (M := M) (τ := τ) (X := XF) (Asel := SelAlg.explicit (TDd.datum fd cj))
    (Φ := Finset.univ) (words := []) (op := op) (hop := hop) (couponOutL := couponOutL) (carries := carries)
    (island := island) (arity := arity) (RW := 𝕎) (harity := harity) (hcount := hcountT) (hτ := hτ)
    (hΦall := fun _ => Finset.mem_univ _) (hτΦ := fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
    (hpos := hpos) (couponLetters := couponLetters) (hact1 := hact1) (x := x)
    (hv := (hv.comap (𝕫𝕔 x)).row_visits) (hE := hE) a ha

/-- **The invariant of the walk of a context holds along the walk of the cores** (Section 14): at every node
reached from the root of the walk of the text with no island test (`rowVisits_Q`, the island test plays no part in
the invariant). -/
theorem routeCore_walkQ (hact1 : ∀ t, act t 1 = 1) (x : Ctx) :
    ∀ v, RowVisits code act (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).ws (𝕎 x).AL (𝕎 x).HoutL carries (fun _ => false) (𝕎 x).root v →
      ∀ t, (𝕎 x).D t → (𝕎 x).Q t v.ρ v.node (v.y t) v.off (v.σ t) :=
  rowVisits_Q (T := routeLiftedU TDd fd cj sV Cd) (readers := (Cd.datum fd cj).readerCount) (hreaders := hreaders)
    (act := act) (code := code) (ws := (𝕎 x).ws) (AL := (𝕎 x).AL) (D := (𝕎 x).D) (inProgram := (𝕎 x).inProgram)
    (outP := (𝕎 x).outP) (HoutL := (𝕎 x).HoutL) (carries := carries) (island := fun _ => false) (v₀ := (𝕎 x).root)
    (Q := (𝕎 x).Q) (hQc := (𝕎 x).hQc) (hQt := (𝕎 x).hQt) (hQ1 := (𝕎 x).hQ1) (hact1 := hact1) (hQ₀ := (𝕎 x).hQ₀)

/-- **At a composite reached by the walk of the cores of a context the second arm reads the output of the first kept
by the move by `1`** at every tuple of a domain inside the image of the domain of the text under its codes (the
premise `hcR` of the data of a core, Section 14): the visit read through the codes is reached by the walk of the
text (`RowVisits.comap`), where the invariant holds (`routeCore_walkQ`) and gives the relift (`RouteWalkAt.hcQ`). -/
theorem routeCore_hcR (hact1 : ∀ t, act t 1 = 1) {x : Ctx} {D : (Fin (psf x).length → Fin d) → Prop}
    (hDz : ∀ z, D z → ∃ t, (𝕎 x).D t ∧ (𝕎 x).cz t = z) :
    ∀ v, RowVisits (WkR).code (WkR).act (WkR).inProgram (WkR).outP (WkR).ws (WkR).AL (WkR).HoutL carries (fun _ => false)
      (ℝℤ x) v → ∀ f g,
      v.node = .comp f g → ∀ z, D z → v.CompRelift (R0r).readerCount (WkR).code (WkR).act (WkR).inProgram (WkR).outP
        (WkR).ws (WkR).AL (WkR).HoutL f g z := by
  intro v hv f g hn z hz
  obtain ⟨t, ht, rfl⟩ := hDz z hz
  have hQ := routeCore_walkQ hact1 x (v.comap (𝕎 x).cz) (hv.comap (𝕎 x).cz) t ht
  have hn' : (v.comap (𝕎 x).cz).node = .comp f g := hn
  rw [hn'] at hQ
  exact (𝕎 x).hcQ t ht v.ρ f g _ v.off _ hQ

/-- **At a tensor product reached by the walk of the cores of a context the arms read the moved parts of the input**
at every tuple of a domain inside the image of the domain of the text under its codes (the premise `hTv` of the
data of a core, Section 14; `RouteWalkAt.htQ` at the visit read through the codes). -/
theorem routeCore_hTv (hact1 : ∀ t, act t 1 = 1) {x : Ctx} {D : (Fin (psf x).length → Fin d) → Prop}
    (hDz : ∀ z, D z → ∃ t, (𝕎 x).D t ∧ (𝕎 x).cz t = z) :
    ∀ v, RowVisits (WkR).code (WkR).act (WkR).inProgram (WkR).outP (WkR).ws (WkR).AL (WkR).HoutL carries (fun _ => false)
      (ℝℤ x) v → ∀ f g,
      v.node = .tensor f g → ∀ z, D z → v.TensorMoves (R0r).readerCount (WkR).code (WkR).act (WkR).inProgram (WkR).outP
        (WkR).ws (WkR).AL f g z := by
  intro v hv f g hn z hz
  obtain ⟨t, ht, rfl⟩ := hDz z hz
  have hQ := routeCore_walkQ hact1 x (v.comap (𝕎 x).cz) (hv.comap (𝕎 x).cz) t ht
  have hn' : (v.comap (𝕎 x).cz).node = .tensor f g := hn
  rw [hn'] at hQ
  exact (𝕎 x).htQ t ht v.ρ f g _ v.off _ hQ

/-- **The output selected word of a node reached by the walk of the cores of a context has the output letters of its
expansion** at every tuple of a domain inside the image of the domain of the text under its codes (the premise
`hletv` of the data of a core, Lemma 14.36; the first part of `routeVisit_posCodeOut` at the visit read through the
codes). -/
theorem routeCore_hletv (hcountT : ∀ a, 0 < (TDd.datum fd cj).readerCount a)
    (couponLetters : ∀ ρ k g (tu : TSel (Cd.datum fd cj).readerCount),
      tu.letters = (Cd.datum fd cj).signature.input k →
        (couponOutL ρ k g tu).letters = (Cd.datum fd cj).signature.output k)
    (hact1 : ∀ t, act t 1 = 1) {x : Ctx} {D : (Fin (psf x).length → Fin d) → Prop}
    (hDz : ∀ z, D z → ∃ t, (𝕎 x).D t ∧ (𝕎 x).cz t = z) :
    ∀ v, RowVisits (WkR).code (WkR).act (WkR).inProgram (WkR).outP (WkR).ws (WkR).AL (WkR).HoutL carries (fun _ => false)
      (ℝℤ x) v → ∀ z, D z →
      ∀ {E : Σ u v, OExpr (R0r).signature u v} {ps : List ℕ}, CExpr.expandVars (XF) (WkR).ws v.node = some (E, ps) →
        TSel.letters (v.outSel (R0r).readerCount (WkR).code (WkR).act (WkR).inProgram (WkR).outP (WkR).ws (WkR).AL
          (WkR).HoutL z) = E.2.1 := by
  intro v hv z hz E ps hE
  obtain ⟨t, ht, rfl⟩ := hDz z hz
  exact (routeVisit_posCodeOut (T := routeLiftedU TDd fd cj sV Cd) (laws := laws) (M := M) (mat := routeMat Cd fd cj)
    (A := A) (act := act) (hreaders := hreaders) (hpos := hpos) (hcount := hcountT) (hq := hq) (code := code)
    (hr := hrd) (hrL := hrL) (hτ := hτ) (X := XF) (ws := (𝕎 x).ws) (wp := (𝕎 x).wp)
    (Asel := SelAlg.explicit (TDd.datum fd cj)) (inProgram := (𝕎 x).inProgram) (outP := (𝕎 x).outP) (hinP := (𝕎 x).hinP)
    (houtP := (𝕎 x).houtP) (hE := (𝕎 x).hE) (Φ := Finset.univ) (π := (𝕎 x).π) (hτπ := (𝕎 x).hτπ) (hπ := (𝕎 x).hπ)
    (G := (𝕎 x).G) (hΦ := (𝕎 x).hΦ) (words := []) (hΦall := fun _ => Finset.mem_univ _)
    (hτΦ := fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) (hop := hop) (closed := (𝕎 x).closed)
    (dflt := (𝕎 x).dflt) (D := (𝕎 x).D) (hD := (𝕎 x).hD) (hDt := (𝕎 x).hDt) (cz := (𝕎 x).cz) (hdec := (𝕎 x).hdec)
    (AL := (𝕎 x).AL) (HoutL := (𝕎 x).HoutL) (couponOutL := couponOutL) (couponLetters := couponLetters)
    (O := (𝕎 x).O) (Qo := (𝕎 x).Qo) (Q := (𝕎 x).Q) (hQc := (𝕎 x).hQc) (hQt := (𝕎 x).hQt)
    (hQ1 := fun z hz ρ g y off σ h => (𝕎 x).hQ1 z hz ρ g y off _ σ h) (hact1 := hact1) (hwb := (𝕎 x).hwb)
    (hout := (𝕎 x).hout) (hcoup := (𝕎 x).hcoup) (hnat := (𝕎 x).hnat) (hunt := (𝕎 x).hunt) (off₀ := (𝕎 x).off₀)
    (σ₀ := (𝕎 x).σ₀) (hQ₀ := (𝕎 x).hQ₀) (hden₀ := (𝕎 x).hden₀) (hfit₀ := (𝕎 x).hfit₀) (ℓ₀ := (𝕎 x).ℓ₀)
    (hℓ₀ := (𝕎 x).hℓ₀) (sv := (𝕎 x).sv) (Wm := (𝕎 x).Wm) (lit := (𝕎 x).lit) (refOK := (𝕎 x).refOK) (htv := (𝕎 x).htv)
    (hrail := (𝕎 x).hrail) (hcover := (𝕎 x).hcover₀) (carries := carries) (island := fun _ => false)
    (S' := routeSignatureM Cd fd cj)
    (hv.comap (𝕎 x).cz) hE).1 t ht

end RouteCoreAtX

section KeptLeaf

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

/-- **A leaf expanding at the kept table expands alike at the table of the route** (Lemma 14.37): a table node
expanding at the kept table has its entry there, which is the entry of the table (`RouteIslandC.keptTable_some`);
the other leaves read no table (`expandVars_congr_tables`). -/
theorem RouteIslandC.expandVars_table_of_kept_leaf (D : RouteIslandC C TD f conj s laws B M rail table T NT states)
    (railT : Letter → Bool) (ws : WordProgram) :
    ∀ c : CExpr (C.datum f conj).signature, IsLeafC c → ∀ {r : (Σ u v, OExpr (C.datum f conj).signature u v) × List ℕ},
      CExpr.expandVars (C.routeExpansion f conj railT D.keptTable) ws c = some r →
        CExpr.expandVars (C.routeExpansion f conj railT table) ws c = some r := by
  intro c hc r h
  have hT : c.TablesAll (fun l a b => D.keptTable l (portWordAt ws a) (portWordAt ws b) =
      table l (portWordAt ws a) (portWordAt ws b)) := by
    cases c with
    | table l a b =>
        show D.keptTable l (portWordAt ws a) (portWordAt ws b) = table l (portWordAt ws a) (portWordAt ws b)
        have h2 : (D.keptTable l (portWordAt ws a) (portWordAt ws b)).map _ = some r := h
        cases hk : D.keptTable l (portWordAt ws a) (portWordAt ws b) with
        | none =>
            rw [hk] at h2
            cases h2
        | some e' => rw [(D.keptTable_some hk).1]
    | comp _ _ => exact (hc : False).elim
    | tensor _ _ => exact (hc : False).elim
    | occ _ => trivial
    | read _ => trivial
    | select _ => trivial
    | identity _ => trivial
    | cup _ => trivial
    | cap _ => trivial
  unfold EvenDatumCore.routeExpansion at h ⊢
  rw [← expandVars_congr_tables C.lo (C.lo_dual_datum (f := f) (conj := conj)) railT table D.keptTable ws c hT]
  exact h

end KeptLeaf

end SymPlGH.Record.Direct
