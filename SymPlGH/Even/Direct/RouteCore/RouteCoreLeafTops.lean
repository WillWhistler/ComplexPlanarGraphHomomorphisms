module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomP
public import SymPlGH.Even.Direct.Route.RouteIslandCore
public import SymPlGH.Even.Direct.Route.RouteOpenInputs

/-!
# The leaves of a text of the route carry the label `1` at the data of the island cores

Lemma 14.37.

The entries of the table of the route are forced at the typed datum up to their read layers (`RouteIslandC.forced`,
at the twist of the route). So at every consistent labelling at the lifts the leaves of a text of the route other than
its occurrences carry the label `1` (`routeTD_htop`), in the form of the hypothesis `htop_t` of the data of the block of
an island core, at the readers of the route and the lifted letters of the route (`RouteIslandC.htop_t`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

open SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **At the data of the island cores the leaves of a text of the route other than its occurrences carry the label
`1`** at every consistent labelling at the lifts (the hypothesis `htop_t` of the data of the block of an island core):
the entries of the table are forced (`RouteIslandC.forced`) at the twist of the route. -/
theorem RouteIslandC.htop_t {M : MoritaLines ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) (routeTD_laws X (routeTyping X))} {Tr : ReplayTable (routeLetters X).K.K}
    {NT : NodeTables ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature} {states : Set MacroState}
    (Dᵢ : RouteIslandC (routeDatumAt X (routeTyping X)) (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X))
      M (routeRail X) (routeTableSide X).table Tr NT states)
    (ws : WordProgram) :
    ∀ c : CExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature, IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).signature u v} {ps : List ℕ},
      CExpr.expandVars ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) ws c = some (E, ps) →
      ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C))
        (ℓ : Expr.Labels ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).Perms (routeReaders X) E.2.2),
        ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).LiftConsistentNode (routeTD_laws X (routeTyping X))
          (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
            (routePerm X) (routeDatumAt X (routeTyping X))).dim
          (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
            (routePerm X) (routeDatumAt X (routeTyping X))).σ
          ((routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))).passage
              (routeTD_laws X (routeTyping X)))
          (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K))
          (routeTwist X (routeTyping X))
          (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
          (routeReaders X) ρ E.2.2 ℓ →
        Expr.top E.2.2 ℓ = 1 :=
  routeTD_htop X Dᵢ.forced (routeReaders X) ws

end Route

end SymPlGH.Record.Direct
