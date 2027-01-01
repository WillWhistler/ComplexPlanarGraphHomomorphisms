module

public import SymPlGH.Even.Direct.Route.RouteInputShape
public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Even.Direct.Route.RouteStartFacts
public import SymPlGH.Even.Direct.CompactPhiW
public import SymPlGH.Even.Direct.CompactSLP

/-!
# The typed input values of the walks of the route at the data of a state

Lemmas 14.34 and 14.37 (Lemma 14.24), with the cut graph of the walk.

At a state `p`, over the compact program of positions with sharing `cr.build` and the compressed program of a
straight-line program `S` of its keys, the input values of an entry are the merged table of its inputs over the table
of the input pieces (`routeInputOriginTable`), with its group words (`routeFamInputMerged`). The typed input value of
the walk at a tuple `Y` of codes is the typed oracle of that table at the left lifts of the inputs of the word nodes of
the expression of the entry, its members read at the values of the group words (`routeFamIr`). The reference data off
the rails are those `routeRefOff` accepts over the compact program (`routeFamRefOff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CutGraph SymPlGH.Record.Direct.KeyRuns

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false in
set_option hygiene false in
local notation "TTL" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))

set_option quotPrecheck false in
set_option hygiene false in
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
set_option hygiene false in
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
set_option hygiene false in
local notation "CF[" p ", " hpos ", " S "]" =>
  routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)).1 PHI[p, S]

variable (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a) (cr : CutGraph.CutReads (routeRd X))
  (S : KeySLP)

/-- **The merged table of the inputs of an entry at a state with its group words**: the compact input values over the
compressed program with the rails of the input pieces put back. -/
abbrev routeFamInputMerged : List (ℕ × DecoSel (routeRd X) ℕ) × List GroupWordNode :=
  routeMerged cr.build PCW[p, S] PHI[p, S] (routeRail X) cr.build.inputs (routeInputOriginTable X p hpos)

/-- **The reference data off the rails of the walk at a state**: those `routeRefOff` accepts over the compact
program. -/
abbrev routeFamRefOff : ℕ × DecoLetter → Bool :=
  routeRefOff X (compactProg cr.build PCW[p, S])

/-- **The typed input value of the walk at a state and a tuple of codes** (Lemma 14.24): the typed
oracle of the merged input table at the left lifts of the inputs of the word nodes of the expression of the entry, its
members read at the values of the group words of the table at the leaves of the tuple. -/
def routeFamIr (hreaders₀ : ∀ l a, (routeTDatum X).readerCount ((TTL).lo l a) = (routeRd X).readerCount a)
    (Y : List (Fin (textLabelCount (routeTDatum X)))) (off : ℕ) : DecoSel (routeTDatum X) (routeTDatum X).Perms :=
  tdOracleL TTL (routeEx X).letterOf hreaders₀ (compactProg cr.build PCW[p, S])
    (tableOracle (routeFamInputMerged X p hpos cr S).1 fun m =>
      (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (routeFamInputMerged X p hpos cr S).2
        (liftLeaf TTL (textLabelCode (routeTDatum X))
          (EvenProg.outPC TTL (routeEx X) (eraseDecorated (compactProg cr.build PCW[p, S]))) (CF[p, hpos, S]) Y)
        m).left)
    (inLiftsC (EvenProg.inPC TTL (routeEx X) (eraseDecorated (compactProg cr.build PCW[p, S])))
      (EvenProg.outPC TTL (routeEx X) (eraseDecorated (compactProg cr.build PCW[p, S]))) 1 (CF[p, hpos, S])) off

end Route

end SymPlGH.Record.Direct
