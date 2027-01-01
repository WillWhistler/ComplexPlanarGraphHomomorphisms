module

public import SymPlGH.Even.Direct.Route.RouteFamStarts
public import SymPlGH.Even.Direct.Route.RouteTransportKeys
public import SymPlGH.Even.Direct.Route.RouteOwnerShape
public import SymPlGH.Even.Direct.Route.RouteOwnerTabs
public import SymPlGH.Even.Direct.Elim.ElimOwnerUntw
public import SymPlGH.Even.Direct.Cut.CutRibbonJoins
public import SymPlGH.Even.Direct.Route.RouteCurrentPerms
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPremises
public import SymPlGH.Even.Direct.Replay.ReplayElimOK

/-!
# The merged values of the walk of the route at a respelled terminal state

Lemmas 14.34 and 14.37, at the typed datum of Lemma 14.24.

At the lifted letters of the route the rails, the strands and the bank currents have the permutation one
(`routeTL_rail`, `routeTL_strand`, `routeLifted_σ_bankLetter`), the dual letters permute by the inverse
(`routeTL_mate`), and the facts of the respelled terminal state that the typing of the merged inputs reads hold there:
the ports occur once (`ports_nodup_of_opposite`), the compiled words end in the empty word (`derivedDeco_empty`), the
sources of the transports carry no rail (`routeTransport_src_rail`), the owners have the shape of their typed strands
(`ownerWalkShape_route`), the expressions of the vertices are their twists and output their rows
(`kteOK_of_elimInv`), and the port words have the lengths of the ribbons (`portWordAt_length_terminal`). So the merged
values of the walk of the route are typed from the typing of the compact values at the keys without rails, the typing
of the values of the elimination and its tables (`routeFam_typedMerged_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-- A coupon of a recipe is a leaf of the recipe. -/
theorem coupon_mem_leavesOf_of_mem_recipeTriples :
    ∀ (r : SymPlGH.Record.Direct.Expr) {c : ℕ × ℕ × ℕ}, c ∈ recipeTriples r → Expr.coupon c.1 c.2.1 c.2.2 ∈ leavesOf r
  | .coupon l s t, c, h => by
      simp only [recipeTriples, List.mem_singleton] at h
      subst h
      simp [leavesOf]
  | .identity _, _, h => by simp [recipeTriples] at h
  | .cup _, _, h => by simp [recipeTriples] at h
  | .cap _, _, h => by simp [recipeTriples] at h
  | .comp f g, c, h => by
      simp only [recipeTriples, List.mem_append] at h
      simp only [leavesOf, List.mem_append]
      rcases h with h | h
      · exact Or.inl (coupon_mem_leavesOf_of_mem_recipeTriples f h)
      · exact Or.inr (coupon_mem_leavesOf_of_mem_recipeTriples g h)
  | .tensor f g, c, h => by
      simp only [recipeTriples, List.mem_append] at h
      simp only [leavesOf, List.mem_append]
      rcases h with h | h
      · exact Or.inl (coupon_mem_leavesOf_of_mem_recipeTriples f h)
      · exact Or.inr (coupon_mem_leavesOf_of_mem_recipeTriples g h)

end CutGraph

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false in
local notation "TT" => routeTable X (routeTyping X)

set_option quotPrecheck false in
local notation "LO" => (routeTableSide X).NT.listOne

set_option quotPrecheck false in
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

set_option quotPrecheck false in
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel

set_option quotPrecheck false in
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

set_option quotPrecheck false in
local notation "CRT[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (respellState p) TP ss rd

set_option quotPrecheck false in
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "WF[" p ", " hpos "]" =>
  (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)).1

set_option quotPrecheck false in
local notation "PF[" p ", " hpos ", " TP ", " ss ", " rd ", " S "]" =>
  compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S]

set_option quotPrecheck false in
local notation "WSF[" p ", " hpos ", " TP ", " ss ", " rd ", " S "]" =>
  eraseDecorated (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S])

set_option quotPrecheck false in
local notation "TLr" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))

set_option quotPrecheck false in
local notation "QR" => railTyped (ClassVariant D DL DR C) (routeKeyData X (routeTyping X)).names (routeRail X)

set_option quotPrecheck false in
local notation "DD[" p "]" => routeDeco X p

set_option quotPrecheck false in
local notation "RP[" p "]" => respellState p

/-- **The merged values of the walk of the route are typed** (`routeFam_typedMerged_starts`) at the lifted letters
of the route, the facts of the respelled terminal state read by the typing of the merged inputs holding there; from
the typing of the compact values at the keys without rails (`hcompT`), the typing of the values of the instrumented
elimination over the decorated replay (`hWT`), its tables with references of at most one letter (`htab`) and the
expansion of the expression of the walk (`hE`). -/
theorem routeFam_typedMerged_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hshp : routeShapes X p)
    (hcaps : PureCapsAt (routeRail X) p) (hcups : CupsOffAt (routeRail X) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (routeTDatum X).Reg (routeTDatum X).Reg (routeLetters X).K.K}
    {act : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
    {hreaders : ∀ l a, (routeTDatum X).readerCount ((TLr).lo l a) = (routeRd X).readerCount a}
    {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ s, Fin ((routeTDatum X).slots s))}
    (hτ : SlotTwist TLr A act (routeRd X).readerCount hreaders τ)
    {tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter} {loT : Letter → Fin (routeTDatum X).letters}
    (hdual : ∀ x l, tl (dualLetter x) ((TLr).σ ((routeEx X).letterOf x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = (TLr).lo l ((routeEx X).letterOf x))
    (hsd : ∀ y, (routeTDatum X).letterSort (loT (dualLetter y)) = (routeTDatum X).letterSort (loT y))
    {d : ℕ} (code : (routeTDatum X).Perms ↪ Fin d) (y : List (Fin d))
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) WSF[p, hpos, TP, ss, rd, S] (routeExpr WF[p, hpos] PHI[p, S]) = some (E, ps))
    (hcompT : ∀ off < nWord (routeExpr WF[p, hpos] PHI[p, S]),
      (routeMovedOrigins X p hpos S off).any (pieceHasRail PF[p, hpos, TP, ss, rd, S] (routeRail X)) = false →
      TypedSelM hτ (pairValue hτ.act hτ.mul (CRT[p, hpos, TP, ss, rd]).build.words
          (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
            (routeExpr WF[p, hpos] PHI[p, S]) y)) (routeEx X).letterOf PF[p, hpos, TP, ss, rd, S]
        (routeStart TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S] (routeExpr WF[p, hpos] PHI[p, S])
          (routeFamMarks X p, []) (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S]))
        ((((compactTurns (CRT[p, hpos, TP, ss, rd]).build PCW[p, S].length).lookup off).getD (.lit [])).map
          (pairValue hτ.act hτ.mul (CRT[p, hpos, TP, ss, rd]).build.words
            (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
              (routeExpr WF[p, hpos] PHI[p, S]) y)))
        ((slotLiftsC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S]
          (turnCoords (routeEx X) (routeLetterCup X) WSF[p, hpos, TP, ss, rd, S])
          (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S]) 1
          (routeExpr WF[p, hpos] PHI[p, S])).getD off []))
    (hWT : ∀ off < nWord (routeExpr WF[p, hpos] PHI[p, S]),
      (routeMovedOrigins X p hpos S off).any (pieceHasRail PF[p, hpos, TP, ss, rd, S] (routeRail X)) = true →
      TypedSelM hτ (pairValue hτ.act hτ.mul (CRT[p, hpos, TP, ss, rd]).build.words
          (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
            (routeExpr WF[p, hpos] PHI[p, S]) y)) (routeEx X).letterOf ((routeDeco X p).prog (respellState p))
        (routeStart TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S] (routeExpr WF[p, hpos] PHI[p, S])
          (routeFamMarks X p, []) (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S]))
        ((((decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
          (respellState p)).2.2.1.lookup off).getD (.lit [])).map (AccTerm.eval (fun j =>
            (⟨(liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
                (routeExpr WF[p, hpos] PHI[p, S]) y j).1,
              (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
                (routeExpr WF[p, hpos] PHI[p, S]) y j).2⟩ :
              (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))) fun _ => 1))
        ((slotLiftsC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S]
          (turnCoords (routeEx X) (routeLetterCup X) WSF[p, hpos, TP, ss, rd, S])
          (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S]) 1
          (routeExpr WF[p, hpos] PHI[p, S])).getD off []))
    (htab : TabOK ((routeDeco X p).prog (respellState p))
      (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p))) :
    RouteTypedMerged TLr hτ (pairValue hτ.act hτ.mul (CRT[p, hpos, TP, ss, rd]).build.words
        (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
          (routeExpr WF[p, hpos] PHI[p, S]) y))
      (routeEx X) WSF[p, hpos, TP, ss, rd, S] (routeExpr WF[p, hpos] PHI[p, S]) (routeFamMarks X p, [])
      (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S]) (CRT[p, hpos, TP, ss, rd]).build PCW[p, S]
      (turnCoords (routeEx X) (routeLetterCup X) WSF[p, hpos, TP, ss, rd, S]) (routeRail X)
      (routeMovedOrigins X p hpos S) (routeMovedInputs X p hpos S) := by
  have hT' := respellState_terminal TT p hT hprobes
  have hF := route_seg_facts X hT hprobes typed hlabels
  have hmate : ∀ x, (TLr).σ ((routeEx X).letterOf (dualLetter x)) = ((TLr).σ ((routeEx X).letterOf x))⁻¹ :=
    routeTL_mate X
  have hσ : ∀ j : Fin (routeRd X).letters, RouteCoupons.IsRail (κ := routeKeyData X (routeTyping X)) j →
      (TLr).σ j = 1 := routeTL_rail X
  have hstrand : ∀ s b, (TLr).σ ((routeEx X).letterOf ((routeTable X (routeTyping X)).L.strand s, b)) = 1 :=
    fun s b => routeTL_strand X s b
  have hcur : ∀ M, (routeTyping X).cur M → (TLr).σ ((routeEx X).letterOf (M, false)) = 1 :=
    fun M hM => routeLifted_σ_bankLetter X (routeTyping X) _ _ hM false
  have hslots := routeDeco_slotsAt X hT hprobes TLr
  have hownE := elimInv_routeOwners X hT hprobes typed hlabels hLC hshp hcups hpos TLr
    (routeStart TLr (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2
      (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S])) (fun _ => 1) hmate (routeTL_dual X) hσ hstrand hcur
  have hok : ∀ v < (RP[p]).1.2.2.length, KtExprOK (routeRd X) TLr (routeEx X) (routeDecoWords X p)
      ((DD[p]).addrOf (RP[p])) (vertexAt (RP[p]) v).2
        (vertexExpr (routeEx X) (routeTableSide X).NT TT (DD[p]) (RP[p]) v) :=
    kteOK_of_elimInv (routeDecoNodes X hpos p) (by unfold routeDecoNodes; erw [decoNodesM_map, stateNodesW_map])
      (elimInv_routeNodes X hT hprobes typed hlabels hLC hshp hpos TLr (routeTurnCoords X p) _ (fun _ => 1) hmate
        (routeTL_dual X) (routeDecoNodes_portsNodup X hT hprobes hpos) hslots hownE)
  exact routeFam_typedMerged_starts X hT hprobes typed hlabels hLC hshp hcaps hcups hpos hS TP hss hrd hτ hmate hdual
    hlo hsd code y hE hcompT hWT htab (ports_nodup_of_opposite (respellState p).1 hT'.wellFormed hT'.opposite)
    (derivedDeco_empty (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (respellState p))
    (fun v hv => (hok v hv).2)
    (fun v r hr c hc hct j hj => by
      obtain ⟨l, s', t'⟩ := c
      simp only at hct
      subst hct
      exact routeTransport_src_rail X hT typed (lt_of_vertexAt_inr hr) hr
        (coupon_mem_leavesOf_of_mem_recipeTriples r hc) j hj)
    (fun v hv r hr => ownerWalkShape_route X hT hprobes typed hlabels hLC hshp TLr (vertexAt_mem _ hv) hr
      (routeOwner_tabJoined X hT hprobes typed hlabels hLC hshp TLr hmate hcur hstrand (vertexAt_mem _ hv) hr)
      (leavesUntwisted_recipeC TLr (routeEx X) (routeDecoWords X p) (routeTableSide X).NT
        ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) hmate r
        (routeOwner_tablesUntwisted X hT typed TLr hmate hcur hstrand (vertexAt_mem _ hv) hr)))
    hok (fun v hv k hk => portWordAt_length_terminal hF (port_mem_ribbons hF hv hk)) hσ hstrand hcur

end Route

end SymPlGH.Record.Direct
