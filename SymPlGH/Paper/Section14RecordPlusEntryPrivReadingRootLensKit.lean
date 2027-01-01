module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingRootLens
public import SymPlGH.Paper.Section14RecordPlusEntryDetachedKit
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitRest
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitReads
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitDec
public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksKit

/-!
# The detached trees at the kit and the lengths of the sites at the root (Section 14.10; proof of Lemma 14.23)

At the kit of the route, every covered detached node of a record and its evaluation are related entries
(`kit_entryGood_detached`): the rest of the tree matches the rest of the island core (`kit_islandRest_match`), so that
`entryGood_detached_kit` applies. The comparison of `D⁺` with its evaluation expression (`lenGood_plusWith_kit`) and of
`D⁺` with readers on the added legs (`lenGood_plusWith_addStarts_kit`) then have sites of the right lengths at the root,
with the island sites with the bank start at the forced coupons of the kit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation
open scoped BigOperators

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐑𝐋" => routeLifted (plusTD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
set_option hygiene false in
local notation "𝐭𝐛𝐥" => plusEvalTableT X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
  (kitIslandTable X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐀" => (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).regAlgebra
  (plusTD_laws X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
set_option hygiene false in
local notation "𝐏" => (routeLifted (plusTD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)).passage
  (plusTD_laws X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
set_option hygiene false in
local notation "𝐌" => routeMat (plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) 𝐟 𝐜
set_option hygiene false in
local notation "𝚷" => twistedResolution (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (plusTwist X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))

variable (Θ : Equiv.Perm (ClassVariant D DL DR C) → ∀ a, Fin (𝐐.readers a) →
    Matrix ((plusTDatum X 𝐑 𝐱).Reg × WordIdx (𝐑𝐋).dim [a]) ((plusTDatum X 𝐑 𝐱).Reg × WordIdx (𝐑𝐋).dim [a])
      (routeLetters X).K.K)

/-- **Every covered detached node of a record and its evaluation are related entries at the kit** (the hypothesis
`hdet` of `matchAt_plusWith_evalWith`, `hdetE` of `lenGood_plusWith`, at the starts of the runs). -/
theorem kit_entryGood_detached (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (K : RecordKit)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false) (r : Record) (hb : Backward r.program)
    (more : WordProgram) (hmore : Record.evalProgram 𝐂 𝐄 K r = 𝐂.plusProgram r.program ++ more)
    (starts : ℕ → ℕ → ℕ → Bool) (hS : StartsAux 𝐂 K r starts) :
    ∀ (env : ℕ → Option (CExpr 𝐐.R.signature)) (i : ℕ) (t : RTree) (w : ℕ),
      r.exprs.getD i (.cup 0) = .detached t w → 𝐂.NodeCovered r.program K (.detached t w) →
      (∀ c, 𝐂.nodePlus r.program (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) starts) K
        (r.exprLegs K) env i (.detached t w) = some c → 𝐂.PB r.program c) →
      OptRel (EntryGood 𝐂 r (· = plusTrLabel X 𝐑) (islandSitesB (kitForced X 𝐁 𝐕)
          (𝐐.code (1 : (plusTDatum X 𝐑 𝐱).Perms))) 𝐀 (𝐑𝐋).dim (𝐑𝐋).σ 𝐏 𝐌 𝚷 Θ 𝐭𝐛𝐥 more)
        (𝐂.nodePlus r.program (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) starts) K
          (r.exprLegs K) env i (.detached t w))
        (evalIsland 𝐂 𝐄 K (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) starts) r i t w) :=
  fun env i t w hi hcov hpb => entryGood_detached_kit X K hK r hb more hmore starts
    (fun i _ _ o hi ha => hS i 0 o ha (by unfold Record.bwdOut; rw [fwdNode_detached_zero r hi, Bool.false_and]))
    Θ readers_complete (kit_islandRest_match X Θ readers_complete K r hb more hmore starts hS) env i t w hi hcov hpb

/-- **The comparison of `D⁺` with its evaluation expression has sites of the right lengths at the root at the kit**
(the first clause of the variable invariant at the root), when the roots exist and `D⁺` expands. -/
theorem lenGood_plusWith_kit (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (K : RecordKit)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false) (r : Record) (hb : Backward r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered 𝐂 K)
    (hc : ((𝐂.plusFrom r.program (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) (Record.runStarts 𝐂 K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom 𝐂 𝐄 K (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) (Record.runStarts 𝐂 K r)) r (r.exprLegs K)
      0 [] r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars 𝐐.X (Record.tws 𝐂 K r) (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).2).isSome) :
    LenGood 𝐐.X (Record.tws 𝐂 K r) (SpecL (· = plusTrLabel X 𝐑))
      (chainOrIsland (islandSitesB (kitForced X 𝐁 𝐕) (𝐐.code (1 : (plusTDatum X 𝐑 𝐱).Perms))))
      (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).2 (Record.evalWith 𝐂 𝐄 K (Record.runStarts 𝐂 K r) r).2 := by
  obtain ⟨more, hmore⟩ := evalProgram_eq_append 𝐂 𝐄 K r
  exact lenGood_plusWith 𝐂 𝐄 K r (· = plusTrLabel X 𝐑)
    (islandSitesB (kitForced X 𝐁 𝐕) (𝐐.code (1 : (plusTDatum X 𝐑 𝐱).Perms))) 𝐀 (𝐑𝐋).dim (𝐑𝐋).σ 𝐏 𝐌 𝚷 Θ 𝐭𝐛𝐥
    more (Record.runStarts 𝐂 K r) hwt hcov (kit_entryGood_detached X Θ readers_complete K hK r hb more hmore
      (Record.runStarts 𝐂 K r) (startsAux_runStarts 𝐂 K r))
    hc hc' hE

/-- **The comparison of `D⁺` with readers on the added legs with the evaluation expression has sites of the right
lengths at the root at the kit** (the hypothesis `hA₀` of `siteA_fixed_plusWith`, at the starts of the runs), when the
roots exist and `D⁺` expands. -/
theorem lenGood_plusWith_addStarts_kit (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (K : RecordKit)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false) (r : Record) (hb : Backward r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered 𝐂 K)
    (hc : ((𝐂.plusFrom r.program (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) (Record.runStarts 𝐂 K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom 𝐂 𝐄 K (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) (Record.runStarts 𝐂 K r)) r (r.exprLegs K)
      0 [] r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars 𝐐.X (Record.tws 𝐂 K r) (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).2).isSome) :
    LenGood 𝐐.X (Record.tws 𝐂 K r) (SpecL (· = plusTrLabel X 𝐑))
      (chainOrIsland (islandSitesB (kitForced X 𝐁 𝐕) (𝐐.code (1 : (plusTDatum X 𝐑 𝐱).Perms))))
      (Record.plusWith 𝐂 (Record.addStarts 𝐂 K r (Record.runStarts 𝐂 K r)) K r).2
      (Record.evalWith 𝐂 𝐄 K (Record.runStarts 𝐂 K r) r).2 := by
  obtain ⟨more, hmore⟩ := evalProgram_eq_append 𝐂 𝐄 K r
  have hS := startsAux_addStarts 𝐂 K r (startsAux_runStarts 𝐂 K r)
  refine lenGood_plusWith_addStarts 𝐂 𝐄 K r (· = plusTrLabel X 𝐑) 𝐀 (𝐑𝐋).dim (𝐑𝐋).σ 𝐏 𝐌 𝚷 Θ 𝐭𝐛𝐥 more
    (Record.runStarts 𝐂 K r) (kitForced X 𝐁 𝐕) (𝐐.code (1 : (plusTDatum X 𝐑 𝐱).Perms)) hwt hcov
    (kit_entryGood_detached X Θ readers_complete K hK r hb more hmore
      (Record.runStarts 𝐂 K r) (startsAux_runStarts 𝐂 K r)) hK ?_ ?_ ?_ ?_ ?_ hc hc' hE
  · rintro ⟨b, mb⟩ k hm h
    simp only at hm
    subst hm
    exact kitForced_inclusion X 𝐁 𝐕 _ b h
  · rintro s k (h | h | h)
    · exact kitForced_eqOne X 𝐁 𝐕 s h
    · exact kitForced_eqDup X 𝐁 𝐕 s h
    · exact kitForced_eqTwo X 𝐁 𝐕 s h
  · exact kit_readout_not_forced X 𝐁 𝐕
  · exact plusCatalogue_readoutWire_ne_colours X 𝐁 𝐕
  · intro env i t w incl rest r₁ tcl core hi hnode heval
    have hev := evalNode_addStarts 𝐂 𝐄 K r (Record.runStarts 𝐂 K r) (r.exprLegs K) i (fun _ => none)
    rw [hi] at hev
    simp only [evalNode] at hev
    rw [hev] at heval
    have hmem : r.exprs.getD i (.cup 0) ∈ r.exprs := by
      rcases Nat.lt_or_ge i r.exprs.length with hl | hl
      · rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl
      · rw [List.getD_eq_default _ _ hl] at hi; cases hi
    have hcovN : 𝐂.NodeCovered r.program K (.detached t w) := by rw [← hi]; exact hcov _ hmem
    exact kit_readsAligned_detached X K r hb _ hS env i t w incl rest r₁ tcl core hi hcovN hnode heval

end Kit

end SymPlGH.Paper.Section14Record
