module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanks
public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksKit
public import SymPlGH.Paper.Section14RecordPlusEntryKitForcedAdded
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitReads
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingRootFacts
public import SymPlGH.Paper.Section14RecordPlusEntryDetachedLegs

/-!
# The added readers stand at the legs read backwards at the closed records of the run (Section 14.10; Lemma 14.37)

At a closed record at the end of the run of Lemma 14.23, at the record kit and the starts of the runs, the added
position `j` of the sites of the comparison of `D⁺` with the evaluation expression is kept, in the comparison of `D⁺`
with readers on the legs read backwards, from the variable of the reader at the leaf of the leg `addedRank j` read
backwards (`kit_addedReaders_ranks`, `addedReaders_ranks` at the kit). The bank wire of a detached node is read at no
leg read backwards, so the island cores are the same at both choices of starts (`evalIsland_addStarts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

section Generic

variable {Q : PlusData} (Cat : PlusCatalogue Q) (Ev : EvalData (P := Q)) (K : RecordKit) (r : Record)

/-- **The legs of the inclusion of a detached node are read at no leg read backwards.** -/
theorem bwdOut_detached_zero {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w) (o : ℕ) :
    Record.bwdOut Cat K r i 0 o = false := by
  unfold Record.bwdOut Record.fwdNode
  rw [hi]
  have h : ((RTree.readoutLegs [] t 2).1.any fun jp => jp.1 == 0) = false := by
    rw [List.any_eq_false]
    intro jp hjp
    have := (le_of_mem_readoutLegs [] t 2).1 jp hjp
    simp only [beq_iff_eq]
    omega
  simp [h]

/-- **The island core of a detached node is the same with readers on the legs read backwards.** -/
theorem evalIsland_addStarts (starts : ℕ → ℕ → ℕ → Bool) {i : ℕ} {t : RTree} {w : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .detached t w) :
    evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) r i t w =
      evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w := by
  have h : (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) i 0 =
      (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) i 0 := by
    funext o a
    simp only [PlusCatalogue.stdLegS, PlusCatalogue.stdLeg, Record.addStarts, bwdOut_detached_zero Cat K r hi o,
      Bool.or_false]
  unfold evalIsland
  rw [h]

end Generic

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
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐊" => recordKit X r'
set_option hygiene false in
local notation "𝐒𝐭" => Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r
set_option hygiene false in
local notation "𝐀𝐒" => Record.addStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r
  (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r)
set_option hygiene false in
local notation "𝐬𝐫𝐜" => (siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X
  ((plusCatalogue X (routeBlocks X) (routeBanks X)).plusProgram r.program) L
  (islandSitesB (kitForced X (routeBlocks X) (routeBanks X)) c₁)
  (Record.plusWith (plusCatalogue X (routeBlocks X) (routeBanks X)) (𝐒𝐭) (𝐊) r).2
  (Record.evalWith (plusCatalogue X (routeBlocks X) (routeBanks X)) (𝐄) (𝐊) (𝐒𝐭) r).2).1

/-- **The added readers of the evaluation expression stand at the legs read backwards at a closed record of the run**
(Lemma 14.37), at the record kit and the starts of the runs: every added position `j` of the sites of the comparison
of `D⁺` with the evaluation expression is kept, in the comparison of `D⁺` with readers on the legs read backwards,
from the variable of the reader at the leaf of the leg of rank `addedRank j` read backwards, which is a leg read
backwards. -/
theorem kit_addedReaders_ranks (r' : ℕ) {r : Record} {root : ℕ} (hinv : RunInv (𝐊) r) (hp : PlusInv (𝐂) (𝐊) r)
    (hcl : r.IsClosed root) (L : ℕ → Prop) {d : ℕ} (c₁ : Fin d) :
    ∀ j, (𝐬𝐫𝐜)[j]? = some none →
      ∃ p, (siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X ((𝐂).plusProgram r.program) L
          (islandSitesB (kitForced X (routeBlocks X) (routeBanks X)) c₁) (Record.plusWith (𝐂) (𝐀𝐒) (𝐊) r).2
          (Record.evalWith (𝐂) (𝐄) (𝐊) (𝐒𝐭) r).2).1[j]? = some (some p) ∧
        ∃ hk : addedRank (𝐬𝐫𝐜) j < (Record.bwdLegs (𝐂) (𝐊) r).length,
          (((Record.bwdLegs (𝐂) (𝐊) r)[addedRank (𝐬𝐫𝐜) j].1, 1), p) ∈
            varLetters (Record.plusWith (𝐂) (𝐀𝐒) (𝐊) r).2 0 0 := by
  obtain ⟨hwt, hcov, hroot, hs0, ht0⟩ := outcome_facts (𝐂) (𝐊) hinv hp hcl
  have hl := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hold := kit_oldWords X (routeBlocks X) (routeBanks X) r.program
  obtain ⟨E, ps, hE⟩ := Record.plusWith_closes (𝐂) (𝐒𝐭) (𝐊) r hl hold hwt hcov hroot ⟨hs0, ht0⟩
  obtain ⟨Ep, psp, hEp⟩ := Record.plusWith_closes (𝐂) (𝐀𝐒) (𝐊) r hl hold hwt hcov hroot ⟨hs0, ht0⟩
  have hlen : ∀ (env : ℕ → Option (CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature)) (i : ℕ)
      (t : RTree) (w : ℕ) (incl rest r₁ tcl core : CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature),
      r.exprs.getD i (.cup 0) = .detached t w →
      (𝐂).nodePlus r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) (𝐊) r) (𝐀𝐒)) (𝐊)
        (r.exprLegs (𝐊)) env i (.detached t w) = some (.comp incl rest) →
      evalIsland (𝐂) (𝐄) (𝐊) ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) (𝐊) r) (𝐒𝐭)) r i t w =
        some (.tensor (.identity ((𝐂).emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))) →
      ReadsAlignedLen (kitForced X (routeBlocks X) (routeBanks X)) (wrapUnits rest) (decoderUnits core) := by
    intro env i t w incl rest r₁ tcl core hi hnode heval
    have hm : r.exprs[i]? = some (.detached t w) := by
      rcases Nat.lt_or_ge i r.exprs.length with h | h
      · rw [List.getD_eq_getElem _ _ h] at hi
        rw [List.getElem?_eq_getElem h, hi]
      · rw [List.getD_eq_default _ _ h] at hi
        cases hi
    rw [← evalIsland_addStarts (𝐂) (𝐄) (𝐊) r (𝐒𝐭) hi] at heval
    exact kit_readsAligned_detached X (𝐊) r hinv.backward (𝐀𝐒)
      (startsAux_addStarts (𝐂) (𝐊) r (startsAux_runStarts (𝐂) (𝐊) r)) env i t w incl rest r₁ tcl core hi
      (hcov _ (List.mem_of_getElem? hm)) hnode heval
  obtain ⟨-, -, -, hadd⟩ := addedReaders_ranks (𝐂) (𝐄) (𝐊) r (𝐒𝐭)
    (fun i j o h => runStarts_bwdOut (𝐂) (𝐊) r h) (kitForced X (routeBlocks X) (routeBanks X)) c₁ L
    (recordKit_detached_src_false X r') (kitForced_inclusion_letter X (routeBlocks X) (routeBanks X))
    (kitForced_eq X (routeBlocks X) (routeBanks X)) (kit_readout_not_forced X (routeBlocks X) (routeBanks X))
    (plusCatalogue_readoutWire_ne_colours X (routeBlocks X) (routeBanks X)) hlen
    (plusRoot_outcome X r' hinv hp hcl) (evalRoot_outcome X r' hinv hp hcl) hE hEp
  exact hadd

end Kit

end SymPlGH.Paper.Section14Record
