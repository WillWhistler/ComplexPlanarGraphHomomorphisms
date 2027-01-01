module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivValuesReadBack
public import SymPlGH.Paper.Section14RecordPlusEntryPrivValuesReadBackKept
public import SymPlGH.Paper.Section14RecordPlusEntryPrivValuesPrintedConcrete
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingNodeRefsKit

/-!
# The values read by the oracle of the private expression at the walk tuple (Section 14.10; Lemma 14.43)

At the kit the sites of the comparison of `D⁺` with its evaluation keep all the variables of `D⁺`
(`kit_keepsAll_siteFrom`): every variable of `D⁺` has a private copy or a forced label. The forced labels are a program
on the record (`privForcedKP`, `privForcedKP_run`). So at an outcome of the run the public tuple `yP` with the forced
labels is read back from the private tuple `fillTuple dflt srcs yP w` (`readBack_route`), and the program
`privValuesReadBackKP`, which reads the values of `privValuesKP` at the read-back tuple, prints at the private tuple
the values `Record.privValues` at the public tuple (`privValuesReadBackKP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-! ## All the variables of `D⁺` at the kit -/

section Keeps

set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)

/-- **The sites of the comparison of `D⁺` with its evaluation keep all the variables of `D⁺` at the kit**: every
variable of `D⁺` has a private copy or a forced label. -/
theorem kit_keepsAll_siteFrom {d : ℕ} (c₁ : Fin d) (K : RecordKit)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (hb : Backward r.program) (Lt : ℕ → Prop) (hcov : r.Covered (𝐂) K)
    (hc : (((𝐂).plusFrom r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom (𝐂) 𝐄 K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) r
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars 𝐐.X ((𝐂).plusProgram r.program) (Record.plusD (𝐂) K r)).isSome) :
    KeepsAll (Record.plusD (𝐂) K r)
      (siteFrom 𝐐.X ((𝐂).plusProgram r.program) Lt (islandSitesB (kitForced X 𝐁 𝐕) c₁)
        (Record.plusD (𝐂) K r) (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2) := by
  have hmemi : ∀ i t w, r.exprs.getD i (.cup 0) = .detached t w → (𝐂).NodeCovered r.program K (.detached t w) := by
    intro i t w hi
    have hlt : i < r.exprs.length := by
      by_contra h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
      cases hi
    refine hcov _ ?_
    rw [← hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  exact keptAll_siteFrom (𝐂) 𝐄 K r (kitForced X 𝐁 𝐕) c₁ 𝐐.X ((𝐂).plusProgram r.program) Lt hK
    (fun m k hm h => kitForced_inclusion_letter X 𝐁 𝐕 m k hm h)
    (fun s k h => by
      rcases h with h | h | h
      · exact kitForced_eqOne X 𝐁 𝐕 s h
      · exact kitForced_eqDup X 𝐁 𝐕 s h
      · exact kitForced_eqTwo X 𝐁 𝐕 s h)
    (fun s k kk h => kit_readout_not_forced X 𝐁 𝐕 s k kk h)
    (fun s k => plusCatalogue_readoutWire_ne_colours X 𝐁 𝐕 s k)
    (fun env i t w incl rest r₁ tcl core hi hnode heval =>
      kit_readsAligned_detached X K r hb (Record.runStarts (𝐂) K r) (startsAux_runStarts (𝐂) K r) env i t w incl rest
        r₁ tcl core hi (hmemi i t w hi) hnode heval)
    hc hc' hE

end Keeps

/-! ## The forced labels, printed -/

section Forced

variable (B : KitBlocks X) (V : KitBanks B) (CP : (plusCatalogue X B V).Programs) (K : RecordKit)
  (KP : K.PlusPrograms) (lofP : Program Letter ℕ PB NB)

/-- **The forced labels of the sites of the comparison of `D⁺` with its evaluation** at the island sites of the
forced coupons of the kit, as a program on the record. -/
abbrev privForcedKP : Program Record (List (Option (Fin (plusDataKit X B V).labels))) recordData
    (listBitEncoding (optionBitEncoding (finBitEncoding (plusDataKit X B V).labels))) :=
  rForcedP (d := (plusDataKit X B V).labels) CP (kitLegP X B V CP K KP lofP)
    (detSiteTP CP KP (kitLegP X B V CP K KP lofP) (K.arity + 1) (kitForcedP X B V)
      ((plusDataKit X B V).code (1 : (plusTDatum X (routeTyping X) (kitExtra X B V)).Perms))
      (islandTP CP (kitEvalPrograms X B V CP) KP (kitDecZP X B V CP) (kitDecLP X B) (kitCloseLabelP X B V)
        (kitLegP X B V CP K KP lofP))) (K.arity + 1) KP

/-- **The program prints the forced labels of the sites of the comparison** at a record of the run with a face, a
covered content of the plane and an evaluation expression at the root. -/
theorem privForcedKP_run (CPr : (plusCatalogue X (routeBlocks X) (routeBanks X)).Programs) (Kr : RecordKit)
    (KPr : Kr.PlusPrograms) (lofPr : Program Letter ℕ PB NB)
    (hlof : ∀ a, lofPr.run a = ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf a).val)
    (r : Record) (hinv : RunInv Kr r) (hf : r.faces ≠ [])
    (hcov : r.Covered (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr)
    (hroot : r.rootNode < r.exprs.length)
    (hK : ∀ t ws w m, (Kr.detached t ws w).src = [m] → m.2 = false)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached (plusCatalogue X (routeBlocks X) (routeBanks X)) (kitEvalData X (routeBlocks X) (routeBanks X)) Kr
        r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ (routeBlocks X).decs sg.1)
    (hsP : ((evalFrom (plusCatalogue X (routeBlocks X) (routeBanks X)) (kitEvalData X (routeBlocks X) (routeBanks X))
        Kr ((plusCatalogue X (routeBlocks X) (routeBanks X)).stdLegS r.program
          (Record.fwdOut (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)
          (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)) r
        (r.exprLegs Kr) 0 [] r.exprs).getD r.rootNode none).isSome) :
    (privForcedKP X (routeBlocks X) (routeBanks X) CPr Kr KPr lofPr).run r =
      (siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X
        (Record.tws (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)
        (fun l : ℕ => l = plusTrLabel X (routeTyping X))
        (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
          ((plusDataKit X (routeBlocks X) (routeBanks X)).code
            (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms)))
        (Record.plusD (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)
        (Record.evalWith (plusCatalogue X (routeBlocks X) (routeBanks X)) (kitEvalData X (routeBlocks X) (routeBanks X))
          Kr (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r) r).2).2 := by
  have hroot' := kit_plus_root X Kr r (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)
    hinv.typed hcov hroot
  have hp := siteFrom_root (plusCatalogue X (routeBlocks X) (routeBanks X))
    (kitEvalData X (routeBlocks X) (routeBanks X)) Kr
    ((plusCatalogue X (routeBlocks X) (routeBanks X)).stdLegS r.program
      (Record.fwdOut (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)
      (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((plusDataKit X (routeBlocks X) (routeBanks X)).code
        (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms)))
    (plusDataKit X (routeBlocks X) (routeBanks X)).X
    (Record.tws (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)
    (fun l : ℕ => l = plusTrLabel X (routeTyping X)) r (r.exprLegs Kr) hroot'.1
    (evalFrom_root_of_isSome (plusCatalogue X (routeBlocks X) (routeBanks X))
      (kitEvalData X (routeBlocks X) (routeBanks X)) Kr r _ hsP) hroot'.2
  exact (rSites_printed CPr (kitEvalPrograms X (routeBlocks X) (routeBanks X) CPr) KPr
    (kitDecZP X (routeBlocks X) (routeBanks X) CPr) (kitDecLP X (routeBlocks X))
    (kitCloseLabelP X (routeBlocks X) (routeBanks X)) (kitLegP X (routeBlocks X) (routeBanks X) CPr Kr KPr lofPr)
    (kitForcedP X (routeBlocks X) (routeBanks X)) _ (kitForced X (routeBlocks X) (routeBanks X))
    (fun n => decide (n ∈ (kitForcedList X (routeBlocks X) (routeBanks X)).map Fin.val))
    (kitForced_val X (routeBlocks X) (routeBanks X)) (kitForcedP_run X (routeBlocks X) (routeBanks X))
    (fun r => (plusCatalogue X (routeBlocks X) (routeBanks X)).stdLegS r.program
      (Record.fwdOut (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)
      (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr r)) r hinv
    (below_rootNode_nodup r hinv hf)
    (fun i j o a => legDP_run (plusCatalogue X (routeBlocks X) (routeBanks X)) Kr CPr KPr lofPr Kr.arity hlof r i j o a
      hinv.fixedArity)
    (kit_decZReads X (routeBlocks X) (routeBanks X) CPr Kr r)
    (kit_islandReads_nodes X CPr Kr r hcov hK hdec) hp).2

end Forced

/-! ## The values at the walk tuple -/

section Route

variable (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt (plusLo X (routeTyping X)
    (kitExtra X (routeBlocks X) (routeBanks X)))
    ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
      (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
        (plusIslandTableI X (routeBlocks X) (routeBanks X))).letterOf x).val)
  (NT : NodeTables (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature)
  {period' : ℕ} (Cp : FramedCyclicPresentation D period') {W : RouteWireSystem X}

set_option quotPrecheck false
set_option hygiene false

/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
/-- The blocks of the route. -/
local notation "𝐁" => routeBlocks X
/-- The banks of the route. -/
local notation "𝐕" => routeBanks X
/-- The catalogue of the route kit. -/
local notation "𝐂𝐚" => plusCatalogue X (routeBlocks X) (routeBanks X)
/-- The data of the route kit. -/
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
/-- The evaluation data of the route kit. -/
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
/-- The record kit of the route. -/
local notation "𝐫𝐤" => recordKit X Cp.tagPeriod
/-- The core kinds of the island labels of the route. -/
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
/-- The private expansion. -/
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
      (plusIslandTableI X (routeBlocks X) (routeBanks X))
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
/-- The code of the lists by the labels. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
/-- The private variables of the public variables at the record kit of the route. -/
local notation "𝐯𝐏" => privVarKP X (routeBlocks X) (routeBanks X) (concreteCataloguePrograms X) (recordKit X Cp.tagPeriod)
  (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
/-- The forced labels of the sites at the record kit of the route. -/
local notation "𝐟𝐏" => privForcedKP X (routeBlocks X) (routeBanks X) (concreteCataloguePrograms X)
  (recordKit X Cp.tagPeriod) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
/-- The sites of the comparison of `D⁺` with its evaluation at a record. -/
local notation "𝐬𝐢𝐭𝐞𝐬" => siteFrom (𝐐).X (Record.tws (𝐂𝐚) (𝐫𝐤) r) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms)))
    (Record.plusD (𝐂𝐚) (𝐫𝐤) r)
    (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (Record.runStarts (𝐂𝐚) (𝐫𝐤) r) r).2
/-- The values read by the oracle of the private expression, as a program at the programs of the datum. -/
local notation "𝐋𝐯𝐏" => privValuesKP (concreteCataloguePrograms X) (kitEvalPrograms X 𝐁 𝐕 (concreteCataloguePrograms X))
  (datumKitPrograms X Cp.tagPeriod) (kitDecZP X 𝐁 𝐕 (concreteCataloguePrograms X)) (kitDecLP X 𝐁)
  (kitCloseLabelP X 𝐁 𝐕) (datumLetterOfP X) (datumLetterOfP_run X) (datumWlP X) 𝐯𝐏
  (routeStripLP (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) (plusLeafFP X) (plusIslandC X 𝐁 𝐕 NT).K 𝐗 (concTL X)
  (concHτ X) 𝐜𝐨𝐝𝐞 letterP letter_run

/-- **The values read by the oracle of the private expression at the public tuple read back from a private tuple**,
as a program on the record with the private tuple: `privValuesKP` at the read-back tuple (`readBackAtP`, at the private
copies `privVarKP` and the forced labels `privForcedKP` of the record kit of the route). -/
abbrev privValuesReadBackKP (d₀ : Fin 𝐝) :=
  readBackAtP 𝐯𝐏 𝐟𝐏 d₀ 𝐋𝐯𝐏

set_option maxHeartbeats 4000000 in
/-- **The public tuple is read back from the private tuple at an outcome of the run**: every variable of `D⁺` has a
private copy or a forced label, so the read-back of the converted tuple `fillTuple dflt srcs yP w` of a public tuple
`yP` with one value per variable of `D⁺` and the forced labels is `yP`. -/
theorem readBack_route (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) (d₀ dflt : Fin 𝐝) (yP w : List (Fin 𝐝))
    (hyl : yP.length = nVars (Record.plusD (𝐂𝐚) (𝐫𝐤) r)) (hForced : ForcedOK (𝐬𝐢𝐭𝐞𝐬).2 yP) :
    readBack d₀ (Record.privVarOf (𝐬𝐢𝐭𝐞𝐬).1) (𝐬𝐢𝐭𝐞𝐬).2 (fillTuple dflt (𝐬𝐢𝐭𝐞𝐬).1 yP w) = yP := by
  obtain ⟨hinv, hp, hcl⟩ := outcome_record_facts X H x h
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hp hcl
  have hK := recordKit_detached_src_false X Cp.tagPeriod
  have hsQ := plusRoot_outcome X Cp.tagPeriod hinv hp hcl
  have hsP := evalRoot_outcome X Cp.tagPeriod hinv hp hcl
  have hE := (kit_plus_root X (𝐫𝐤) r (Record.runStarts (𝐂𝐚) (𝐫𝐤) r) hwt hcov hroot).2
  have hA : KeepsAll (Record.plusD (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐢𝐭𝐞𝐬) :=
    kit_keepsAll_siteFrom X ((𝐐).code (1 : (plusTDatum X (routeTyping X) (kitExtra X 𝐁 𝐕)).Perms)) (𝐫𝐤) hK r
      hinv.backward (fun l : ℕ => l = plusTrLabel X (routeTyping X)) hcov hsQ hsP hE
  refine readBack_fillTuple d₀ dflt _ _ yP w ?_ ?_ hForced
  · exact hA.1.1.trans hyl.symm
  · intro v hv
    exact hA.kept_or_forced (by rw [← hyl]; exact hv)

set_option maxHeartbeats 4000000 in
/-- **The program prints at the private tuple the values read by the oracle of the private expression at the public
tuple** (Lemma 14.43): at an outcome of the run, at the converted tuple `fillTuple dflt srcs yP w` of a public tuple
`yP` with one value per variable of `D⁺` and the forced labels, `privValuesReadBackKP` prints `Record.privValues` at
`yP`, its private variables the copies at the sources of the sites of the comparison of `D⁺` with its evaluation. -/
theorem privValuesReadBackKP_run (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) (d₀ dflt : Fin 𝐝) (yP w : List (Fin 𝐝))
    (hyl : yP.length = nVars (Record.plusD (𝐂𝐚) (𝐫𝐤) r)) (hForced : ForcedOK (𝐬𝐢𝐭𝐞𝐬).2 yP) :
    (privValuesReadBackKP X letterP letter_run NT Cp d₀).run (r, fillTuple dflt (𝐬𝐢𝐭𝐞𝐬).1 yP w) =
      Record.privValues (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (Record.runStarts (𝐂𝐚) (𝐫𝐤) r) (𝐗) (coreStripL 𝐤)
        (coreLeafL 𝐤) (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 (Record.privVarOf (𝐬𝐢𝐭𝐞𝐬).1) r yP := by
  obtain ⟨hinv, hp, hcl⟩ := outcome_record_facts X H x h
  have hof := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hp hcl
  have hf : r.faces ≠ [] := by rw [hcl.2.2.2]; exact List.cons_ne_nil _ _
  have hdec := detachedDecs_outcome_evalDecs H x h
  have hK := recordKit_detached_src_false X Cp.tagPeriod
  have hsP := evalRoot_outcome X Cp.tagPeriod hinv hp hcl
  refine (readBackAtP_run _ _ d₀ _ r
    (fun v => privVarKP_run X (concreteCataloguePrograms X) (𝐫𝐤) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
      (datumLetterOfP_run X) r hinv hf hof.2.1 hof.2.2.1 hK hdec hsP v)
    (privForcedKP_run X (concreteCataloguePrograms X) (𝐫𝐤) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
      (datumLetterOfP_run X) r hinv hf hof.2.1 hof.2.2.1 hK hdec hsP) _).trans ?_
  exact (congrArg (fun y => (𝐋𝐯𝐏).run (r, y)) (readBack_route X Cp H x h d₀ dflt yP w hyl hForced)).trans
    (privValues_outcome X letterP letter_run NT H x h yP)

end Route

end SymPlGH.Paper.Section14Record
