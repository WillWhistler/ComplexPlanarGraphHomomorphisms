module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootRun

/-!
# The root data of the private entry at the inputs of the run (Lemma 14.37; Lemma 14.43)

At the closed record of every outcome of the run the data of the private entry at a tuple of the domain inside the gate
of the carried positions (`privZstarI`) have their root data (`privRoot_rec`): the data printed at the record with the
values read at the read-back tuple (`plusTupKitEntries_readBack`) have the fields of `privRoot_recD`
(`privTupRecFast_C`, …, read by `priv_field_rfl`), the programs of the oracle table print the evaluation program, the
prefix of the decorations and the copies (`privEvalWsP_run`, `privBaseKP_run`, `privCopyBaseKP_run`), and the values at
the read-back tuple are those at the public tuple (`valListP_readBack_outcome`). Read along the record of the outcome,
these are the root data at the inputs of the run (`privRoot_run`, through `privRootI_of_record`).
-/

@[expose] public section






noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Paper.Section14RecordKit SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation SymPlGH.Record SymPlGH.Core SymPlGH.Bridge
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Record.Direct.CoreProg (WPB)
open scoped BigOperators
open SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
  (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
      (plusGateFam X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))),
    ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt (plusLo X (routeTyping X)
    (kitExtra X (routeBlocks X) (routeBanks X)))
    ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
      (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
        (plusIslandTableI X (routeBlocks X) (routeBanks X))).letterOf x).val)
  (NT : NodeTables (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature)
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X}

open SymPlGH.Evaluation.Odd.Record.EvenProg (TDBase tdBaseBits)

set_option quotPrecheck false
set_option hygiene false

/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
/-- The keys of the kit. -/
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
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
/-- The code of the lists by the labels. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
/-- The private variables of the public variables at the record kit of the route. -/
local notation "𝐯𝐏" => privVarKP X (routeBlocks X) (routeBanks X) (concreteCataloguePrograms X) (recordKit X Cp.tagPeriod)
  (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
/-- The sources of the variables of the evaluation expression of a record. -/
local notation "𝐬𝐫𝐜𝐬" => (siteFrom (𝐐).X (Record.tws (𝐂𝐚) (𝐫𝐤) r) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms)))
    (Record.plusD (𝐂𝐚) (𝐫𝐤) r)
    (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (Record.runStarts (𝐂𝐚) (𝐫𝐤) r) r).2).1
/-- The evaluation programs of the route kit. -/
local notation "𝐄𝐏" => kitEvalPrograms X 𝐁 𝐕 (concreteCataloguePrograms X)
/-- The decoders of the route kit. -/
local notation "𝐝𝐙" => kitDecZP X 𝐁 𝐕 (concreteCataloguePrograms X)
/-- The decoder labels of the route kit. -/
local notation "𝐝𝐋" => kitDecLP X 𝐁
/-- The closure labels of the route kit. -/
local notation "𝐜𝐥𝐏" => kitCloseLabelP X 𝐁 𝐕
/-- The strip labels of the route. -/
local notation "𝐬𝐥𝐏" => routeStripLP (routeTable X 𝐑) (routeTable X 𝐑).islandLabel
/-- The private variables of the public variables of a record. -/
local notation "𝐯𝐨" => fun v => (𝐯𝐏).run (v, r)




/-- The printer of the evaluation expression with the copies at the programs of the datum. -/
local notation "𝐞𝐝𝐂" => privExprDecoP (P := plusDataKit X 𝐁 𝐕)
  (privEvalCP (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 (datumLetterOfP X))
  (privExLabP (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 (datumLetterOfP X)
    (datumWlP X) 𝐯𝐏)
  (privPlusDecoP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X) (datumWlP X) 𝐯𝐏)
  (privIslWP (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙)
  (privEvalWsP (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 (datumWlP X))
  (privCoresKP (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 (datumLetterOfP X)
    (datumWlP X) 𝐬𝐥𝐏 (plusLeafFP X) (plusIslandC X 𝐁 𝐕 NT).K)
  (privCopyLabKP (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 (datumLetterOfP X)
    (datumWlP X) 𝐯𝐏 𝐬𝐥𝐏 (plusLeafFP X))
  (privStripsKP (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 (datumLetterOfP X)
    𝐬𝐥𝐏)

set_option maxRecDepth 20000 in
/-- The program of the domain of an entry at the record context. -/
local notation "𝐃𝐎𝐌𝐫" => plusDomP (routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐱)) 𝐗 letterP letter_run
  (fun a => (plusRD X 𝐑 𝐱).readerCount a) 𝐜𝐨𝐝𝐞
  (fun k ρ => (plusTDatum X 𝐑 𝐱).LiftNatural (plusTD_laws X 𝐑 𝐱)
    (routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusCore X 𝐑 𝐱)).dim
    (routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusCore X 𝐑 𝐱)).σ
    ((routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusCore X 𝐑 𝐱)).passage (plusTD_laws X 𝐑 𝐱))
    (routeMat (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (plusTwist X 𝐑 𝐱) ρ k) (privKitED X NT (Cp := Cp))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- **The root data of the private entry at the closed record of an outcome inside the gate** (Lemma 14.37): the data
printed at the record with the values read at the read-back tuple have the root data (`privRoot_recD`). -/
theorem privRoot_rec (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period)
    (finite : Cq.HasFiniteRawType) (a₀ : Fin (𝐐).R.letters) (dflt : Fin (textLabelCount (plusTDatum X 𝐑 𝐱))) :
    ∀ (x : Input D) {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
      (z : Fin (evalClosedPs X H x h).length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱)))
      (hd : (𝐃𝐎𝐌𝐫).run (r, List.ofFn z) = true),
      (privZstarI X H a₀ dflt).run (x, List.ofFn z) = true →
      PrivRootKit X 𝐁 𝐕 (plusGateFam X 𝐑 𝐱) Γ k val hval recordData _ _ (privKitED X NT (Cp := Cp)) letterP letter_run
        (privKitIslP X Γ k val hval NT) (privKitTabOP X Γ k val hval NT) (privKitIslandTokP X) (privKitCloseL X)
        (privKitLocalL X) (privKitS₀ X) (privKitKT X NT) (privKitCw X Γ k val hval NT) (privKitEw X Γ k val hval NT)
        (privKitBaseP X Γ k val hval letterP letter_run NT (Cp := Cp)) r (E := evalClosedE X H x h) z
        (privTupRecFast X Γ k val hval letterP letter_run NT H x r root h Cq finite z hd) := by
  intro x r root h z hd hzs
  obtain ⟨hinv, hp, hcl⟩ := outcome_record_facts X H x h
  have hof := outcome_facts 𝐂𝐚 𝐫𝐤 hinv hp hcl
  have hf : r.faces ≠ [] := by rw [hcl.2.2.2]; exact List.cons_ne_nil _ _
  have hdec := detachedDecs_outcome_evalDecs H x h
  have hK := recordKit_detached_src_false X Cp.tagPeriod
  have hsP := evalRoot_outcome X Cp.tagPeriod hinv hp hcl
  have hl : (𝐂𝐚).WordsListed r.program := plusCatalogue_wordsListed X 𝐁 𝐕 r.program
  have hold : (𝐂𝐚).OldWords r.program := kit_oldWords X 𝐁 𝐕 r.program
  have hflat : (𝐂𝐚).flat r.program = flatD (routeBlocks X).wl r.program := rfl
  have hinP := Record.exprLegs_inProgram 𝐫𝐤 r hof.1
  have hZ := kit_decZReads X 𝐁 𝐕 (concreteCataloguePrograms X) 𝐫𝐤 r
  have hR : ∀ i t w, r.exprs.getD i (.cup 0) = .detached t w →
      IslandReads (Cat := 𝐂𝐚) (Ev := 𝐄) (K := 𝐫𝐤) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 r.program t w := by
    intro i t w he
    have hi : r.exprs[i]? = some (.detached t w) := by
      rcases Nat.lt_or_ge i r.exprs.length with h | h
      · rw [List.getD_eq_getElem _ _ h] at he
        rw [List.getElem?_eq_getElem h, he]
      · rw [List.getD_eq_default _ _ h] at he
        cases he
    refine kit_islandReads X 𝐁 𝐕 (concreteCataloguePrograms X) 𝐫𝐤 hK r.program t w (hof.2.1 _ (List.mem_of_getElem? hi)) ?_
    intro m hm
    exact hdec i t w _ hi (by unfold evalDetached; rw [hm])
  have hsl : ∀ l, 𝐬𝐥𝐏.run l = coreStripL 𝐤 l := routeStripLP_run (routeTable X 𝐑) (routeTable X 𝐑).islandLabel
  have hdl : ∀ l, (plusLeafFP X).run l = coreLeafL 𝐤 l := plusLeafFP_run X
  have hwin : LeafWindows (Cat := 𝐂𝐚) (Ev := 𝐄) (K := 𝐫𝐤) (coreStripL 𝐤) (coreLeafL 𝐤) (plusIslandC X 𝐁 𝐕 NT).K r :=
    kit_hleafWin X 𝐁 𝐕 NT 𝐫𝐤 r hof.2.1 hold hinP hdec (Record.fwdOut 𝐂𝐚 𝐫𝐤 r) (Record.runStarts 𝐂𝐚 𝐫𝐤 r) _
      ⟨[], (List.append_nil _).symm⟩
  have hv : ∀ v, (𝐯𝐏).run (v, r) = (fun v => (𝐯𝐏).run (v, r)) v := fun _ => rfl
  have hlof := datumLetterOfP_run X
  have hfl := datumWlP_run X
  have hwsP : (((privEvalWsP (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙
      (datumWlP X)).comp (projectFirst recordData (listBitEncoding (finBitEncoding (textLabelCount
        (plusTDatum X 𝐑 𝐱)))))).run (r, List.ofFn z) = Record.evalProgram 𝐂𝐚 𝐄 𝐫𝐤 r) := by
    rw [Program.comp_run, projectFirst_run]
    exact privEvalWsP_run (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 (datumWlP X)
      (routeBlocks X).wl hfl r hflat hZ
  have hed : (𝐞𝐝𝐂).run r =
      ((Record.evalWith 𝐂𝐚 𝐄 𝐫𝐤 (Record.runStarts 𝐂𝐚 𝐫𝐤 r) r).2,
        Record.privP0C 𝐂𝐚 𝐄 (routeBlocks X).wl 𝐫𝐤 (Record.runStarts 𝐂𝐚 𝐫𝐤 r) (coreStripL 𝐤) (coreLeafL 𝐤)
          (fun v => (𝐯𝐏).run (v, r)) r) :=
    privExprDecoP_run 𝐂𝐚 𝐄 (routeBlocks X).wl 𝐫𝐤 (Record.runStarts 𝐂𝐚 𝐫𝐤 r) _ _ _ (coreStripL 𝐤) (coreLeafL 𝐤) _ _ _ _ _
      _ r
      (privEvalCP_run (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 (datumLetterOfP X)
        hlof r hinv hf hsP hZ hR)
      (privPlusDecoP_run (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
        (datumWlP X) 𝐯𝐏 (routeBlocks X).wl hlof hfl r hinv hf hl hold hof.2.1 hof.2.2.1 hflat _ hv)
      (privIslWP_run (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 r hZ)
      (privEvalWsP_run (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 (datumWlP X)
        (routeBlocks X).wl hfl r hflat hZ)
      (fun e _ => privExLabP_run (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏
        (datumLetterOfP X) (datumWlP X) 𝐯𝐏 (routeBlocks X).wl hlof hfl r hinv hf hl hold hof.2.1 hof.2.2.1 hflat hsP
        hZ hR _ hv e)
      (privCoresKP_run (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏
        (datumLetterOfP X) (datumWlP X) 𝐬𝐥𝐏 (plusLeafFP X) (plusIslandC X 𝐁 𝐕 NT).K (routeBlocks X).wl hlof hfl r
        hinv hf hflat hsP hZ hR (coreStripL 𝐤) (coreLeafL 𝐤) hsl hdl hwin)
      (fun cw _ k' _ => privCopyLabKP_run (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 𝐝𝐋
        𝐜𝐥𝐏 (datumLetterOfP X) (datumWlP X) 𝐯𝐏 𝐬𝐥𝐏 (plusLeafFP X) (routeBlocks X).wl hlof hfl r hinv hf hl hold
        hof.2.1 hof.2.2.1 hflat hsP hZ hR _ hv (coreStripL 𝐤) (coreLeafL 𝐤) hsl hdl cw.1 k')
      (privStripsKP_run (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏
        (datumLetterOfP X) (datumWlP X) 𝐬𝐥𝐏 (routeBlocks X).wl hlof hfl r hinv hf hl hold hof.2.1 hof.2.2.1 hflat hsP
        hZ hR (coreStripL 𝐤) hsl)
  have hins : (inputsInsP 𝐞𝐝𝐂 (plusTrLabel X 𝐑) (d := textLabelCount (plusTDatum X 𝐑 𝐱))).run (r, List.ofFn z) =
      inTurns (eraseDecorated (Record.privP0C 𝐂𝐚 𝐄 (routeBlocks X).wl 𝐫𝐤 (Record.runStarts 𝐂𝐚 𝐫𝐤 r) (coreStripL 𝐤)
        (coreLeafL 𝐤) (fun v => (𝐯𝐏).run (v, r)) r)) (plusTrLabel X 𝐑)
        (Record.privP0C 𝐂𝐚 𝐄 (routeBlocks X).wl 𝐫𝐤 (Record.runStarts 𝐂𝐚 𝐫𝐤 r) (coreStripL 𝐤) (coreLeafL 𝐤)
          (fun v => (𝐯𝐏).run (v, r)) r).length (Record.evalWith 𝐂𝐚 𝐄 𝐫𝐤 (Record.runStarts 𝐂𝐚 𝐫𝐤 r) r).2 := by
    rw [inputsInsP_run, hed]
  exact privRoot_recD X Γ k val hval letterP letter_run NT H x h _
    (privBaseKP (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 (datumLetterOfP X) (datumWlP X)
      𝐯𝐏)
    (privCopyBaseKP (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 (datumLetterOfP X)
      (datumWlP X) 𝐯𝐏 𝐬𝐥𝐏 (plusLeafFP X) (plusIslandC X 𝐁 𝐕 NT).K)
    (privPlusDecoLenRBP X Cp) (privDecoValsRBP X Cp) (privCopyValRBP X letterP letter_run NT Cp) (privMembersRBP X Cp)
    z dflt a₀ hzs hwsP
    (privBaseKP_run (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 (datumLetterOfP X)
      (datumWlP X) 𝐯𝐏 (routeBlocks X).wl hlof hfl r hinv hf hl hold hof.2.1 hof.2.2.1 hflat hZ _ hv (List.ofFn z))
    (fun off => privCopyBaseKP_run (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏
      (datumLetterOfP X) (datumWlP X) 𝐯𝐏 𝐬𝐥𝐏 (plusLeafFP X) (plusIslandC X 𝐁 𝐕 NT).K (routeBlocks X).wl hlof hfl r
      hinv hf hl hold hof.2.1 hof.2.2.1 hflat hsP hZ hR _ hv (coreStripL 𝐤) (coreLeafL 𝐤) hsl hdl hwin (List.ofFn z)
      off)
    hd _ (by priv_field_rfl) (by priv_field_rfl) (by priv_field_rfl) (by priv_field_rfl) (by priv_field_rfl)
    (by priv_field_rfl) (by priv_field_rfl) (fun _ _ => by priv_field_rfl) (by priv_field_rfl)
    (fun yP w hyl hF => valListP_readBack_outcome X letterP letter_run NT Cp H x h dflt yP w hyl hF _ (fun _ => rfl))
    (by priv_tup_unfold (privTupRecFast X Γ k val hval letterP letter_run NT H x r root h Cq finite z hd)
        exact fun _ _ _ _ h => h)
    (by priv_tup_unfold (privTupRecFast X Γ k val hval letterP letter_run NT H x r root h Cq finite z hd)
        exact fun _ _ _ _ _ h => h)
    _ hins (by priv_field_rfl)

/-- **The root data of the private entry at the inputs of the run** (Lemma 14.37, the field `root` of
`privEntryOpenI`): at every tuple of the domain of an input inside the gate of the carried positions (`privZstarI`)
the data at the tuple have their root data, from those at the record of the outcome (`privRootI_of_record`,
`privRoot_rec`). -/
theorem privRoot_run (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period)
    (finite : Cq.HasFiniteRawType) (a₀ : Fin (𝐐).R.letters) (dflt : Fin (textLabelCount (plusTDatum X 𝐑 𝐱))) :
    PrivRootOpen X Γ k val hval letterP letter_run NT H Cq finite (privZstarI X H a₀ dflt) :=
  privRootI_of_record X Γ k val hval letterP letter_run NT H Cq finite (privZstarI X H a₀ dflt)
    (privRoot_rec X Γ k val hval letterP letter_run NT H Cq finite a₀ dflt)

end SymPlGH.Paper.Section14Record
