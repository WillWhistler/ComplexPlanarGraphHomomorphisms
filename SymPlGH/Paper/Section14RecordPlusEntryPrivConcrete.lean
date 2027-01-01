module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivValuesReadBackPrograms
public import SymPlGH.Paper.Section14RecordPlusEntryPrivConcreteContext

/-!
# The private entry of `D⁺` at the inputs of the run (Lemma 14.37; Lemma 14.43)

At the matrix of the datum the data of a private entry at a tuple are given at the closed record of every outcome of
the run (`plusTupKitEntries_readBack`); their parameters do not depend on the outcome (`priv_kit_arg%`, `privKitED`,
`privKitBaseP`, …). Read along the record of the outcome (`privRecP`), they are data of the private entry on the
inputs: the expression of an input with its decorated program is that of its record when the run has an outcome, and
the reader of one letter otherwise, which never expands to a closed expression (`privEDI`, `privCI_none`,
`privCI_some`). The data at a tuple of the domain of an input are those of its record (`privTupI`). With the gate of the
carried positions, the vanishing off the gate (`PrivOffZOpen`) and the root data inside it (`PrivRootOpen`), this is
the private entry at the inputs (`privEntryOpenI`) and its data on the ledger (`privEntryLedgerDataI`).
-/

@[expose] public section

namespace SymPlGH.Record.Direct

open Lean Elab Meta in
/-- `priv_kit_arg% n F`: for a family `F` of premises whose type unfolds to `RouteEntryTupleOpenA`, the `n`-th
argument of `PrivTupKit` at the data of the premises, when it does not depend on the binders of `F`; with `n = 99`,
the data of the premises as a function of the binders of `F`, of type `PrivTupKit`. -/
elab "priv_kit_arg% " n:num t:term:max : term => do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  lambdaTelescope e fun xs body => do
    let mut ty ← whnfCore body
    while !ty.getAppFn.isConstOf ``RouteEntryTupleOpenA do
      match ty with
      | .letE _ _ v b _ => ty := (b.instantiate1 v).headBeta
      | .mdata _ b => ty := b
      | _ =>
        let some ty' ← unfoldDefinition? ty | throwError "priv_kit_arg%: the type is not `RouteEntryTupleOpenA`"
        ty := ty'.headBeta
    let .const _ us := ty.getAppFn | throwError "priv_kit_arg%: not a constant application"
    withLocalDeclD `O ty fun o => do
      let dataTy ← inferType (mkAppN (mkConst ``RouteEntryTupleOpenA.data us) (ty.getAppArgs.push o))
      let pk ← mkConstWithFreshMVarLevels ``SymPlGH.Paper.Section14Record.PrivTupKit
      let (mvs, _, _) ← forallMetaTelescopeReducing (← inferType pk)
      unless ← isDefEq (mkAppN pk mvs) dataTy do throwError "priv_kit_arg%: the data is not `PrivTupKit`"
      if n.getNat == 99 then
        let unit := mkConst ``PUnit.unit [.succ (.succ .zero)]
        let d := mkAppN (mkConst ``RouteEntryTupleOpenA.data us) (ty.getAppArgs.push unit)
        let tgt ← instantiateMVars (mkAppN pk mvs)
        let tgt := tgt.replaceFVar o unit
        if tgt.hasExprMVar then throwError "priv_kit_arg%: undetermined arguments"
        let d ← mkExpectedTypeHint d tgt
        return ← mkLambdaFVars xs d
      let a ← instantiateMVars mvs[n.getNat]!
      if a.hasAnyFVar (fun f => xs.any (·.fvarId! == f)) then
        throwError "priv_kit_arg%: the argument depends on the binders"
      if a.hasExprMVar then throwError "priv_kit_arg%: the argument is not determined"
      return a

open Lean Elab Meta in
/-- `priv_kit_param% p F`: for a family `F` of premises whose type unfolds to `RouteEntryTupleOpenA`, its argument
named `p`, as a function of the binders of `F`. -/
elab "priv_kit_param% " p:ident t:term:max : term => do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let cty ← inferType (← mkConstWithFreshMVarLevels ``RouteEntryTupleOpenA)
  let idx ← forallTelescope cty fun bs _ => do
    let mut i := 0
    for b in bs do
      if (← b.fvarId!.getUserName) == p.getId then return i
      i := i + 1
    throwError "priv_kit_param%: no argument {p.getId}"
  lambdaTelescope e fun xs body => do
    let mut ty ← whnfCore body
    while !ty.getAppFn.isConstOf ``RouteEntryTupleOpenA do
      match ty with
      | .letE _ _ v b _ => ty := (b.instantiate1 v).headBeta
      | .mdata _ b => ty := b
      | _ =>
        let some ty' ← unfoldDefinition? ty | throwError "priv_kit_param%: the type is not `RouteEntryTupleOpenA`"
        ty := ty'.headBeta
    let some a := ty.getAppArgs[idx]? | throwError "priv_kit_param%: too few arguments"
    mkLambdaFVars xs a

end SymPlGH.Record.Direct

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
/-- The values read by the oracle of the private expression, as a program at the programs of the datum. -/
local notation "𝐋𝐯𝐏" => privValuesKP (concreteCataloguePrograms X) (kitEvalPrograms X 𝐁 𝐕 (concreteCataloguePrograms X))
  (datumKitPrograms X Cp.tagPeriod) (kitDecZP X 𝐁 𝐕 (concreteCataloguePrograms X)) (kitDecLP X 𝐁)
  (kitCloseLabelP X 𝐁 𝐕) (datumLetterOfP X) (datumLetterOfP_run X) (datumWlP X) 𝐯𝐏
  (routeStripLP (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) (plusLeafFP X) (plusIslandC X 𝐁 𝐕 NT).K 𝐗 (concTL X)
  (concHτ X) 𝐜𝐨𝐝𝐞 letterP letter_run


/-- The premises of the data of a private entry at a tuple at an outcome. -/
local notation "𝐏𝐑𝐄" => fun (H : Section14ConcreteParts X Cp W) (x : Input D) (r : Record) (root : ℕ)
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (Cq : FramedCyclicPresentation D period) (finite : Cq.HasFiniteRawType)
    (z : Fin (evalClosedPs X H x h).length → Fin _) (hd : _) =>
    plusTupKitEntries_readBack X Γ k val hval letterP letter_run NT Cp H x h Cq finite z hd

/-- The word program of the record context of the data. -/
abbrev privKitWs := priv_kit_arg% 27 𝐏𝐑𝐄
/-- The expression of the record context of the data. -/
abbrev privKitC := priv_kit_arg% 28 𝐏𝐑𝐄
/-- The expression with its decorated program of the record context of the data. -/
abbrev privKitED := priv_kit_arg% 29 𝐏𝐑𝐄
/-- The island collision of the data. -/
abbrev privKitIslP := priv_kit_arg% 32 𝐏𝐑𝐄
/-- The tables of the data. -/
abbrev privKitTabOP := priv_kit_arg% 33 𝐏𝐑𝐄
/-- The island test of the data. -/
abbrev privKitIslandTokP := priv_kit_arg% 34 𝐏𝐑𝐄
/-- The closures of the data. -/
abbrev privKitCloseL := priv_kit_arg% 35 𝐏𝐑𝐄
/-- The local coupons of the data. -/
abbrev privKitLocalL := priv_kit_arg% 36 𝐏𝐑𝐄
/-- The default slot of the data. -/
abbrev privKitS₀ := priv_kit_arg% 37 𝐏𝐑𝐄
/-- The key bound of the data. -/
abbrev privKitKT := priv_kit_arg% 38 𝐏𝐑𝐄
/-- The weight bound of the data. -/
abbrev privKitCw := priv_kit_arg% 39 𝐏𝐑𝐄
/-- The exponent bound of the data. -/
abbrev privKitEw := priv_kit_arg% 40 𝐏𝐑𝐄
/-- The base program of the record context of the data. -/
abbrev privKitBaseP := priv_kit_arg% 41 𝐏𝐑𝐄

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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The record context of the data prints the evaluation expression with its decorated program with the input
references** at the closed record of every outcome of the run. -/
theorem privKitED_run (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    (privKitED X NT (Cp := Cp)).run r =
      ((Record.evalWith 𝐂𝐚 𝐄 𝐫𝐤 (Record.runStarts 𝐂𝐚 𝐫𝐤 r) r).2,
        Record.privP0I 𝐂𝐚 𝐄 (routeBlocks X).wl 𝐫𝐤 (Record.runStarts 𝐂𝐚 𝐫𝐤 r) (coreStripL 𝐤) (coreLeafL 𝐤) 𝐯𝐨 r) := by
  obtain ⟨hinv, hp, hcl⟩ := outcome_record_facts X H x h
  have hof := outcome_facts 𝐂𝐚 𝐫𝐤 hinv hp hcl
  have hf : r.faces ≠ [] := by rw [hcl.2.2.2]; exact List.cons_ne_nil _ _
  have hdec := detachedDecs_outcome_evalDecs H x h
  have hK := recordKit_detached_src_false X Cp.tagPeriod
  have hsP := evalRoot_outcome X Cp.tagPeriod hinv hp hcl
  have hwt : r.WellTyped 𝐫𝐤 := hinv.typed
  have hl : (𝐂𝐚).WordsListed r.program := plusCatalogue_wordsListed X 𝐁 𝐕 r.program
  have hold : (𝐂𝐚).OldWords r.program := kit_oldWords X 𝐁 𝐕 r.program
  have hflat : (𝐂𝐚).flat r.program = flatD (routeBlocks X).wl r.program := rfl
  have hinP := Record.exprLegs_inProgram 𝐫𝐤 r hwt
  have hcov := hof.2.1
  have hroot := hof.2.2.1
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
    refine kit_islandReads X 𝐁 𝐕 (concreteCataloguePrograms X) 𝐫𝐤 hK r.program t w (hcov _ (List.mem_of_getElem? hi)) ?_
    intro m hm
    exact hdec i t w _ hi (by unfold evalDetached; rw [hm])
  have hsl : ∀ l, 𝐬𝐥𝐏.run l = coreStripL 𝐤 l := routeStripLP_run (routeTable X 𝐑) (routeTable X 𝐑).islandLabel
  have hdl : ∀ l, (plusLeafFP X).run l = coreLeafL 𝐤 l := plusLeafFP_run X
  have hwin : LeafWindows (Cat := 𝐂𝐚) (Ev := 𝐄) (K := 𝐫𝐤) (coreStripL 𝐤) (coreLeafL 𝐤) (plusIslandC X 𝐁 𝐕 NT).K r :=
    kit_hleafWin X 𝐁 𝐕 NT 𝐫𝐤 r hcov hold hinP hdec (Record.fwdOut 𝐂𝐚 𝐫𝐤 r) (Record.runStarts 𝐂𝐚 𝐫𝐤 r) _
      ⟨[], (List.append_nil _).symm⟩
  have hv : ∀ v, (𝐯𝐏).run (v, r) = (fun v => (𝐯𝐏).run (v, r)) v := fun _ => rfl
  have hlof := datumLetterOfP_run X
  have hfl := datumWlP_run X
  exact privExprDecoInP_run 𝐂𝐚 𝐄 (routeBlocks X).wl 𝐫𝐤 (Record.runStarts 𝐂𝐚 𝐫𝐤 r) 𝐯𝐨 _ _ _ _ _ _ _ _ _ _
    (coreStripL 𝐤) (coreLeafL 𝐤) r
    (privEvalCP_run (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 (datumLetterOfP X)
      hlof r hinv hf hsP hZ hR)
    (privPlusDecoP_run (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X) (datumWlP X)
      𝐯𝐏 (routeBlocks X).wl hlof hfl r hinv hf hl hold hcov hroot hflat _ hv)
    (privIslWP_run (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 r hZ)
    (privEvalWsP_run (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 (datumWlP X)
      (routeBlocks X).wl hfl r hflat hZ)
    (fun e _ => privExLabP_run (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏
      (datumLetterOfP X) (datumWlP X) 𝐯𝐏 (routeBlocks X).wl hlof hfl r hinv hf hl hold hcov hroot hflat hsP hZ hR _
      hv e)
    (privCoresKP_run (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 (datumLetterOfP X)
      (datumWlP X) 𝐬𝐥𝐏 (plusLeafFP X) (plusIslandC X 𝐁 𝐕 NT).K (routeBlocks X).wl hlof hfl r hinv hf hflat hsP hZ hR
      (coreStripL 𝐤) (coreLeafL 𝐤) hsl hdl hwin)
    (fun cw _ k' _ => privCopyLabKP_run (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏
      (datumLetterOfP X) (datumWlP X) 𝐯𝐏 𝐬𝐥𝐏 (plusLeafFP X) (routeBlocks X).wl hlof hfl r hinv hf hl hold hcov hroot
      hflat hsP hZ hR _ hv (coreStripL 𝐤) (coreLeafL 𝐤) hsl hdl cw.1 k')
    (privStripsKP_run (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 (datumLetterOfP X)
      (datumWlP X) 𝐬𝐥𝐏 (routeBlocks X).wl hlof hfl r hinv hf hl hold hcov hroot hflat hsP hZ hR (coreStripL 𝐤) hsl)
    (fun e _ => privIn0KP_run (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏
      (datumLetterOfP X) (datumWlP X) 𝐯𝐏 (routeBlocks X).wl hlof hfl r hinv hf hl hold hcov hroot hflat hsP hZ hR _
      hv e)
    (fun e _ a b h => privInYKP_run (concreteCataloguePrograms X) 𝐄𝐏 (datumKitPrograms X Cp.tagPeriod) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏
      (datumLetterOfP X) (datumWlP X) 𝐯𝐏 𝐬𝐥𝐏 (plusLeafFP X) (plusIslandC X 𝐁 𝐕 NT).K (routeBlocks X).wl hlof hfl r
      hinv hf hl hold hcov hroot hflat hsP hZ hR _ hv (coreStripL 𝐤) (coreLeafL 𝐤) hsl hdl hwin e a b h)

/-- The blank record. -/
def privBlankRecord : Record := ⟨⟨0, [], [], [], [], []⟩, [], [], [], [], [], [], 0⟩

/-- **The outcome of the run as a program.** -/
def privOutP (H : Section14ConcreteParts X Cp W) : Program (Input D) (Option (Record × ℕ)) (InputBits D)
    (optionBitEncoding (prodBitEncoding recordData natBitEncoding)) :=
  Classical.choose H.concrete.pieces.run_spec.2.2.2.2.1

theorem privOutP_run (H : Section14ConcreteParts X Cp W) (x : Input D) :
    (privOutP X H).run x = (H.concrete.pieces.run x).outcome :=
  Classical.choose_spec H.concrete.pieces.run_spec.2.2.2.2.1 x

/-- **The record of the outcome of the run as a program**, the blank record without an outcome. -/
def privRecP (H : Section14ConcreteParts X Cp W) : Program (Input D) Record (InputBits D) recordData :=
  (projectFirst recordData natBitEncoding).comp
    ((optionGetD (prodBitEncoding recordData natBitEncoding) (privBlankRecord, 0)).comp (privOutP X H))

theorem privRecP_run (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) : (privRecP X H).run x = r := by
  simp [privRecP, Program.comp_run, optionGetD_run, privOutP_run, h, projectFirst_run]

/-- The letter read at an input without an outcome. -/
def privNoneLetter : Fin (plusRD X 𝐑 𝐱).letters := plusLo X 𝐑 𝐱 (0, false)

/-- **The expression of an input with its decorated program**: that of the record of its outcome, and the reader of
one letter without an outcome. -/
def privEDI (H : Section14ConcreteParts X Cp W) :
    Program (Input D) (CExpr (plusRD X 𝐑 𝐱).signature × DecoProgram) (InputBits D)
      (prodBitEncoding compressBits decoProgramBits) :=
  CompileProg.optCase (privOutP X H) (privBlankRecord, 0)
    ((privKitED X NT (Cp := Cp)).comp ((projectFirst recordData natBitEncoding).comp
      (projectFirst (prodBitEncoding recordData natBitEncoding) (InputBits D))))
    (constant (InputBits D) (prodBitEncoding compressBits decoProgramBits) (CExpr.read (privNoneLetter X), []))

theorem privEDI_run_some (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    (privEDI X NT H).run x = (privKitED X NT (Cp := Cp)).run r := by
  unfold privEDI
  erw [CompileProg.optCase_run, privOutP_run, h]
  simp only [Program.comp_run, projectFirst_run]
  rfl

theorem privEDI_run_none (H : Section14ConcreteParts X Cp W) {x : Input D}
    (h : (H.concrete.pieces.run x).outcome = none) :
    (privEDI X NT H).run x = (CExpr.read (privNoneLetter X), []) := by
  unfold privEDI
  erw [CompileProg.optCase_run, privOutP_run, h]
  rfl

/-- The word program of an input. -/
def privWsI (H : Section14ConcreteParts X Cp W) (x : Input D) : WordProgram := eraseDecorated ((privEDI X NT H).run x).2

/-- The expression of an input. -/
def privCI (H : Section14ConcreteParts X Cp W) (x : Input D) : CExpr (plusRD X 𝐑 𝐱).signature :=
  ((privEDI X NT H).run x).1

/-- The base program of the walk at an input: that of the record of its outcome. -/
def privBaseI (H : Section14ConcreteParts X Cp W) :=
  privPullBase (baseP := privKitBaseP X Γ k val hval letterP letter_run NT (Cp := Cp)) (privRecP X H)

/-- An input without an outcome has no closed expansion. -/
theorem privCI_none (H : Section14ConcreteParts X Cp W) {x : Input D}
    (h : (H.concrete.pieces.run x).outcome = none) {E : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ} :
    CExpr.expandVars 𝐗 (privWsI X NT H x) (privCI X NT H x) ≠ some (⟨[], [], E⟩, ps) := by
  intro hE
  rw [privCI, privEDI_run_none X NT H h] at hE
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq] at hE
  exact List.cons_ne_nil _ _ hE.1.1

/-- The closed expansion of the expression of an input with an outcome is the closed expansion of the evaluation
expression of its record. -/
theorem privCI_some (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    CExpr.expandVars 𝐗 (privWsI X NT H x) (privCI X NT H x) =
      some (⟨[], [], evalClosedE X H x h⟩, evalClosedPs X H x h) := by
  obtain ⟨hinv, hp, hcl⟩ := outcome_record_facts X H x h
  obtain ⟨hwt, hcov, -⟩ := outcome_facts 𝐂𝐚 𝐫𝐤 hinv hp hcl
  rw [privWsI, privCI, privEDI_run_some X NT H h]
  exact (rec_hexpP0 X 𝐁 𝐕 recordData (privKitED X NT (Cp := Cp)) (routeBlocks X).wl 𝐫𝐤 _ 𝐯𝐨 r rfl hwt hcov r
    (privKitED_run X NT H x h)).trans (evalClosed_spec X H x h)

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐱)
/-- The program of the domain of an entry at a program of the expression with its decorated program. -/
local notation "𝐃𝐎𝐌" ed => plusDomP (𝐓𝐋𝐔) 𝐗 letterP letter_run (fun a => (plusRD X 𝐑 𝐱).readerCount a) 𝐜𝐨𝐝𝐞
  (fun k ρ => (plusTDatum X 𝐑 𝐱).LiftNatural (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
    ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱))
    (routeMat (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (plusTwist X 𝐑 𝐱) ρ k) ed

/-- **The data of the private entry at a tuple of the domain at the closed record of an outcome**
(`plusTupKitEntries_readBack`). -/
def privTupRecFast := priv_kit_arg% 99 𝐏𝐑𝐄

universe u in
/-- Data at every tuple of a length given at a tuple of an equal length. -/
def atOfFnLength {α : Type} {n m : ℕ} (Dm : List α → Prop) (Q : List α → Sort u)
    (f : ∀ w : Fin n → α, Dm (List.ofFn w) → Q (List.ofFn w)) (hn : n = m) (z : Fin m → α) (d : Dm (List.ofFn z)) :
    Q (List.ofFn z) := by
  subst hn
  exact f z d

set_option maxHeartbeats 4000000 in
/-- The data of the private entry at a tuple of the domain of an input with an outcome, at the coordinates of the
closed expansion of the evaluation expression of its record. -/
def privTupKnown (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period)
    (finite : Cq.HasFiniteRawType) (x : Input D) {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (z : Fin (evalClosedPs X H x h).length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱)))
    (hd : (𝐃𝐎𝐌 (privEDI X NT H)).run (x, List.ofFn z) = true) :
    PrivTupKit X 𝐁 𝐕 (plusGateFam X 𝐑 𝐱) Γ k val hval (InputBits D) (privWsI X NT H) (privCI X NT H)
      (privEDI X NT H) letterP letter_run (privKitIslP X Γ k val hval NT) (privKitTabOP X Γ k val hval NT)
      (privKitIslandTokP X) (privKitCloseL X) (privKitLocalL X) (privKitS₀ X) (privKitKT X NT)
      (privKitCw X Γ k val hval NT) (privKitEw X Γ k val hval NT) (privBaseI X Γ k val hval letterP letter_run NT H) x
      (List.ofFn z) :=
  have hed := privEDI_run_some X NT H h
  have hew := congrArg
    (fun p : CExpr (plusRD X 𝐑 𝐱).signature × DecoProgram => eraseDecorated p.2) hed
  have hec := congrArg (fun p : CExpr (plusRD X 𝐑 𝐱).signature × DecoProgram => p.1) hed
  PrivTupKit.pull (privTupRecFast X Γ k val hval letterP letter_run NT H x r root h Cq finite z
      ((plusDomP_congr (𝐓𝐋𝐔) 𝐗 letterP letter_run (fun a => (plusRD X 𝐑 𝐱).readerCount a) 𝐜𝐨𝐝𝐞
        (fun k ρ => (plusTDatum X 𝐑 𝐱).LiftNatural (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
          ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱))
          (routeMat (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
          (plusTwist X 𝐑 𝐱) ρ k) (privKitED X NT (Cp := Cp)) (privEDI X NT H) hed (List.ofFn z)).symm.trans hd))
    (privRecP X H) (privRecP_run X H h) hed hew hec

/-- **The data of the private entry at a tuple of the domain of an input with an outcome**: the data at the closed
record of the outcome (`plusTupKitEntries_readBack`), read along the record of the outcome. -/
def privTupAt (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period)
    (finite : Cq.HasFiniteRawType) (x : Input D) {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {E : OExpr (plusRD X 𝐑 𝐱).signature [] []}
    {ps : List ℕ} (hE : CExpr.expandVars 𝐗 (privWsI X NT H x) (privCI X NT H x) = some (⟨[], [], E⟩, ps))
    (z : Fin ps.length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱)))
    (hd : (𝐃𝐎𝐌 (privEDI X NT H)).run (x, List.ofFn z) = true) :
    PrivTupKit X 𝐁 𝐕 (plusGateFam X 𝐑 𝐱) Γ k val hval (InputBits D) (privWsI X NT H) (privCI X NT H)
      (privEDI X NT H) letterP letter_run (privKitIslP X Γ k val hval NT) (privKitTabOP X Γ k val hval NT)
      (privKitIslandTokP X) (privKitCloseL X) (privKitLocalL X) (privKitS₀ X) (privKitKT X NT)
      (privKitCw X Γ k val hval NT) (privKitEw X Γ k val hval NT) (privBaseI X Γ k val hval letterP letter_run NT H) x
      (List.ofFn z) :=
  atOfFnLength (fun ys => (𝐃𝐎𝐌 (privEDI X NT H)).run (x, ys) = true)
    (fun ys => PrivTupKit X 𝐁 𝐕 (plusGateFam X 𝐑 𝐱) Γ k val hval (InputBits D) (privWsI X NT H) (privCI X NT H)
      (privEDI X NT H) letterP letter_run (privKitIslP X Γ k val hval NT) (privKitTabOP X Γ k val hval NT)
      (privKitIslandTokP X) (privKitCloseL X) (privKitLocalL X) (privKitS₀ X) (privKitKT X NT)
      (privKitCw X Γ k val hval NT) (privKitEw X Γ k val hval NT) (privBaseI X Γ k val hval letterP letter_run NT H) x
      ys)
    (privTupKnown X Γ k val hval letterP letter_run NT H Cq finite x h)
    (congrArg List.length (congrArg Prod.snd (Option.some.inj ((privCI_some X NT H h).symm.trans hE)))) z hd


/-- **The data of the private entry at a tuple of the domain of an input**: at an input with an outcome the data of
its record (`privTupAt`); an input without an outcome has no closed expansion (`privCI_none`). -/
def privTupI (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period)
    (finite : Cq.HasFiniteRawType) (x : Input D) {E : OExpr (plusRD X 𝐑 𝐱).signature [] []}
    {ps : List ℕ} (hE : CExpr.expandVars 𝐗 (privWsI X NT H x) (privCI X NT H x) = some (⟨[], [], E⟩, ps))
    (z : Fin ps.length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱)))
    (hd : (𝐃𝐎𝐌 (privEDI X NT H)).run (x, List.ofFn z) = true) :
    PrivTupKit X 𝐁 𝐕 (plusGateFam X 𝐑 𝐱) Γ k val hval (InputBits D) (privWsI X NT H) (privCI X NT H)
      (privEDI X NT H) letterP letter_run (privKitIslP X Γ k val hval NT) (privKitTabOP X Γ k val hval NT)
      (privKitIslandTokP X) (privKitCloseL X) (privKitLocalL X) (privKitS₀ X) (privKitKT X NT)
      (privKitCw X Γ k val hval NT) (privKitEw X Γ k val hval NT) (privBaseI X Γ k val hval letterP letter_run NT H) x
      (List.ofFn z) :=
  match ho : (H.concrete.pieces.run x).outcome with
  | none => absurd hE (privCI_none X NT H ho)
  | some (_, _) => privTupAt X Γ k val hval letterP letter_run NT H Cq finite x ho hE z hd

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K

/-- **The vanishing off the gate of the private entry at the inputs** (the input of `offZ`): off the gate `zstarP` the
partial sum of the lifted terms of the private expression vanishes at every tuple of the domain. -/
def PrivOffZOpen (H : Section14ConcreteParts X Cp W)
    (zstarP : Program (Input D × List (Fin (textLabelCount (plusTDatum X 𝐑 𝐱)))) Bool
      (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (plusTDatum X 𝐑 𝐱))))) BB) :
    Prop :=
  ∀ (x : Input D) {E : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ},
    CExpr.expandVars 𝐗 (privWsI X NT H x) (privCI X NT H x) = some (⟨[], [], E⟩, ps) →
    ∀ z : Fin ps.length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱)),
      (𝐃𝐎𝐌 (privEDI X NT H)).run (x, List.ofFn z) = true → zstarP.run (x, List.ofFn z) = false →
        liftSum ((plusTDatum X 𝐑 𝐱).regAlgebra (plusTD_laws X 𝐑 𝐱)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
          ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜)
          (twistedResolution (plusTDatum X 𝐑 𝐱) (plusTwist X 𝐑 𝐱)) (fun a => (plusRD X 𝐑 𝐱).readerCount a)
          ((𝐓𝐋𝐔).liftedReader (fun a => (plusRD X 𝐑 𝐱).readerCount a)
            (fun l a => plusTD_readerCount_lifted X 𝐑 𝐱 𝐟 𝐜 (routePerm X) l a)) 𝐜𝐨𝐝𝐞
          (plusReaders_le X 𝐑 𝐱) 1 E ps (List.ofFn z) = 0

/-- **The root data of the private entry at the inputs** (the input of `root`): at every tuple of the domain passing
the gate `zstarP`, the root data of the data at the tuple. -/
def PrivRootOpen (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period)
    (finite : Cq.HasFiniteRawType)
    (zstarP : Program (Input D × List (Fin (textLabelCount (plusTDatum X 𝐑 𝐱)))) Bool
      (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (plusTDatum X 𝐑 𝐱))))) BB) :
    Prop :=
  ∀ (x : Input D) {E : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars 𝐗 (privWsI X NT H x) (privCI X NT H x) = some (⟨[], [], E⟩, ps))
    (z : Fin ps.length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱)))
    (hd : (𝐃𝐎𝐌 (privEDI X NT H)).run (x, List.ofFn z) = true), zstarP.run (x, List.ofFn z) = true →
      PrivRootKit X 𝐁 𝐕 (plusGateFam X 𝐑 𝐱) Γ k val hval (InputBits D) (privWsI X NT H) (privCI X NT H)
        (privEDI X NT H) letterP letter_run (privKitIslP X Γ k val hval NT) (privKitTabOP X Γ k val hval NT)
        (privKitIslandTokP X) (privKitCloseL X) (privKitLocalL X) (privKitS₀ X) (privKitKT X NT)
        (privKitCw X Γ k val hval NT) (privKitEw X Γ k val hval NT) (privBaseI X Γ k val hval letterP letter_run NT H)
        x (E := E) z (privTupI X Γ k val hval letterP letter_run NT H Cq finite x hE z hd)

set_option maxHeartbeats 4000000 in
/-- **The root data of the private entry at the inputs from the root data at the records of the outcomes**: at an
input with an outcome the data at a tuple are those of the record of the outcome read along `privRecP`
(`privTupI`), so root data at the record give root data at the input (`PrivRootKit.pull`); an input without an outcome
has no closed expansion (`privCI_none`). -/
theorem privRootI_of_record (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period)
    (finite : Cq.HasFiniteRawType)
    (zstarP : Program (Input D × List (Fin (textLabelCount (plusTDatum X 𝐑 𝐱)))) Bool
      (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (plusTDatum X 𝐑 𝐱))))) BB)
    (hR : ∀ (x : Input D) {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
      (z : Fin (evalClosedPs X H x h).length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱)))
      (hd : (𝐃𝐎𝐌 (privKitED X NT (Cp := Cp))).run (r, List.ofFn z) = true),
      zstarP.run (x, List.ofFn z) = true →
      PrivRootKit X 𝐁 𝐕 (plusGateFam X 𝐑 𝐱) Γ k val hval recordData _ _ (privKitED X NT (Cp := Cp)) letterP letter_run
        (privKitIslP X Γ k val hval NT) (privKitTabOP X Γ k val hval NT) (privKitIslandTokP X) (privKitCloseL X)
        (privKitLocalL X) (privKitS₀ X) (privKitKT X NT) (privKitCw X Γ k val hval NT) (privKitEw X Γ k val hval NT)
        (privKitBaseP X Γ k val hval letterP letter_run NT (Cp := Cp)) r (E := evalClosedE X H x h) z
        (privTupRecFast X Γ k val hval letterP letter_run NT H x r root h Cq finite z hd)) :
    ∀ (x : Input D) {E : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ}
      (hE : CExpr.expandVars 𝐗 (privWsI X NT H x) (privCI X NT H x) = some (⟨[], [], E⟩, ps))
      (z : Fin ps.length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱)))
      (hd : (𝐃𝐎𝐌 (privEDI X NT H)).run (x, List.ofFn z) = true), zstarP.run (x, List.ofFn z) = true →
        PrivRootKit X 𝐁 𝐕 (plusGateFam X 𝐑 𝐱) Γ k val hval (InputBits D) (privWsI X NT H) (privCI X NT H)
          (privEDI X NT H) letterP letter_run (privKitIslP X Γ k val hval NT) (privKitTabOP X Γ k val hval NT)
          (privKitIslandTokP X) (privKitCloseL X) (privKitLocalL X) (privKitS₀ X) (privKitKT X NT)
          (privKitCw X Γ k val hval NT) (privKitEw X Γ k val hval NT)
          (privBaseI X Γ k val hval letterP letter_run NT H) x (E := E) z
          (privTupI X Γ k val hval letterP letter_run NT H Cq finite x hE z hd) := by
  intro x E ps hE z hd hz
  unfold privTupI
  split
  · rename_i ho
    exact absurd hE (privCI_none X NT H ho)
  · rename_i r root ho
    have h2 := (privCI_some X NT H ho).symm.trans hE
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨hs, rfl⟩ := h2
    cases hs
    have hed := privEDI_run_some X NT H ho
    have hd' : (𝐃𝐎𝐌 (privKitED X NT (Cp := Cp))).run (r, List.ofFn z) = true :=
      (plusDomP_congr (𝐓𝐋𝐔) 𝐗 letterP letter_run (fun a => (plusRD X 𝐑 𝐱).readerCount a) 𝐜𝐨𝐝𝐞
        (fun k ρ => (plusTDatum X 𝐑 𝐱).LiftNatural (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
          ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱))
          (routeMat (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
          (plusTwist X 𝐑 𝐱) ρ k) (privKitED X NT (Cp := Cp)) (privEDI X NT H) hed (List.ofFn z)).symm.trans hd
    exact PrivRootKit.pull _ (privRecP X H) (privRecP_run X H ho) hed
      (congrArg (fun p : CExpr (plusRD X 𝐑 𝐱).signature × DecoProgram => eraseDecorated p.2) hed)
      (congrArg (fun p : CExpr (plusRD X 𝐑 𝐱).signature × DecoProgram => p.1) hed) (hR x ho z hd' hz)

/-- **The private entry at the inputs of the run** (Lemma 14.37, `PrivateEntryOpen` at the matrix of the datum): the
kit form `privateEntryOpenKit` at the input context, with the data at every tuple of the domain (`privTupI`), given
the gate of the carried positions, the vanishing off the gate and the root data inside it. -/
def privEntryOpenI (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period)
    (finite : Cq.HasFiniteRawType)
    (zstarP : Program (Input D × List (Fin (textLabelCount (plusTDatum X 𝐑 𝐱)))) Bool
      (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (plusTDatum X 𝐑 𝐱))))) BB)
    (hoff : PrivOffZOpen X letterP letter_run NT H zstarP)
    (hroot : PrivRootOpen X Γ k val hval letterP letter_run NT H Cq finite zstarP) :=
  privateEntryOpenKit X 𝐁 𝐕 (plusGateFam X 𝐑 𝐱) Γ k val hval (InputBits D) (privWsI X NT H) (privCI X NT H)
    (privEDI X NT H) letterP letter_run (privKitIslP X Γ k val hval NT) (privKitTabOP X Γ k val hval NT)
    (privKitIslandTokP X) (privKitCloseL X) (privKitLocalL X) (privKitS₀ X) (privKitKT X NT)
    (privKitCw X Γ k val hval NT) (privKitEw X Γ k val hval NT) (privBaseI X Γ k val hval letterP letter_run NT H)
    (fun x _ _ hE z hd => privTupI X Γ k val hval letterP letter_run NT H Cq finite x hE z hd) zstarP
    (fun x _ _ hE z hd hz => hoff x hE z hd hz) (fun x _ _ hE z hd hz => hroot x hE z hd hz)

/-- **The data of the private entry on the ledger at the inputs of the run** (Lemma 14.37): `PrivateEntryOpen.data`
at `privEntryOpenI`, the expression of an input with its decorated program having the expansion of the input. -/
def privEntryLedgerDataI (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period)
    (finite : Cq.HasFiniteRawType)
    (zstarP : Program (Input D × List (Fin (textLabelCount (plusTDatum X 𝐑 𝐱)))) Bool
      (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (plusTDatum X 𝐑 𝐱))))) BB)
    (hoff : PrivOffZOpen X letterP letter_run NT H zstarP)
    (hroot : PrivRootOpen X Γ k val hval letterP letter_run NT H Cq finite zstarP) :=
  (privEntryOpenI X Γ k val hval letterP letter_run NT H Cq finite zstarP hoff hroot).data (fun _ => rfl)
    (fun _ => rfl)

end SymPlGH.Paper.Section14Record
