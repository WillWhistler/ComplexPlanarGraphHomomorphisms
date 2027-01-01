module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivConcrete
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootAssembly
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootIn
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootStrands
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootKeepsKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsForced
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkConds
public import SymPlGH.Even.Direct.Route.RouteCapInputs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootInAppend
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootInputsKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivLeafNodesKit
public import SymPlGH.Paper.Section14RecordPlusEvalKitPortsBelow
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupEntriesConcrete
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupRecordKit

/-!
# The inputs of the walk of the private entry at the closed record of an outcome (Lemmas 14.34, 14.37 and 14.43)

At the closed record of an outcome of the run, data of the private entry at a tuple whose expression and decorated
program are those printed at the record, whose condition at the blocks is `privQb` at their turn and input oracles and
whose condition of the outputs is the one of the walk at the typed datum have the inputs of their walk at the oracle
words (`privRootInputs_recD`): the inputs of the transports are carried into them over the program of the evaluation
expression (`privRoot_hinp`), the compatibility and the carried inputs hold over the decorated program, which extends
that program (`rec_hws`, `strandCompatibleCL_append`, `flowInputsL_append`), and `TDEntryTupleDataA.rootIn` applies:
the tables flow at the lifts (`privTableFlow`), the read caps off the rails read slots or close the empty word and, as
the transports, have the typed letters of their input words (`capTurns_or_nil_of_off`, `capOracle_letters`,
`trOracle_letters`). For data given by premises, `priv_tup_field_eq%` and `priv_tup_unfold` read their fields through
the constructor.
-/

@[expose] public section

namespace SymPlGH.Record.Direct

open Lean Elab Meta in
/-- `priv_tup_field_eq% f t`: for a term `t` whose value unfolds to an application of `TDEntryTupleDataA.mk`, the
equation of its field `f` with the argument of that application, proved through the primitive projection of the
constructor. -/
elab "priv_tup_field_eq% " f:ident t:term:max : term => do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let mut s := e
  let mut found := false
  for _ in [0:64] do
    let s' ← whnfCore s
    if s'.getAppFn.isConstOf ``SymPlGH.Record.Direct.TDEntryTupleDataA.mk then
      s := s'
      found := true
      break
    let some s'' ← unfoldDefinition? s' | throwError "priv_tup_field_eq%: no constructor"
    s := s''.headBeta
  unless found do throwError "priv_tup_field_eq%: no constructor"
  let env ← getEnv
  let some info := getStructureInfo? env ``SymPlGH.Record.Direct.TDEntryTupleDataA
    | throwError "priv_tup_field_eq%: not a structure"
  let some idx := info.fieldNames.idxOf? f.getId | throwError "priv_tup_field_eq%: no field {f.getId}"
  let ind ← getConstInfoInduct ``SymPlGH.Record.Direct.TDEntryTupleDataA
  let v := s.getAppArgs[ind.numParams + idx]!
  let lhs ← Term.elabTerm (← `(($t).$f:ident)) none
  let lhs ← instantiateMVars lhs
  let ty ← inferType lhs
  let u ← getLevel ty
  let st ← inferType e
  let ust ← getLevel st
  let lam := Expr.lam `d st (Expr.proj ``SymPlGH.Record.Direct.TDEntryTupleDataA idx (.bvar 0)) .default
  let h1 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [ust]) st e) (mkApp3 (mkConst ``Eq [ust]) st e s)
  let pf := mkApp6 (mkConst ``congrArg [ust, u]) st ty e s lam h1
  mkExpectedTypeHint pf (mkApp3 (mkConst ``Eq [u]) ty lhs v)

open Lean Elab Meta Tactic in
/-- `priv_tup_unfold t`: for a term `t` whose value unfolds to an application of `TDEntryTupleDataA.mk`, replaces in
the goal every field of `t` by the argument of that application. -/
elab "priv_tup_unfold " t:term:max : tactic => withMainContext do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let mut s := e
  let mut found := false
  for _ in [0:64] do
    let s' ← whnfCore s
    if s'.getAppFn.isConstOf ``SymPlGH.Record.Direct.TDEntryTupleDataA.mk then
      s := s'
      found := true
      break
    let some s'' ← unfoldDefinition? s' | throwError "priv_tup_unfold: no constructor"
    s := s''.headBeta
  unless found do throwError "priv_tup_unfold: no constructor"
  let env ← getEnv
  let some info := getStructureInfo? env ``SymPlGH.Record.Direct.TDEntryTupleDataA
    | throwError "priv_tup_unfold: not a structure"
  let ind ← getConstInfoInduct ``SymPlGH.Record.Direct.TDEntryTupleDataA
  let np := ind.numParams
  let args := s.getAppArgs
  let fns := info.fieldNames.mapIdx fun i f => (``SymPlGH.Record.Direct.TDEntryTupleDataA ++ f, i)
  let rep : Lean.Expr → Lean.Expr := fun x => (Lean.Expr.replace (fun y =>
    match y.getAppFn with
    | .const n _ =>
      match fns.find? (·.1 == n) with
      | some (_, i) =>
        let ys := y.getAppArgs
        if ys.size ≥ np + 1 && ys[np]! == e then some (mkAppN args[np + i]! (ys.extract (np + 1) ys.size)) else none
      | none => none
    | _ => none) x)
  let g ← getMainGoal
  let g ← g.replaceTargetDefEq (← Core.betaReduce (rep (← instantiateMVars (← g.getType))))
  replaceMainGoal [g]

end SymPlGH.Record.Direct

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐱" => concExtra X
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
set_option hygiene false in
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
set_option hygiene false in
local notation "𝐂𝐚" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐫𝐤" => recordKit X Cp.tagPeriod
set_option hygiene false in
local notation "𝐬𝐭" => Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X Cp.tagPeriod) r
set_option hygiene false in
local notation "𝐞𝐯" => (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).2
set_option hygiene false in
local notation "𝐰𝐬" => Record.tws (𝐂𝐚) (𝐫𝐤) r
set_option hygiene false in
local notation "𝐰𝐬𝐩" => (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).1
set_option hygiene false in
local notation "𝐃𝐩" => Record.plusD (𝐂𝐚) (𝐫𝐤) r
set_option hygiene false in
local notation "𝐒𝐒" => Record.SpecSite (𝐂𝐚) ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) (𝐫𝐤) (𝐄) r
set_option hygiene false in
local notation "𝐬𝐫𝐜𝐬" => (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).1
set_option hygiene false in
local notation "𝐬𝐫𝐜𝐬𝐅" => (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).2
set_option hygiene false in
local notation "𝐲𝐩" => fillTuple dflt (𝐬𝐫𝐜𝐬) yP w
set_option hygiene false in
local notation "𝐭𝐮𝐫𝐧𝐬" => renameMembers (· + Record.publicM (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)
  (Record.plusTurnsR (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)
set_option hygiene false in
local notation "𝐏𝐩" => Record.plusP0R (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r
set_option hygiene false in
local notation "𝐍𝐩" => Record.publicN (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r
set_option hygiene false in
local notation "𝐥𝐞𝐚𝐟𝐏" => Record.publicLeaf (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (concTL X) (concHτ X)
  (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) r yP
set_option hygiene false in
local notation "𝐏𝐪" => Record.privP0I (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
  (Record.privVarOf (𝐬𝐫𝐜𝐬)) r
set_option hygiene false in
local notation "𝐕𝐪" => Record.privValues (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (𝐗) (coreStripL (𝐤)) (coreLeafL (𝐤))
  (concTL X) (concHτ X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r yP
set_option hygiene false in
local notation "𝐥𝐞𝐚𝐟𝐐" => leafOfList (concHτ X).act (concHτ X).mul (𝐕𝐪)
set_option hygiene false in
local notation "𝐭𝐮𝐫𝐧𝐬𝐪" => renameMembers (· + (𝐏𝐪).length)
  (privTurns (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) (routeRail X) (𝐂𝐚).transLabel (coreStripL (𝐤)) (coreLeafL (𝐤))
    (Record.privCopyBase (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
      (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
    (privDecoPrefix (Record.privPlusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
      (Record.privIsl (𝐂𝐚) (𝐄) (𝐫𝐤) r)).length (𝐞𝐯))
set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) (𝐰𝐬𝐩)
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐰𝐬𝐩)
set_option hygiene false in
local notation "𝐥𝐢𝐟𝐭𝐬𝐪" => routeSlotLifts (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X)) (concTL X)
  (eraseDecorated (𝐏𝐪)) (𝐞𝐯)
set_option hygiene false in
local notation "𝐝𝐚𝐭𝐚" => turnDataL (concTL X) (𝐗).letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬𝐪) (𝐥𝐢𝐟𝐭𝐬𝐪) (𝐏𝐪) (𝐞𝐯) 0

set_option hygiene false in
local notation "𝐂𝐘" => prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))
set_option hygiene false in
local notation "𝐕𝐕" => (plusTDatum X 𝐑 𝐱).Perms ⋊[actHom (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul]
  Equiv.Perm 𝐕

set_option hygiene false in
local notation "𝐤𝐢𝐧𝐝" => fun j : ℕ => ((concTL X).liftKinds 1 e').getD j .unit
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation SymPlGH.Record SymPlGH.Core SymPlGH.Bridge


open SymPlGH.Record.Direct.CompileProg (NB BB PB)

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

set_option hygiene false in
/-- The blocks of the route. -/
local notation "𝐁" => routeBlocks X
set_option hygiene false in
/-- The banks of the route. -/
local notation "𝐁𝐊" => routeBanks X
set_option hygiene false in
/-- The printer of the evaluation expression with its decorated program at the record kit. -/
local notation "𝐄𝐃" => privKitED X NT (Cp := Cp)
set_option hygiene false in
/-- The input of a pair of a record and a tuple. -/
local notation "𝐢𝐧" => projectFirst recordData (listBitEncoding (finBitEncoding 𝐝))
set_option hygiene false in
/-- The tokens of the printed expression at a tuple. -/
local notation "𝐭𝐨𝐤𝐏" => (edToksP (R₀ := plusRD X 𝐑 𝐱) 𝐄𝐃).comp 𝐢𝐧
set_option hygiene false in
/-- The printed decorated program at a tuple. -/
local notation "𝐩𝐝𝐏" => ((projectSecond compressBits decoProgramBits).comp 𝐄𝐃).comp 𝐢𝐧
set_option hygiene false in
/-- The word program of the printed decorated program at a tuple. -/
local notation "𝐰𝐬𝐏" => (edWsP (R₀ := plusRD X 𝐑 𝐱) 𝐄𝐃).comp 𝐢𝐧
set_option hygiene false in
/-- The length of the printed decorated program at a tuple. -/
local notation "𝐌𝐏" => (edLenP (R₀ := plusRD X 𝐑 𝐱) 𝐄𝐃).comp 𝐢𝐧
set_option hygiene false in
/-- The printed list of values at a tuple. -/
local notation "𝐋𝐯𝐏" => valListP 𝐩𝐝𝐏 pdP dvP cvP memP
set_option hygiene false in
/-- The oracle table of the record as a program. -/
local notation "𝐭𝐮𝐫𝐧𝐬𝐏" => privTurnsP (R₀ := plusRD X 𝐑 𝐱) ewP baseP (CutGraph.routeRailP X) (plusTrLabel X 𝐑)
  (routeStripLP (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) (plusLeafFP X) cbP (plusIslandC X 𝐁 𝐁𝐊 NT).K 𝐭𝐨𝐤𝐏
set_option hygiene false in
/-- The lifted letters of the route. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐱)
set_option hygiene false in
/-- The typed letters of the names of the route. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X 𝐑).names (routePerm X)
set_option hygiene false in
/-- The word program of the decorated program of the record. -/
local notation "𝐖𝐒" => eraseDecorated (𝐄𝐃.run r).2
set_option hygiene false in
/-- The typed decorated program of the record. -/
local notation "𝐏𝐓" => typedDecoProgram 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) 𝐭𝐥 (𝐄𝐃.run r).2
set_option hygiene false in
/-- The reading at the typed datum of the record and the tuple. -/
local notation "𝐃𝐓" => tdReading (marksReading (plusLo X 𝐑 𝐱) (plusSlot0 X 𝐁 𝐁𝐊)
    ((privTupMarksP X 𝐁 𝐁𝐊 recordData 𝐭𝐨𝐤𝐏).run (r, List.ofFn z)) (List.ofFn z) (privTupVals₀ X 𝐁 𝐁𝐊))
  (plusTD X 𝐑 𝐱).lo (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱)
  (fun h => ((privTupVzP X 𝐁 𝐁𝐊 recordData 𝐋𝐯𝐏).run (r, List.ofFn z)).getD h 1)
  (𝐄𝐃.run r).2 (plusAct X 𝐑 𝐱)
  (fun i => ((privTupKappaP X 𝐁 𝐁𝐊 recordData letterP letter_run 𝐋𝐯𝐏 𝐭𝐨𝐤𝐏 𝐰𝐬𝐏 𝐩𝐝𝐏).run (r, List.ofFn z)).getD i 1)
set_option hygiene false in
/-- The turn oracle of the record and the tuple. -/
local notation "𝐎𝐫" => plusTupOr X 𝐑 𝐱 (plusIslandTableI X 𝐁 𝐁𝐊) (routeRail X) recordData 𝐄𝐃 𝐭𝐮𝐫𝐧𝐬𝐏
  (privTupTvP X 𝐁 𝐁𝐊 recordData 𝐋𝐯𝐏 𝐌𝐏) (plusLeafFP X) r (List.ofFn z)
set_option hygiene false in
/-- The island data of the kit. -/
local notation "𝐃𝐩𝐊" => plusIslandC X 𝐁 𝐁𝐊 NT
set_option hygiene false in
/-- The private variables of the public variables of the record. -/
local notation "𝐯𝐨𝐫" => fun v => (privVarKP X 𝐁 𝐁𝐊 (concreteCataloguePrograms X) (recordKit X Cp.tagPeriod)
  (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)).run (v, r)


set_option hygiene false in
/-- The typed datum of the expansion. -/
local notation "𝐑𝐓" => plusTDatum X 𝐑 𝐱
set_option hygiene false in
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐱).readerCount a
set_option hygiene false in
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
/-- The matrices of the coupons of the datum of the expansion. -/
local notation "𝐦𝐚𝐭" => routeMat (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The datum letters of the expansion are dual to their duals. -/
local notation "𝐡𝐝₀" => (plusCore X 𝐑 𝐱).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The word program of the data. -/
local notation "𝐖𝐝" => eraseDecorated Dt.P₀
set_option hygiene false in
/-- The typed decorated program of the data. -/
local notation "𝐏𝐓𝐝" => typedDecoProgram 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) 𝐭𝐥 Dt.P₁
set_option hygiene false in
/-- The reading at the typed datum of the data. -/
local notation "𝐃𝐓𝐝" => tdReading Dt.D₀ (plusTD X 𝐑 𝐱).lo (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) Dt.vz
  Dt.P₁ (plusAct X 𝐑 𝐱) Dt.κ
set_option hygiene false in
/-- The permutations of the input words over the word program of the data. -/
local notation "𝐈𝐏𝐝" => inPC 𝐓𝐋𝐔 (𝐗) (𝐖𝐝)
set_option hygiene false in
/-- The permutations of the output words over the word program of the data. -/
local notation "𝐎𝐏𝐝" => outPC 𝐓𝐋𝐔 (𝐗) (𝐖𝐝)
set_option hygiene false in
/-- The table clause over the word program of the data. -/
local notation "𝐓𝐂𝐝" => privTabC X 𝐑 𝐱 (routeRail X) (plusIslandTableI X 𝐁 𝐁𝐊) (coreLeafL (𝐤)) (coreStripL (𝐤)) (𝐖𝐝)
  (d := 𝐝)
set_option hygiene false in
/-- The table output over the word program of the data. -/
local notation "𝐓𝐅𝐝" => privTabF X 𝐑 𝐱 (routeRail X) (plusIslandTableI X 𝐁 𝐁𝐊) (𝐖𝐝) (d := 𝐝)
set_option hygiene false in
/-- The permutations of the input words over the program of the evaluation expression. -/
local notation "𝐈𝐏₀" => inPC 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩)
set_option hygiene false in
/-- The permutations of the output words over the program of the evaluation expression. -/
local notation "𝐎𝐏₀" => outPC 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩)
set_option hygiene false in
/-- The table clause over the program of the evaluation expression. -/
local notation "𝐓𝐂₀" => privTabC X 𝐑 𝐱 (routeRail X) (plusIslandTableI X 𝐁 𝐁𝐊) (coreLeafL (𝐤)) (coreStripL (𝐤))
  (𝐰𝐬𝐩) (d := 𝐝)
set_option hygiene false in
/-- The table output over the program of the evaluation expression. -/
local notation "𝐓𝐅₀" => privTabF X 𝐑 𝐱 (routeRail X) (plusIslandTableI X 𝐁 𝐁𝐊) (𝐰𝐬𝐩) (d := 𝐝)
set_option hygiene false in
/-- The turn tuple of the oracle of the data at the root. -/
local notation "𝐎𝐓𝐝" => oracleTurns (readerCount_le_textLabelCount (𝐑𝐓)) (decoAlg (𝐏𝐓𝐝) (𝐃𝐓𝐝)) Dt.Or Dt.c 0
set_option hygiene false in
/-- The word coordinates of the root of the data. -/
local notation "𝐖𝐂𝐝" => wordCoords (𝐖𝐝) (𝐗) (turnCoords (𝐗) (𝐜𝐮) (𝐖𝐝)) Dt.c
set_option hygiene false in
/-- Consistency at the root lift. -/
local notation "𝐂𝐎𝐍𝐒" => (plusTDatum X 𝐑 𝐱).LiftConsistentNode (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
  ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (plusAct X 𝐑 𝐱) (𝐫𝐝) 1
set_option hygiene false in
/-- The untyped decorated input words of the transports of the data. -/
local notation "𝐈𝐍𝐏" => fun j => untypeSel (fun a => (plusRD X 𝐑 𝐱).readerCount a) (routeUntyped X 𝐑)
  (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (DecoSel.den (𝐏𝐓𝐝) (𝐃𝐓𝐝) (Dt.Ir j))
set_option maxHeartbeats 4000000 in
/-- **The inputs of the walk of the private entry at a tuple at the closed record of an outcome are at their oracle
words** (Lemmas 14.34, 14.37 and 14.43; the inputs of the root data at the record): for data at a tuple whose
expression and decorated program are those printed at the record (`hc`, `hP₀`), whose condition at the blocks is
`privQb` at their turn and input oracles (`hQb`) and whose condition of the outputs is the one of the walk at the typed
datum (`hOI`), at a labelling consistent at the root lift reading the tuple and the turns of the oracle (`hdef`), with
the oracle fitting its condition at the root (`hfit`), the turn tuple of the oracle compatible with the strands over the
program of the evaluation expression (`hcomp₀`) and the inputs of the transports at the letters of their sources and
at the positions of the letters of the expression there (`hI₀`): the inputs of the transports are carried into them
(`privRoot_hinp`), both facts hold over the decorated program of the data, which extends that program (`rec_hws`,
`strandCompatibleCL_append`, `flowInputsL_append`), and `TDEntryTupleDataA.rootIn` at the data: the tables flow at the
lifts (`privTableFlow`), and the read caps off the rails read slots or close the empty word and, as the transports,
have the typed letters of their input words (`capTurns_or_nil_of_off`, `capOracle_letters`, `trOracle_letters`). -/
theorem privRootInputs_recD {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {islP tabOP itok closeL localL s₀ KT Cw ew BaseP}
    (z : Fin (evalClosedPs X H x h).length → Fin 𝐝)
    (Dt : PrivTupKit X 𝐁 𝐁𝐊 (plusGateFam X 𝐑 𝐱) Γ k val hval recordData (fun r => eraseDecorated (𝐄𝐃.run r).2)
      (fun r => (𝐄𝐃.run r).1) 𝐄𝐃 letterP letter_run islP tabOP itok closeL localL s₀ KT Cw ew BaseP r
      (List.ofFn z))
    (hc : Dt.c = (𝐄𝐃.run r).1) (hP₀ : Dt.P₀ = (𝐄𝐃.run r).2)
    (hQb : ∀ (t : CExpr (plusRD X 𝐑 𝐱).signature) (y : List (Fin 𝐝)) (off : ℕ) (ρ : Equiv.Perm 𝐕), Dt.Qb t y off ρ →
      privQb (𝐃𝐩𝐊) (𝐫𝐝) (plusAct X 𝐑 𝐱) (𝐏𝐓𝐝) (𝐃𝐓𝐝) (𝐡𝐝₀) (𝐖𝐝) (plusTrLabel X 𝐑)
        (readerCount_le_textLabelCount (𝐑𝐓)) (𝐜𝐨𝐝𝐞) (plusTwist X 𝐑 𝐱) (plusTD X 𝐑 𝐱).lo 𝐭𝐥 (plusReaders_le X 𝐑 𝐱)
        (turnCoords (𝐗) (𝐜𝐮) (𝐖𝐝)) Dt.Or Dt.Ir t y off ρ)
    (hOI : ∀ (s : CExpr (plusRD X 𝐑 𝐱).signature) (y : List (Fin 𝐝)) (off : ℕ) (ρ : Equiv.Perm 𝐕)
      (σ : (liftSelReliftTD (plusLo X 𝐑 𝐱) 𝐭𝐥 (plusTD X 𝐑 𝐱).lo (plusSlotTwist X 𝐑 𝐱) Dt.P₁ Dt.D₀
        (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) Dt.vz Dt.κ (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm)
        (plusUntyped_loT X 𝐑 𝐱) (plusWord_hlo X 𝐑 𝐱) (plusWord_hdual X 𝐑 𝐱) (plusWord_hmate X 𝐑 𝐱)
        (plusActsOnSorts X 𝐑 𝐱)).Sel),
      TDOutOK 𝐓𝐋𝐔 (𝐫𝐝) (𝐡𝐫) (routeUntyped X 𝐑) (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (plusAct X 𝐑 𝐱)
        (𝐏𝐓𝐝) (𝐃𝐓𝐝) (plusUntyped_loT X 𝐑 𝐱) (plusActsOnSorts X 𝐑 𝐱)
        (refCons_typed 𝐓𝐋𝐔 (routeUntyped X 𝐑) (plusLo X 𝐑 𝐱) 𝐭𝐥 Dt.P₁ (𝐃𝐓𝐝) (plusWord_hmate X 𝐑 𝐱)
          (plusWord_hdual X 𝐑 𝐱) (hlo := fun x l => plusWord_hlo X 𝐑 𝐱 x l) (plusUntyped_loT X 𝐑 𝐱))
        (plusLo X 𝐑 𝐱) Dt.P₁
        (untypeSel_den_retypeRef (plusLo X 𝐑 𝐱) 𝐭𝐥 (plusTD X 𝐑 𝐱).lo (plusSlotTwist X 𝐑 𝐱) Dt.P₁ Dt.D₀
          (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) Dt.vz Dt.κ
          (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (plusUntyped_loT X 𝐑 𝐱) (plusWord_hlo X 𝐑 𝐱)
          (plusWord_hdual X 𝐑 𝐱))
        (𝐗) (𝐖𝐝) (𝐎𝐏𝐝)
        (fun (s : CExpr (plusRD X 𝐑 𝐱).signature) (y : List (Fin 𝐝)) (off : ℕ) (ρ : Equiv.Perm 𝐕) =>
          Dt.Qn s y off ρ ∧ isStripT (coreStripL (𝐤)) (plusTrLabel X 𝐑) s = false ∧ TDLeafOK (plusTrLabel X 𝐑) s)
        Dt.Qo s y off ρ σ → Dt.OI s y off ρ σ)
    (hfit : OracleFits (turnCoords (𝐗) (𝐜𝐮) (𝐖𝐝)) (decoAlg (𝐏𝐓𝐝) (𝐃𝐓𝐝)) Dt.Or Dt.Qr Dt.c 0)
    (hdef : ∃ ℓ, (𝐂𝐎𝐍𝐒) (evalClosedE X H x h) ℓ ∧
      Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) (evalClosedE X H x h) ℓ (evalClosedPs X H x h) (List.ofFn z) ∧
      Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) (evalClosedE X H x h) ℓ (𝐖𝐂𝐝) (𝐎𝐓𝐝))
    (hcomp₀ : 𝐓𝐋𝐔.StrandCompatibleCL (𝐡𝐫) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐈𝐏₀) (𝐎𝐏₀) (𝐗) (𝐰𝐬𝐩) (𝐜𝐮)
      (plusCouponOutLS X 𝐑 𝐱) (fun _ => false) (𝐓𝐂₀) (𝐓𝐅₀) 1 (𝐞𝐯) (List.ofFn z) (𝐎𝐓𝐝) [])
    (hI₀ : ∀ u o l s t', (u, o, CExpr.table l s t') ∈ wordNodesFrom (𝐞𝐯) 0 0 → l = plusTrLabel X 𝐑 →
      TSel.letters ((𝐈𝐍𝐏) u) = (portWordAt (𝐰𝐬𝐩) s).map (𝐗).letterOf ∧
        ∀ j < (portWordAt (𝐰𝐬𝐩) s).length, ((o, j), ((𝐈𝐍𝐏) u).pos j) ∈
          letterVals 𝐓𝐋𝐔 (𝐡𝐫) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐈𝐏₀) (𝐎𝐏₀) (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (plusCouponOutLS X 𝐑 𝐱) (𝐓𝐅₀) 1
            (𝐞𝐯) 0 0 0 (List.ofFn z) (𝐎𝐓𝐝) []) :
    PrivRootInKit X 𝐁 𝐁𝐊 (plusGateFam X 𝐑 𝐱) Γ k val hval recordData (fun r => eraseDecorated (𝐄𝐃.run r).2)
      (fun r => (𝐄𝐃.run r).1) 𝐄𝐃 letterP letter_run islP tabOP itok closeL localL s₀ KT Cw ew BaseP r z Dt := by
  obtain ⟨hinv, hp, hcl⟩ := outcome_record_facts X H x h
  obtain ⟨hwt, hcov, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hp hcl
  obtain ⟨ℓ, hcn, hy, hw⟩ := hdef
  have hrun := privKitED_run X NT H x h
  obtain ⟨m, hm⟩ := rec_hws X 𝐁 𝐁𝐊 recordData (𝐄𝐃) (routeBlocks X).wl (𝐫𝐤) _ 𝐯𝐨𝐫 r rfl r hrun
  have hW : (𝐖𝐝) = (𝐰𝐬𝐩) ++ m := by
    rw [hP₀]
    exact hm
  have hcE : Dt.c = 𝐞𝐯 := by
    rw [hc, hrun]
  have hPB : (𝐞𝐯).PortsBelow (𝐰𝐬𝐩).length := Record.evalWith_portsBelow_kit X 𝐁 𝐁𝐊 (𝐫𝐤) _ r hwt hcov
  have hE₀ : CExpr.expandVars (𝐗) (𝐰𝐬𝐩) (𝐞𝐯) = some (⟨[], [], evalClosedE X H x h⟩, evalClosedPs X H x h) :=
    evalClosed_spec X H x h
  have hE : CExpr.expandVars (𝐗) (𝐖𝐝) Dt.c = some (⟨[], [], evalClosedE X H x h⟩, evalClosedPs X H x h) := by
    rw [hc, hP₀]
    exact (rec_hexpP0 X 𝐁 𝐁𝐊 recordData (𝐄𝐃) (routeBlocks X).wl (𝐫𝐤) _ 𝐯𝐨𝐫 r rfl hwt hcov r hrun).trans
      (evalClosed_spec X H x h)
  have hLN₀ : LeafNodesAt (coreLeafL (𝐤)) (plusIslandI_Zs X 𝐁) (𝐰𝐬𝐩) (𝐞𝐯) :=
    kit_leafNodesAt X 𝐁 𝐁𝐊 (𝐫𝐤) r hcov (kit_oldWords X 𝐁 𝐁𝐊 r.program) (Record.exprLegs_inProgram (𝐫𝐤) r hwt)
      (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭) _ ⟨[], (List.append_nil _).symm⟩ (routeRail X) hE₀
  have hR := readsRange_of_agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) (𝐗) (𝐰𝐬𝐩) hE₀ ℓ (List.ofFn z) hy
  have hlen : (𝐎𝐓𝐝).length = nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐞𝐯) :=
    (List.Forall₂.length_eq hw).symm.trans
      ((congrArg₂ (fun w c => nTurns (𝐗) w (𝐜𝐮) c) hW hcE).trans
        (nTurns_append (𝐗) (𝐰𝐬𝐩) m (𝐜𝐮) (𝐞𝐯) hPB))
  have hinp₀ := privRoot_hinp X 𝐁 𝐁𝐊 (𝐜𝐨𝐝𝐞) (𝐰𝐬𝐩) hE₀ hLN₀ (plusTrLabel X 𝐑) _ (List.ofFn z) (𝐎𝐓𝐝) hR hlen
    hcomp₀ hI₀
  have hIP : ∀ f : CExpr (plusRD X 𝐑 𝐱).signature, f.PortsBelow (𝐰𝐬𝐩).length →
      inPC 𝐓𝐋𝐔 (𝐗) ((𝐰𝐬𝐩) ++ m) f = inPC 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩) f :=
    fun f hf => inPC_append 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩) m f hf
  have hOP : ∀ f : CExpr (plusRD X 𝐑 𝐱).signature, f.PortsBelow (𝐰𝐬𝐩).length →
      outPC 𝐓𝐋𝐔 (𝐗) ((𝐰𝐬𝐩) ++ m) f = outPC 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩) f :=
    fun f hf => outPC_append 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩) m f hf
  have hTF := fun l (s t : ℕ × Bool) (hs : s.1 < (𝐰𝐬𝐩).length) (ht : t.1 < (𝐰𝐬𝐩).length) =>
    privTabF_append X 𝐑 𝐱 (routeRail X) (plusIslandTableI X 𝐁 𝐁𝐊) (𝐰𝐬𝐩) m (d := 𝐝) l s t hs ht
  have hTC := fun l (s t : ℕ × Bool) (hs : s.1 < (𝐰𝐬𝐩).length) (ht : t.1 < (𝐰𝐬𝐩).length) =>
    privTabC_append X 𝐑 𝐱 (routeRail X) (plusIslandTableI X 𝐁 𝐁𝐊) (coreLeafL (𝐤)) (coreStripL (𝐤)) (𝐰𝐬𝐩) m
      (d := 𝐝) l s t hs ht
  have hcomp₁ := (strandCompatibleCL_append 𝐓𝐋𝐔 (𝐡𝐫) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) (𝐰𝐬𝐩) m (𝐜𝐮)
    (plusCouponOutLS X 𝐑 𝐱) (fun _ => false) hIP hOP hTF hTC (𝐞𝐯) hPB 1 (List.ofFn z) (𝐎𝐓𝐝) []).mpr hcomp₀
  have hinp₁ := (flowInputsL_append 𝐓𝐋𝐔 (𝐡𝐫) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) (𝐰𝐬𝐩) m (𝐜𝐮)
    (plusCouponOutLS X 𝐑 𝐱) (fun _ => false) hIP hOP hTF (plusTrLabel X 𝐑) _ (𝐞𝐯) hPB 1 (List.ofFn z) (𝐎𝐓𝐝) 0
    []).mpr hinp₀
  rw [← hW, ← hcE] at hcomp₁ hinp₁
  refine TDEntryTupleDataA.rootIn Dt (tabC := 𝐓𝐂𝐝) (tabF := 𝐓𝐅𝐝) hE ℓ hcn hy hfit hw
    (privTableFlow (plusIslandI_untwistedAll X 𝐁 𝐁𝐊) (plusIslandI_forced X 𝐁 𝐁𝐊) (𝐜𝐨𝐝𝐞)
      (plusReaders_le X 𝐑 𝐱) (𝐖𝐝)) ?cl ?cr ?ir hOI rfl hcomp₁ hinp₁
  case cl =>
    exact fun q y off ρ hq₀ {_E} {_ps} hq => capOracle_letters (plusWord_hlo X 𝐑 𝐱) (plusWord_hmate X 𝐑 𝐱)
      (plusWord_hdual X 𝐑 𝐱) rfl ((hQb _ y off ρ hq₀).2.2 q rfl
        (railWord_eq_false_of_off ((hQb _ y off ρ hq₀).2.1 q rfl))) hq
  case cr =>
    exact fun q y off ρ hq₀ => capTurns_or_nil_of_off (R := plusRD X 𝐑 𝐱) (X := 𝐗)
      (letterCupOf (R := plusRD X 𝐑 𝐱) (plusLo X 𝐑 𝐱) (𝐡𝐝₀))
      (letterCap := letterCapOf (R := plusRD X 𝐑 𝐱) (plusLo X 𝐑 𝐱) (𝐡𝐝₀)) (rail := routeRail X) (fun _ => rfl)
      (readSlots_letterCapOf (R := plusRD X 𝐑 𝐱) (plusLo X 𝐑 𝐱) (𝐡𝐝₀)) (𝐖𝐝) q ((hQb _ y off ρ hq₀).2.1 q rfl)
  case ir =>
    exact fun l s t y off ρ hq₀ hl {_E} {_ps} hq => trOracle_letters (plusWord_hlo X 𝐑 𝐱) rfl
      (((hQb _ y off ρ hq₀).1.1.2 (by trivial) (fun _ h => by cases h)).2) hl hq

end Kit

end SymPlGH.Paper.Section14Record
