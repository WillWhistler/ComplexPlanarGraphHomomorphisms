module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivConcrete
public import SymPlGH.Paper.Section14RecordPlusEntryPrivConcreteContext

/-!
# The fields of the data of the private entry at a tuple at the closed record of an outcome (Lemma 14.37)

The data of the private entry at a tuple of the domain at the closed record of an outcome (`privTupRecFast`) have as
their expression, decorated programs, readings, oracles and island test the arguments of the premises of
`plusTupKitEntries_readBack` (`privTupCF`, `privTupP₀F`, …, read by `priv_kit_param%`), and the expression has the closed
expansion of the evaluation expression of the record (`privTupRec_hE`).
-/

@[expose] public section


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




namespace SymPlGH.Record.Direct

open Lean Elab Tactic Meta in
/-- `e` with metadata, type hints and head beta redexes removed. -/
meta partial def privStripHead (e : Lean.Expr) : MetaM Lean.Expr := do
  let e := e.consumeMData.headBeta
  if e.isAppOfArity ``id 2 then return ← privStripHead (e.getArg! 1)
  return e

open Lean Elab Tactic Meta in
/-- A projection of a term that unfolds to a structure instance, reduced to the field, unfolding only the head
constants of the term (and of the projections it passes through). -/
meta partial def privReduceProj (e : Lean.Expr) : MetaM Lean.Expr := do
  let e ← privStripHead e
  let .const fn _ := e.getAppFn | return e
  let some info ← getProjectionFnInfo? fn | return e
  let args := e.getAppArgs
  unless args.size ≥ info.numParams + 1 do return e
  let mut s ← privStripHead args[info.numParams]!
  let mut fuel := 256
  while !s.getAppFn.isConstOf info.ctorName && fuel > 0 do
    fuel := fuel - 1
    let s' ← privReduceProj s
    if s' != s then
      s ← privStripHead s'
    else
      let some s'' ← unfoldDefinition? s | throwError "priv_field_rfl: cannot unfold {s.getAppFn}"
      s ← privStripHead s''
  unless s.getAppFn.isConstOf info.ctorName do throwError "priv_field_rfl: no structure instance"
  let some (.ctorInfo ci) := (← getEnv).find? info.ctorName | throwError "priv_field_rfl: no constructor"
  let f := s.getArg! (ci.numParams + info.i)
  return (mkAppN f args[(info.numParams + 1):]).headBeta

open Lean Elab Tactic Meta in
/-- `priv_field_rfl` closes `D.f = F a₁ … aₙ` when `D` unfolds, by its head constants only, to a structure instance
whose field `f` is the unfolding of `F a₁ … aₙ`; the equation is checked by the kernel. -/
elab "priv_field_rfl" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := ty.eq? | throwError "priv_field_rfl: not an equation"
  let l ← instantiateMVars (← privReduceProj lhs)
  let r₀ ← instantiateMVars (← privStripHead rhs)
  if l == r₀ then
    g.assign (← mkEqRefl lhs)
    return
  if ← withReducible (isDefEq l r₀) then
    g.assign (← mkEqRefl lhs)
    return
  if ← isDefEq l r₀ then
    g.assign (← mkEqRefl lhs)
    return
  let r ← match ← unfoldDefinition? r₀ with
    | some r' => privStripHead r'
    | none => pure r₀
  let r ← instantiateMVars r
  unless l == r do
    unless ← withReducible (isDefEq l r) do
      throwError "priv_field_rfl: the field is not the right side{indentExpr l}\n=?={indentExpr r₀}"
  g.assign (← mkEqRefl lhs)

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




set_option maxHeartbeats 4000000 in
/-- The expression of the data at a tuple. -/
def privTupCF := priv_kit_param% c 𝐏𝐑𝐄

set_option maxHeartbeats 4000000 in
/-- The decorated program of the data at a tuple. -/
def privTupP₀F := priv_kit_param% P₀ 𝐏𝐑𝐄

set_option maxHeartbeats 4000000 in
/-- The typed decorated program of the data at a tuple. -/
def privTupP₁F := priv_kit_param% P₁ 𝐏𝐑𝐄

set_option maxHeartbeats 4000000 in
/-- The reading of the decorations of the data at a tuple. -/
def privTupD₀F := priv_kit_param% D₀ 𝐏𝐑𝐄

set_option maxHeartbeats 4000000 in
/-- The values of the decorations of the data at a tuple. -/
def privTupVzF := priv_kit_param% vz 𝐏𝐑𝐄

set_option maxHeartbeats 4000000 in
/-- The lifts of the nodes of the data at a tuple. -/
def privTupKappaF := priv_kit_param% κ 𝐏𝐑𝐄

set_option maxHeartbeats 4000000 in
/-- The turn oracle of the data at a tuple. -/
def privTupOrF := priv_kit_param% Or 𝐏𝐑𝐄

set_option maxHeartbeats 4000000 in
/-- The input oracle of the data at a tuple. -/
def privTupIrF := priv_kit_param% Ir 𝐏𝐑𝐄

set_option maxHeartbeats 4000000 in
/-- The condition of the oracle of the data at a tuple. -/
def privTupQrF := priv_kit_param% Qr 𝐏𝐑𝐄

set_option maxHeartbeats 4000000 in
/-- The island test of the data at a tuple. -/
def privTupIslF := priv_kit_param% isIslandC 𝐏𝐑𝐄

set_option maxHeartbeats 4000000 in
/-- The condition of the walk outside the island cores of the data at a tuple. -/
def privTupQnF := priv_kit_param% Qn 𝐏𝐑𝐄

set_option maxHeartbeats 4000000 in
/-- The condition of the walk at the blocks of the data at a tuple. -/
def privTupQbF := priv_kit_param% Qb 𝐏𝐑𝐄

set_option maxHeartbeats 4000000 in
/-- The condition of the walk at the island cores of the data at a tuple. -/
def privTupQoF := priv_kit_param% Qo 𝐏𝐑𝐄

set_option maxHeartbeats 4000000 in
theorem privTupRecFast_C (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period) (finite : Cq.HasFiniteRawType)
    (x : Input D) {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (z : Fin (evalClosedPs X H x h).length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱))) (hd : _) :
    (privTupRecFast X Γ k val hval letterP letter_run NT H x r root h Cq finite z hd).c =
      privTupCF X letterP letter_run NT H x r root h Cq finite z hd := by
  priv_field_rfl

set_option maxHeartbeats 4000000 in
theorem privTupRecFast_P₀ (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period) (finite : Cq.HasFiniteRawType)
    (x : Input D) {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (z : Fin (evalClosedPs X H x h).length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱))) (hd : _) :
    (privTupRecFast X Γ k val hval letterP letter_run NT H x r root h Cq finite z hd).P₀ =
      privTupP₀F X letterP letter_run NT H x r root h Cq finite z hd := by
  priv_field_rfl

set_option maxHeartbeats 4000000 in
theorem privTupRecFast_P₁ (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period) (finite : Cq.HasFiniteRawType)
    (x : Input D) {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (z : Fin (evalClosedPs X H x h).length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱))) (hd : _) :
    (privTupRecFast X Γ k val hval letterP letter_run NT H x r root h Cq finite z hd).P₁ =
      privTupP₁F X letterP letter_run NT H x r root h Cq finite z hd := by
  priv_field_rfl

set_option maxHeartbeats 4000000 in
theorem privTupRecFast_D₀ (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period) (finite : Cq.HasFiniteRawType)
    (x : Input D) {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (z : Fin (evalClosedPs X H x h).length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱))) (hd : _) :
    (privTupRecFast X Γ k val hval letterP letter_run NT H x r root h Cq finite z hd).D₀ =
      privTupD₀F X letterP letter_run NT H x r root h Cq finite z hd := by
  priv_field_rfl

set_option maxHeartbeats 4000000 in
theorem privTupRecFast_Vz (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period) (finite : Cq.HasFiniteRawType)
    (x : Input D) {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (z : Fin (evalClosedPs X H x h).length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱))) (hd : _) :
    (privTupRecFast X Γ k val hval letterP letter_run NT H x r root h Cq finite z hd).vz =
      privTupVzF X letterP letter_run NT H x r root h Cq finite z hd := by
  priv_field_rfl


set_option maxHeartbeats 4000000 in
theorem privTupRecFast_Or (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period) (finite : Cq.HasFiniteRawType)
    (x : Input D) {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (z : Fin (evalClosedPs X H x h).length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱))) (hd : _) :
    (privTupRecFast X Γ k val hval letterP letter_run NT H x r root h Cq finite z hd).Or =
      privTupOrF X letterP letter_run NT H x r root h Cq finite z hd := by
  priv_field_rfl



set_option maxHeartbeats 4000000 in
theorem privTupRecFast_Isl (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period) (finite : Cq.HasFiniteRawType)
    (x : Input D) {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (z : Fin (evalClosedPs X H x h).length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱))) (hd : _) :
    (privTupRecFast X Γ k val hval letterP letter_run NT H x r root h Cq finite z hd).isIslandC =
      privTupIslF X letterP letter_run NT H x r root h Cq finite z hd := by
  priv_field_rfl

set_option maxHeartbeats 4000000 in
theorem privTupRecFast_Qn (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period) (finite : Cq.HasFiniteRawType)
    (x : Input D) {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (z : Fin (evalClosedPs X H x h).length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱))) (hd : _) :
    (privTupRecFast X Γ k val hval letterP letter_run NT H x r root h Cq finite z hd).Qn =
      privTupQnF X letterP letter_run NT H x r root h Cq finite z hd := by
  priv_field_rfl

set_option maxHeartbeats 4000000 in
theorem privTupRecFast_Qb (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period) (finite : Cq.HasFiniteRawType)
    (x : Input D) {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (z : Fin (evalClosedPs X H x h).length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱))) (hd : _) :
    (privTupRecFast X Γ k val hval letterP letter_run NT H x r root h Cq finite z hd).Qb =
      privTupQbF X letterP letter_run NT H x r root h Cq finite z hd := by
  priv_field_rfl

set_option maxHeartbeats 4000000 in
theorem privTupRecFast_Qo (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period) (finite : Cq.HasFiniteRawType)
    (x : Input D) {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (z : Fin (evalClosedPs X H x h).length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱))) (hd : _) :
    (privTupRecFast X Γ k val hval letterP letter_run NT H x r root h Cq finite z hd).Qo =
      privTupQoF X letterP letter_run NT H x r root h Cq finite z hd := by
  priv_field_rfl

set_option maxHeartbeats 4000000 in
theorem privTupRecFast_κ (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period) (finite : Cq.HasFiniteRawType)
    (x : Input D) {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (z : Fin (evalClosedPs X H x h).length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱))) (hd : _) :
    (privTupRecFast X Γ k val hval letterP letter_run NT H x r root h Cq finite z hd).κ =
      privTupKappaF X letterP letter_run NT H x r root h Cq finite z hd := by
  priv_field_rfl

set_option maxHeartbeats 4000000 in
theorem privTupRecFast_Ir (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period) (finite : Cq.HasFiniteRawType)
    (x : Input D) {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (z : Fin (evalClosedPs X H x h).length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱))) (hd : _) :
    (privTupRecFast X Γ k val hval letterP letter_run NT H x r root h Cq finite z hd).Ir =
      privTupIrF X letterP letter_run NT H x r root h Cq finite z hd := by
  priv_field_rfl

set_option maxHeartbeats 4000000 in
/-- The condition of the oracle of the data at a tuple, at every node and selection. -/
theorem privTupRecFast_Qr (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period) (finite : Cq.HasFiniteRawType)
    (x : Input D) {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (z : Fin (evalClosedPs X H x h).length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱))) (hd : _)
    (g : CExpr (plusRD X 𝐑 𝐱).signature) (σ : DecoSel (plusTDatum X 𝐑 𝐱) (plusTDatum X 𝐑 𝐱).Perms) :
    (privTupRecFast X Γ k val hval letterP letter_run NT H x r root h Cq finite z hd).Qr g σ =
      privTupQrF X letterP letter_run NT H x r root h Cq finite z hd g σ := by
  priv_field_rfl

end SymPlGH.Paper.Section14Record
