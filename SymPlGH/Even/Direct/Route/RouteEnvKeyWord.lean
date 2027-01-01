module

public import SymPlGH.Even.Direct.Route.RouteEnvWalks
public import SymPlGH.Even.Direct.OrbitKeysDelta

/-!
# The straight-line program of the keys of the walk at an input of the route

For Lemmas 14.34 and 14.36: the cut graph of the walk.

At a terminal final state, the program of the keys of an input runs to the straight-line program of the delta forms of
the owners (`OrbitKeys.keyWordBP_run`), which is the straight-line program of the keys of the state
(`OrbitKeys.keyWord_eq_keyWordD`): so the keys of the walk at an input are the keys of its state
(`routeEnvS_eq_routeKeyWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB NodeTablePrograms)
open SymPlGH.Record.Direct.KeyRuns (KeySLP keySLPBits compactDecoW phiTableW slpChains)
open SymPlGH.Record.Direct.TrackW (derivedExprTables)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits swBits colBits eBits TDBase envLInBits)

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.CutGraph SymPlGH.Record.Direct.StrandProg

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "PF" x:max => ((routeDesignAt X d Cp finite).replay.run x).1

/-- **The straight-line program of the keys of the walk at an input is the program of the keys of its final state**
(Lemma 14.34) at a terminal final state: the program of the keys runs to the program of the delta forms of the owners
(`OrbitKeys.keyWordBP_run`, at the nodes of the owners `ownerKeysProgram_hO` and the unary bound of the input), which is the
program of the keys (`OrbitKeys.keyWord_eq_keyWordD`). -/
theorem routeEnvS_eq_routeKeyWord (x : Input D) (hT : TerminalState (routeTable X (routeTyping X)) (PF x))
    (hprobes : ∀ q ∈ (PF x).probes, q.Within (PF x).1.1.length)
    (typed : (PF x).RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hlabels : OwnerLabels LO TS (PF x)) :
    routeEnvS X d Cp finite x = routeKeyWord X (PF x) := by
  show (routeEnvKeyProgram X).run (routeEnvBd X d Cp finite x, respellState (PF x)) = _
  rw [OrbitKeys.keyWordBP_run (routeEnvOP X) (letterSrcTablePieces (transportLabel := TL) (coreOf := CO) LO)
    (routeOrbitIds TL CO LO OrbitKeys.noRail)
    (OrbitKeys.ownerKeysProgram_hO (routeEnvPiecesProgram X) (routeNTPrograms X).listOne (routeEnvONo X)
      (letterSrcTablePieces (transportLabel := TL) (coreOf := CO) LO) (routeEnvPiecesProgram_run X)
      (routeNTPrograms X).listOne_run (respellState (PF x)))
    (OrbitKeys.addrsIn_owners (route_seg_facts X hT hprobes typed hlabels))
    (OrbitKeys.routeRespell_circleTyped X hT hprobes typed hlabels) (routeEnvBd_spec X d Cp finite x).2.1]
  exact (OrbitKeys.keyWord_eq_keyWordD _ _).symm

end Route

end SymPlGH.Record.Direct
