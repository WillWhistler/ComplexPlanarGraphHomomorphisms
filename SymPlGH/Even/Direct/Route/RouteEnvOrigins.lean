module

public import SymPlGH.Even.Direct.Route.RouteEnvWalks
public import SymPlGH.Even.Direct.Cut.CutOriginsRoute
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkTableLetters

/-!
# The table of origins of the keys of the walk at the input

Lemmas 14.34 and 14.37 (Section 12): the program of the origins of the turn keys
of the family computes at every input the table of origins of the keys of the route at the final state of the replay
(`routeEnv_origT`; `originsReadsP_route` with the tracks and the tables of the tracked nodes of the environment), as
the program of the positions computes the positions (`routeEnv_positions`).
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

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

set_option quotPrecheck false

local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "PF" x:max => ((routeDesignAt X d Cp finite).replay.run x).1
local notation "HP" => routeReaders_pos X (routeML X)
local notation "TPr" => letterSrcTablePieces (transportLabel := TL) (coreOf := CO) LO
local notation "BD" x:max => routeEnvBd X d Cp finite x

/-- **The program of the origins of the turn keys computes the table of origins of the keys of the route** at the
final state of the replay of every input (Lemmas 14.34 and 14.37; `originsReadsP_route`). -/
theorem routeEnv_origT (x : Input D) :
    (routeOrigTFP (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X)
        (routeEnvRsProgram X) (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X)
        (routeEnvPiecesProgram X)
        (routeNTPrograms X).listOne (routeNTPrograms X).listOne (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X HP)
        (routeTableBw X) (routeLeafBound X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
        (routeEnvCE X d Cp finite).2).run x =
      routeOriginTable X (PF x) HP := by
  have hB := (routeEnvBd_spec X d Cp finite x).1
  have h0 := routeOrigTFP_run (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
    (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X)
    (routeEnvRsProgram X) (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X)
    (routeEnvPiecesProgram X)
    (routeNTPrograms X).listOne (routeNTPrograms X).listOne (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X HP)
    (routeTableBw X) (routeLeafBound X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
    (routeEnvCE X d Cp finite).2 x
  rw [h0, routeEnvStProgram_run]
  have h1 := originsReadsP_route X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
    (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
    (routeFinal_labelComponents X d Cp finite x) HP (routeNTPrograms X) (routeEnvb_pos X) (routeEnvQ X) _
    (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeEnvCutsRP X) (routeEnvLegsRP X)
    (routeEnvNsProgram X) (routeEnvRsProgram X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeRailProgram_run X)
    (routeEnvPiecesProgram X) _ _ _
    (routeTableXt X HP) (routeTableBw X) (routeLeafBound X) TPr (routeEnvPiecesProgram_run X)
    (routeNTPrograms X).listOne_run (routeNTPrograms X).listOne_run (kdOfTagProgram_run (routeEnvTagProgram_run X)) (BD x)
    (tracksP_route X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
      (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
      (routeFinal_labelComponents X d Cp finite x) (routeEnvO X) (routeEnvStsProgram X) (BD x) hB
      (routeEnv_sts X d Cp finite x))
    (routeEnv_tb X d Cp finite x)
    (keySegFacts0_route X (routeFinal_terminal X d Cp finite x) (routeFinal_typed X d Cp finite x)
      (route_shapes_at X d Cp finite x) HP
      (routeEnv_hcases X (routeFinal_terminal X d Cp finite x) (routeFinal_typed X d Cp finite x))
      (routeEnv_hnocopy X d Cp finite x (routeFinal_terminal X d Cp finite x)))
  kernel_exact h1

end Route

end SymPlGH.Record.Direct
