module

public import SymPlGH.Even.Direct.Route.RouteEnvWalks
public import SymPlGH.Even.Direct.Route.RouteFamStatesFinal

/-!
# The facts of the final states of the walks of the route at the environment of the walks

Lemmas 14.23, 14.34 and 14.37. At every input the final state of the replay of the
design of the route has the facts of the final state of a walk at the data of the environment of the walks: the
straight-line program of the keys of the route at the unary bound of the input (`routeEnvS`), the starts list
(`routeEnvSs`) and the read lists (`routeEnvRd`) computed by the positions program (`routeFamStates_env`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg SymPlGH.Record.Direct.KeyRuns
open scoped NumberField BigOperators

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

/-- **The final state of the replay of the route at an input has the facts of the final state of a walk at the data
of the environment of the walks** (Lemmas 14.23, 14.34 and 14.37): the program of the keys of the
route at the unary bound of the input, the starts list and the read lists of the positions program. -/
theorem routeFamStates_env (x : Input D) :
    RouteFamStates X ((routeDesignAt X d Cp finite).replay.run x).1 (routeEnvS X d Cp finite x)
      (routeEnvSs X d Cp finite x) (routeEnvRd X d Cp finite x) :=
  routeFamStates_final X d Cp finite x (routeEnvOP X)
    (letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
      (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (routeTableSide X).NT.listOne)
    (routeOrbitIds (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (routeTableSide X).NT.listOne OrbitKeys.noRail)
    (OrbitKeys.ownerKeysProgram_hO (routeEnvPiecesProgram X) (routeNTPrograms X).listOne (routeEnvONo X)
      (letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
        (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
        (routeTableSide X).NT.listOne)
      (routeEnvPiecesProgram_run X) (routeNTPrograms X).listOne_run
      (respellState ((routeDesignAt X d Cp finite).replay.run x).1))
    (routeEnvBd_spec X d Cp finite x).2.1
    (routeEnvSs X d Cp finite x) (routeEnvSs_starts X d Cp finite x)
    (routeEnvRd X d Cp finite x) (routeEnvRd_reads X d Cp finite x)

end Route

end SymPlGH.Record.Direct
