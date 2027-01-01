module

public import SymPlGH.Even.Direct.Route.RouteEnvExpand
public import SymPlGH.Even.Direct.Route.RouteEnvRoute
public import SymPlGH.Even.Direct.Route.RoutePortAddrs
public import SymPlGH.Util.KernelRefl

/-!
# The compiled expression of the route moves to the compressed program of the walk

See Lemma 14.34.

At every input the port addresses of the decorated replay at the respelled final state move to the compressed program
of the walk with their words (`routeEnv_ports`: `routeCompactDecoWP_ports` at the program of the keys of the route),
so every port of the compiled expression of the respelled final state moves to the compressed program of the walk by
the address map (`routeEnv_hc`: `portsMoved_compressDeco_compactProg`, the ports at port addresses by
`addrsIn_compressReplayC_derived`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## At the route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.CutGraph SymPlGH.Record.Direct.StrandProg
open SymPlGH.Complexity SymPlGH.Complexity.Structured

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

set_option quotPrecheck false

local notation "LO" => (routeTableSide X).NT.listOne
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "PF" x:max => ((routeDesignAt X d Cp finite).replay.run x).1
local notation "PFf" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
local notation "HP" => routeReaders_pos X (routeML X)
local notation "TPr" => letterSrcTablePieces (transportLabel := TL) (coreOf := CO) LO

/-- **The port addresses of the decorated replay at the respelled final state move to the compressed program of
the walk with their words** (Lemma 14.34): `routeCompactDecoWP_ports` at the program of the keys of the route. -/
theorem routeEnv_ports (x : Input D) :
    ∀ a, RoutePortAddr (fun _ => routeRecipeDatum X (PF x)) (respellState (PF x)) a →
      a < (compressDeco (derivedProg fun _ => routeRecipeDatum X (PF x)) wrapperAddr (respellState (PF x))).length ∧
      KeyRuns.phiOf (KeyRuns.phiTableW (fun _ => routeRecipeDatum X (PF x)) (respellState (PF x))
          (KeyRuns.slpChains (respellState (PF x)) (routeEnvS X d Cp finite x)) (routeRecipeDatum X (PF x)).cuts) a <
        (KeyRuns.compactDecoW (respellState (PF x))
          (KeyRuns.slpChains (respellState (PF x)) (routeEnvS X d Cp finite x))
          (routeRecipeDatum X (PF x)).cuts).length ∧
      (KeyRuns.compactDecoW (respellState (PF x)) (KeyRuns.slpChains (respellState (PF x)) (routeEnvS X d Cp finite x))
          (routeRecipeDatum X (PF x)).cuts).word
          (KeyRuns.phiOf (KeyRuns.phiTableW (fun _ => routeRecipeDatum X (PF x)) (respellState (PF x))
            (KeyRuns.slpChains (respellState (PF x)) (routeEnvS X d Cp finite x)) (routeRecipeDatum X (PF x)).cuts) a) =
        (compressDeco (derivedProg fun _ => routeRecipeDatum X (PF x)) wrapperAddr (respellState (PF x))).word a := by
  have hSk := routeEnvS_ok X d Cp finite x (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
    (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
  have hBk := routeEnvS_budget X d Cp finite x (routeFinal_terminal X d Cp finite x)
    (routeFinal_probes X d Cp finite x) (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
  have hrun := KeyRuns.routeCompactDecoWP_run X (routeEnvKeyProgram X) (routeEnvBd X d Cp finite x) hSk hBk
  intro a ha
  have h := KeyRuns.routeCompactDecoWP_ports X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
    (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
    (routeFinal_labelComponents X d Cp finite x) (routeEnvKeyProgram X) (routeEnvBd X d Cp finite x) hSk hBk a ha
  simp only [KeyRuns.compactPcWP, KeyRuns.compactPhiWP, Program.comp_run, projectFirst_run, projectSecond_run,
    hrun] at h
  exact h

attribute [local irreducible] routeFamPf routeFamCf CExpr.PortsMoved

/-- **Every port of the compiled expression of the respelled final state moves to the compressed program of the walk
by the address map** (Lemma 14.34): the field `hc` of the data of the support witness. -/
theorem routeEnv_hc (x : Input D) :
    (routeDecoExpr X (PF x)).PortsMoved (routeDecoWords X (PF x))
      (eraseDecorated (routeFamPf X PFf HP (fun _ => TPr) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
        (routeEnvS X d Cp finite) x))
      (fun q => (KeyRuns.phiOf (KeyRuns.phiTableW (fun _ => routeRecipeDatum X (PF x)) (respellState (PF x))
        (KeyRuns.slpChains (respellState (PF x)) (routeEnvS X d Cp finite x)) (routeRecipeDatum X (PF x)).cuts) q.1,
        q.2)) := by
  have hW := routeEnv_ports X d Cp finite x
  obtain ⟨m, hm⟩ : ∃ m, PF x = m := ⟨_, rfl⟩
  rw [hm] at hW
  have hc := addrsIn_compressReplayC_derived (routeTableSide X).NT (fun _ => routeRecipeDatum X m) (respellState m)
    (routeEx X) (routeTable X (routeTyping X)) fun ws addr l row => by
      rw [routeTableSide_listOneNode X]
      exact routePortAddr_zero _ _
  have h1 := portsMoved_compressDeco_compactProg (dd := fun _ => routeRecipeDatum X m) (p := respellState m)
    (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X m) HP TL CO
      (routeRail X) LO (letterSrcAt TL CO) (respellState m) TPr (routeEnvSs X d Cp finite x)
      (routeEnvRd X d Cp finite x)).build hW _ hc
  subst hm
  kernel_exact h1

end Route

end SymPlGH.Record.Direct
