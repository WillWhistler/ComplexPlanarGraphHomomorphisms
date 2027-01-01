module

public import SymPlGH.Even.Direct.RecipeCupsOff
public import SymPlGH.Even.Direct.Route.RoutePortsIn
public import SymPlGH.Even.Direct.Route.RouteShapeIslands
public import SymPlGH.Even.Direct.Route.RouteCapsOff

/-!
# The cups of the owners of the route read words off the rails

Lemma 14.23 (every owner is an old-only disk), Theorem 14.1 (the old part is everything but the strands, their COPY
maps, the chart and the host), Lemma 14.37 (the enlarged recursion of an island core has no cup).

At a typed terminal state of the route with the shapes of the route the owners read old letters at their ports outside
their island cores (`routePortsIn_terminal`) and have their islands at island cores (`routeIslandsR`), and the closure
labels of the table are those of the island kinds (`ReplayTable.coreClose_eq_coreCloseL`); the old letters are off the
rails, so every cup of an owner closes a word off the rails (`routeCupsOff_terminal`), and so at the final state of the
replay (`routeCupsOffAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open scoped NumberField BigOperators

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The cups of the owners of a typed terminal state of the route close words off the rails** (Lemmas 14.23 and 14.37
and Section 14). -/
theorem routeCupsOff_terminal {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hty : p.1.OwnersTyped) (hs : routeShapes X p) : CupsOffAt (routeRail X) p := by
  have hcl := (routeTable X (routeTyping X)).coreClose_eq_coreCloseL (routeCoreNodup X (routeTyping X))
  refine cupsOffAt_of_portsIn (good := fun a => a.1 ∈ (routeTable X (routeTyping X)).oldLetters)
    (fun a ha => routeRail_old X a ha) (fun v hv r hr => ?_)
    (routeIslandsR X hs (decOK := fun _ _ _ => True) fun _ _ _ _ _ _ _ => trivial)
  have h := (routePortsIn_terminal X hT hty hs v hv r hr).1
  rw [hcl] at h
  exact h

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **The cups of the owners of the final state of the replay at the route close words off the
rails** (Section 14): the final state is terminal, route-typed and has the shapes of the route. -/
theorem routeCupsOffAt (x : Input D) :
    CupsOffAt (routeRail X) ((routeDesignAt X d Cp finite).replay.run x).1 :=
  routeCupsOff_terminal X
    (terminalState_of_denotes (liveMapAt_final_count _ x) (routeFinal_denotes X d Cp finite x))
    (routeFinal_typed X d Cp finite x).2.2.1 (route_shapes_at X d Cp finite x)

end Route

end SymPlGH.Record.Direct
