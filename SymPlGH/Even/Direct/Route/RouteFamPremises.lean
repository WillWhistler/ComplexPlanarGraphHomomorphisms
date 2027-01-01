module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessPartsData
public import SymPlGH.Even.Direct.DeadRouteFinal
public import SymPlGH.Even.Direct.Route.RouteNodesHv

/-!
# The state premises of the live labellings of the walks of the route

Lemmas 14.23 and 14.34.

At the states of the inputs of the family of walks of the route: every owner recipe lies within the program
(`routeFam_hwf`, from the well-formed drawing of a terminal state), every owner is typed on the words at its ports
(`routeFam_hty`, from the typing of the route), and, when the states have the shapes of the owners at the route with
their dead ends fed and their ports (`routeDead`, which the final states of the replay have by `routeDead_final`), no
owner joins two dead input ends by a strand off the rails (`routeFam_hdead`) and every owner has a port or is a
grouping junction (`routeFam_hports`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **Every owner recipe of a state of the family lies within its program** (the premise `hwf` of
`routeFam_hliveA`): the drawing of a terminal state is well formed. -/
theorem routeFam_hwf (p : Input D → MacroState) (S : Input D → KeySLP) (ss : Input D → List CEnd)
    (rd : Input D → ℕ → ℕ → List (ℕ × ℕ)) (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ)) :
    ∀ ξ, ∀ v ∈ (p ξ).1.2.2, ∀ r, v.1 = .inr r → r.Within (p ξ).1.1.length :=
  fun ξ v hv r hr => (hst ξ).hT.wellFormed.recipes v hv r hr

/-- **Every owner of a state of the family is typed on the words at its ports** (the premise `hty` of
`routeFam_hliveA`): the typing of the route. -/
theorem routeFam_hty (p : Input D → MacroState) (S : Input D → KeySLP) (ss : Input D → List CEnd)
    (rd : Input D → ℕ → ℕ → List (ℕ × ℕ)) (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ)) :
    ∀ ξ, (p ξ).1.OwnersTyped :=
  fun ξ => (hst ξ).typed.2.2.1

/-- **No owner of a state of the family joins two dead input ends by a strand off the rails** (the premise `hdead` of
`routeFam_hliveA`), when the states have the shapes of the owners at the route (`routeDeadShapes_of_dead`). -/
theorem routeFam_hdead (p : Input D → MacroState) (hdd : ∀ ξ, routeDead X (p ξ)) :
    ∀ ξ, DeadShapes (routeTableSide X).NT.listOne (routeLetterSrc X) (routeRail X)
      (routeTable X (routeTyping X)).transportLabel (p ξ) :=
  fun ξ => routeDeadShapes_of_dead X (hdd ξ)

/-- **Every owner of a state of the family has a port or is a grouping junction** (the premise `hports` of
`routeFam_hliveA`), when the states have the shapes of the owners at the route. -/
theorem routeFam_hports (p : Input D → MacroState) (hdd : ∀ ξ, routeDead X (p ξ)) :
    ∀ ξ, PortsJunctionShapes (p ξ) :=
  fun ξ => (hdd ξ).2.2

end Route

end SymPlGH.Record.Direct
