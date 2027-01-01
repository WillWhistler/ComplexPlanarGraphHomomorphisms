module

public import SymPlGH.Even.Direct.Route.RouteShapesClosed
public import SymPlGH.Even.Direct.HendsFlags

/-!
# The history of the leaves at the final states of the route

Lemmas 14.23 and 14.34.

The anchor of the invariant of the replay at the route carries the history of the leaves (`RouteAnchor.leaves`): the
seed has it and every move keeps it, the cores of the five tags and the retirement
(`ReplayTable.retireAll_leafHistory`). So the final state of the replay of the design of the route has it
(`routeFinal_leafHistory`). The final state writes the empty live map, so it is terminal (`routeFinal_terminal`), and
the read ends of the representative starts of its respelled state agree in the decorated replay of the starts and in
the drawing (`routeFinal_hends`).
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
  (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

/-- **The final state of the replay of the route has the history of the leaves** (Lemmas 14.23 and 14.34):
labelled words at its starts, each letter a letter node of its program read forward, whose replay along the record
reproduces every leaf-labelled ribbon of old letters. The anchor of the invariant of the route carries it from the
seed through every move. -/
theorem routeFinal_leafHistory (x : Input D) :
    ((routeDesignAt X d Cp finite).replay.run x).1.LeafHistory (routeTable X (routeTyping X)).oldLetters :=
  (routeFinal_good X d Cp finite x).anchored.leaves

/-- **The final state of the replay of the route is terminal** (Section 14): it writes the empty live map. -/
theorem routeFinal_terminal (x : Input D) :
    TerminalState (routeTable X (routeTyping X)) ((routeDesignAt X d Cp finite).replay.run x).1 :=
  terminalState_of_denotes (liveMapAt_final_count (fun x => dartShore x) x) (routeFinal_denotes X d Cp finite x)

end Route

end SymPlGH.Record.Direct
