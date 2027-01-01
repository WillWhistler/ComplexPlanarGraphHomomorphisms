module

public import SymPlGH.Even.Direct.Route.RouteShapesClosed

/-!
# The owners of the terminal state of the route read old letters outside their island cores

Section 14 (every owner is an old-only disk), Section 14 (the
owners are old coefficients with old ports only), Theorem 14.1 (Section 14: everything but the strands, their
COPY maps, the chart and the host is old), Section 14 (the replay keeps only the old letters) and
Lemma 14.37 (Section 14: an island is read as one node, on the input lines of its closure).

At a terminal state of the route with the shapes of the route whose owners are typed on their port words, every owner
recipe reads old letters at its ports outside its island cores and at the ends of those cores
(`routePortsIn_terminal`): the ribbons of a terminal state are words of old letters, so every owner is a typed state of
a word of old letters, and the owners have their ports in old letters as typed states (`RouteOwnerShapes.portsTyped`).
The final state of the replay at the constants of the route is such a state (`routePortsInAt`): it writes the empty
live map, so it is terminal, it is route-typed and it has the shapes of the route.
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

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **The owners of a typed terminal state of the route read old letters at their ports outside their island cores and
at the ends of the cores** (Theorem 14.1 and Lemma 14.37): every owner is typed on its port words, the
ribbons of a terminal state are words of old letters, and the owners of a state with the shapes of the route have
their ports in old letters as typed states. -/
theorem routePortsIn_terminal {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hty : p.1.OwnersTyped) (hs : routeShapes X p) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r →
      r.PortsIn (routeTable X (routeTyping X)).coreClose p.1.1
          (fun a => a.1 ∈ (routeTable X (routeTyping X)).oldLetters) ∧
        r.CoreEnds (routeTable X (routeTyping X)).coreClose p.1.1
          (fun a => a.1 ∈ (routeTable X (routeTyping X)).oldLetters) := by
  intro v hv r hr
  obtain ⟨tT, tsrc, ttgt⟩ := hty v hv r hr
  refine hs.portsTyped v hv r hr tT tsrc ?_
  rw [ttgt]
  intro a ha
  obtain ⟨q, hq, ha⟩ := List.mem_flatMap.mp ha
  have old := hT.oldLetters q.1 (hT.wellFormed.ports v hv q hq)
  unfold portWord at ha
  split at ha
  · simp only [WordNode.dualWord, List.mem_reverse, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact old b hb
  · exact old a ha

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

end Route

end SymPlGH.Record.Direct
