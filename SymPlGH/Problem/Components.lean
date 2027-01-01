module

public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedReverseAll
public import SymPlGH.Problem.Planar.PlanarHomInputWriter
public import SymPlGH.Problem.Planar.PlanarHomMixedComparison
public import PlanarHom.GraphComponentDecomposition
public import PlanarHom.GraphComponentMachines
public import PlanarHom.GraphComponentSemantics
public import PlanarHom.LocalListRecode

/-!
# Source-paid components of public planar GH inputs

The checked PlanarHom component machine extracts every graph component,
including isolated vertices, from the one-label mixed occurrence code.
The public GH input writer feeds that machine at polynomial bit cost.
The GH value is the exact product of the component values.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

noncomputable section

/-- The mixed codes of the components of a public input. -/
def componentMixedCodes (input : PlaneGraphInput) : List MixedCode :=
  PlanarHom.GraphComponentCode.components
    input.val.toPlanarHomMixedCode

/-- Each output is a nonempty connected plane code with the same one
binary label and no unary labels. -/
theorem componentMixedCodes_promises (input : PlaneGraphInput) :
    ∀ code ∈ componentMixedCodes input,
      code.PlanarValid 1 0 ∧
        (PlanarHom.GraphComponentCode.support code).Connected ∧
        0 < code.vertices := by
  exact PlanarHom.GraphComponentCode.components_promises
    input.val.toPlanarHomMixedCode
    input.to_planar_hom_mixed_planar_valid

/-- The component count is bounded by the public unary vertex count. -/
theorem componentMixedCodes_length_le (input : PlaneGraphInput) :
    (componentMixedCodes input).length ≤ input.val.vertices := by
  exact PlanarHom.GraphComponentCode.components_length_le
    input.val.toPlanarHomMixedCode

/-- Exact GH evaluation factors over the computed component codes.
The empty product is one, matching the empty graph. -/
theorem value_eq_componentProduct {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput) :
    value P input =
      ((componentMixedCodes input).map
        (MixedCode.totalEvaluation
          (fun _ : Fin 1 => P.interaction.table)
          (fun u : Fin 0 => Fin.elim0 u)
          (fun _ => (1 : P.field.K)))).prod := by
  rw [value_eq_planarHomMixed P input]
  exact PlanarHom.GraphComponentCode.evaluate_components
    input.val.toPlanarHomMixedCode
    (input.val.toPlanarHomMixedCode_valid
      (Classical.choose input.property))
    (fun _ : Fin 1 => P.interaction.table)
    (fun u : Fin 0 => Fin.elim0 u)
    (fun _ => (1 : P.field.K))

/-- The public bitized input writes the exact ordered list of mixed
component codes through standard polynomial-time bit machines. -/
def componentMixedCodesProgram :
    Program PlaneGraphInput (List MixedCode)
      publicInputBits.toFinEncoding
      (SymPlGH.listBitEncoding MixedCode.encoding.toFinEncoding) := by
  have hunbit : Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.encode encodePlaneGraphInput
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have hgraph : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneGraphInput MixedCode.encoding.encode
      (fun input : PlaneGraphInput =>
        input.val.toPlanarHomMixedCode)) := by
    obtain ⟨machine⟩ := GraphCode.toPlanarHomMixedCode_polytime
    refine ⟨{ machine with outputsFun := ?_ }⟩
    intro input
    simpa only [encodePlaneGraphInput, id_eq] using
      machine.outputsFun input.val
  have hsource := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hunbit hgraph
  change FP publicInputBits MixedCode.encoding
    ((fun input : PlaneGraphInput =>
      input.val.toPlanarHomMixedCode) ∘ id) at hsource
  have hcomponents : FP publicInputBits MixedCode.encoding.list
      componentMixedCodes := by
    have h := hsource.comp
      PlanarHom.GraphComponentMachines.fp_components
    change FP publicInputBits MixedCode.encoding.list
      (fun input : PlaneGraphInput =>
        PlanarHom.GraphComponentCode.components
          input.val.toPlanarHomMixedCode) at h
    exact h
  have hlocal := hcomponents.comp
    (PlanarHom.LocalListRecode.fp_recode MixedCode.encoding)
  have hpoly : SymPlGH.Complexity.PolytimeComputable
      publicInputBits.toFinEncoding
      (SymPlGH.listBitEncoding MixedCode.encoding.toFinEncoding)
      componentMixedCodes := by
    change SymPlGH.Complexity.PolytimeComputable
      publicInputBits.toFinEncoding
      (SymPlGH.listBitEncoding MixedCode.encoding.toFinEncoding)
      (componentMixedCodes ∘ id) at hlocal
    exact hlocal
  exact Program.ofPolytime _ _ componentMixedCodes hpoly

/-- The program computes `componentMixedCodes` of a plane graph input. -/
@[simp] theorem componentMixedCodesProgram_run
    (input : PlaneGraphInput) :
    componentMixedCodesProgram.run input =
      componentMixedCodes input := rfl

end
end SymPlGH.GHStatement
