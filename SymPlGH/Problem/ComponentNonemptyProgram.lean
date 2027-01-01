module

public import SymPlGH.Problem.ComponentPublicProgram
public import SymPlGH.Problem.Rooted.RootedSelectedFiniteQuery
public import SymPlGH.Complexity.Structured.FramedListProofErasedForall

/-!
# Nonempty connected public GH components

The physical component writer already produces connected public codes.
Each of those codes also has a vertex, including a singleton isolate.
The stronger certificate is erased from the framed query words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

def ComponentPositive (code : ConnectedPublicGraphInput) : Prop :=
  0 < code.val.val.vertices

/-- The public input of a connected component is nonempty. -/
theorem connectedComponentPublicInput_positive
    (code : {g : PlanarHom.Complexity.MixedCode //
      g.PlanarValid 1 0 ∧
        (PlanarHom.GraphComponentCode.support g).Connected}) :
    ComponentPositive (connectedComponentPublicInput code) := by
  obtain ⟨vertex⟩ := code.property.2.nonempty
  change 0 < code.val.vertices
  have h := vertex.isLt
  omega

/-- Every component public input is nonempty. -/
theorem componentPublicInputs_positive
    (input : PlaneGraphInput) :
    ∀ code ∈ componentPublicInputs input,
      ComponentPositive code := by
  intro code hmem
  obtain ⟨source, _, rfl⟩ :=
    List.mem_map.mp hmem
  exact connectedComponentPublicInput_positive source

def reorderConnectedNonempty
    (code : {code : ConnectedPublicGraphInput //
      ComponentPositive code}) :
    ConnectedNonemptyPlaneGraphInput :=
  ⟨⟨code.val.val, code.property⟩, code.val.property⟩

theorem reorderConnectedNonempty_word
    (code : {code : ConnectedPublicGraphInput //
      ComponentPositive code}) :
    connectedNonemptyPublicBits.encode
        (reorderConnectedNonempty code) =
      (SymPlGH.BitEncoding.restrict
        connectedPublicGraphBits ComponentPositive).encode code := rfl

/-- A source-paid standard program writes the same component words with
both connectedness and positivity attached only to their Lean types. -/
def componentNonemptyPublicInputsProgram :
    Program PlaneGraphInput
      (List ConnectedNonemptyPlaneGraphInput)
      publicInputBits.toFinEncoding
      (SymPlGH.listBitEncoding
        connectedNonemptyPublicBits) := by
  let E := SymPlGH.BitEncoding.restrict
    connectedPublicGraphBits ComponentPositive
  let base :=
    (proofErasedForallListProgram
      ComponentPositive connectedPublicGraphBits).comp
      (componentPublicInputsProgram.certifyOutput
        componentPublicInputs_positive)
  have hword (codes : List {code : ConnectedPublicGraphInput //
      ComponentPositive code}) :
      (SymPlGH.listBitEncoding
        connectedNonemptyPublicBits).encode
          (codes.map reorderConnectedNonempty) =
        (SymPlGH.listBitEncoding E).encode codes :=
    SymPlGH.listBitEncoding_encode_map_of_encode_eq
      E connectedNonemptyPublicBits reorderConnectedNonempty
      reorderConnectedNonempty_word codes
  exact {
    run := fun input =>
      (base.run input).map reorderConnectedNonempty
    outputSize := by
      apply PolynomialOutputSize.transport_encoding
        (inputMap := id)
        (function := fun input =>
          (base.run input).map reorderConnectedNonempty)
        (raw := base.outputSize)
      · intro input; rfl
      · intro input; exact (hword (base.run input)).symm
    polytime := by
      apply PolytimeComputable.transport_encoding
        (inputMap := id)
        (function := fun input =>
          (base.run input).map reorderConnectedNonempty)
        (raw := base.polytime)
      · intro input; rfl
      · intro input; exact (hword (base.run input)).symm
  }

/-- The nonempty connected components of a public input. -/
def componentNonemptyPublicInputs
    (input : PlaneGraphInput) :
    List ConnectedNonemptyPlaneGraphInput :=
  componentNonemptyPublicInputsProgram.run input

/-- The underlying codes of the nonempty component public inputs are those of the component public
    inputs. -/
@[simp] theorem componentNonemptyPublicInputs_val
    (input : PlaneGraphInput) :
    (componentNonemptyPublicInputs input).map
      (fun code => code.val.val) =
      (componentPublicInputs input).map Subtype.val := by
  change
    ((listSubtypeOfForall ComponentPositive
      (componentPublicInputs input)
      (componentPublicInputs_positive input)).map
        reorderConnectedNonempty).map
          (fun code => code.val.val) =
      (componentPublicInputs input).map Subtype.val
  have h := listSubtypeOfForall_map_val
    ComponentPositive (componentPublicInputs input)
    (componentPublicInputs_positive input)
  simpa only [List.map_map, Function.comp_def,
    reorderConnectedNonempty] using
    congrArg (List.map Subtype.val) h

end SymPlGH.GHStatement
