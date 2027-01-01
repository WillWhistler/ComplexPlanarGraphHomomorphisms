module

public import SymPlGH.Problem.ComponentPublicProgram

/-!
# Nonempty public components

The computed component list already has a nonempty invariant. Attach
it to each emitted component without adding encoded data. The graph
with no vertices still emits the empty list.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

/-- Nonempty connected public inputs. -/
abbrev NonemptyConnectedPublicGraphInput :=
  {part : ConnectedPublicGraphInput // 0 < part.val.val.vertices}

/-- The bit encoding of `NonemptyConnectedPublicGraphInput`. -/
abbrev nonemptyConnectedPublicGraphBits : SymPlGH.BitEncoding NonemptyConnectedPublicGraphInput :=
  SymPlGH.BitEncoding.restrict connectedPublicGraphBits (fun part => 0 < part.val.val.vertices)

/-- The proof-erased nonempty certificate comes from the actual
component list, including the singleton isolated-vertex components. -/
theorem componentPublicInputs_nonempty (input : PlaneGraphInput)
    (part : ConnectedPublicGraphInput) (member : part ∈ componentPublicInputs input) :
    0 < part.val.val.vertices := by
  obtain ⟨code, included, rfl⟩ := List.mem_map.mp member
  have raw := List.mem_map.mpr
    (show ∃ source ∈ certifiedComponentMixedCodes input, Subtype.val source = code.val from
      ⟨code, included, rfl⟩)
  rw [show (certifiedComponentMixedCodes input).map Subtype.val = componentMixedCodes input from
    listSubtypeOfForall_map_val _ _ _] at raw
  exact (componentMixedCodes_promises input code.val raw).2.2

/-- Print the unchanged component list with the original nonempty certificates. -/
def nonemptyComponentPublicInputsProgram :
    Program PlaneGraphInput (List NonemptyConnectedPublicGraphInput) publicInputBits.toFinEncoding
      (SymPlGH.listBitEncoding nonemptyConnectedPublicGraphBits) := by
  let property := fun part : ConnectedPublicGraphInput => 0 < part.val.val.vertices
  have all (input : PlaneGraphInput) :
      ∀ part ∈ componentPublicInputsProgram.run input, property part := by
    intro part included
    exact componentPublicInputs_nonempty input part ((componentPublicInputsProgram_run input) ▸ included)
  exact (proofErasedForallListProgram property connectedPublicGraphBits).comp
    (componentPublicInputsProgram.certifyOutput all)

/-- The nonempty component program lists the component public inputs. -/
@[simp] theorem nonemptyComponentPublicInputsProgram_forget (input : PlaneGraphInput) :
    (nonemptyComponentPublicInputsProgram.run input).map Subtype.val = componentPublicInputs input := by
  simp [nonemptyComponentPublicInputsProgram]

/-- The complete public value is the product over the nonempty
components actually emitted by the program. -/
theorem value_eq_nonemptyComponentPublicProduct {q : ℕ} (P : Presentation q) (input : PlaneGraphInput) :
    value P input =
      ((nonemptyComponentPublicInputsProgram.run input).map (fun part => value P part.val.val)).prod := by
  rw [value_eq_componentPublicProduct]
  conv_lhs => rw [← nonemptyComponentPublicInputsProgram_forget input, List.map_map]
  rfl

/-- An empty input has no nonempty components. -/
@[simp] theorem nonemptyComponentPublicInputsProgram_zero (input : PlaneGraphInput)
    (empty : input.val.vertices = 0) :
    nonemptyComponentPublicInputsProgram.run input = [] := by
  have rawLength := componentMixedCodes_length_le input
  rw [empty, Nat.le_zero] at rawLength
  have codes : componentMixedCodes input = [] := List.length_eq_zero_iff.mp rawLength
  have length : (componentPublicInputs input).length = 0 := by
    unfold componentPublicInputs
    rw [List.length_map, ← List.length_map (f := Subtype.val)]
    rw [show (certifiedComponentMixedCodes input).map Subtype.val = componentMixedCodes input from
      listSubtypeOfForall_map_val _ _ _, codes]
    rfl
  have printed := congrArg List.length (nonemptyComponentPublicInputsProgram_forget input)
  rw [List.length_map, length] at printed
  exact List.length_eq_zero_iff.mp printed

end SymPlGH.GHStatement
