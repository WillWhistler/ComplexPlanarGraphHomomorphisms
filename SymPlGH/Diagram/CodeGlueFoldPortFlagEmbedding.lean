module

public import SymPlGH.Diagram.CodeGlueFoldPairingEmbedding
public import SymPlGH.Diagram.CodeGlueFoldAllFarPairing

/-!
# Vertex port origins through interface closure

Interface gluing deletes boundary flags and compresses surviving flag
indices. All vertex ports survive in order. The fold's canonical flag
embedding sends every final vertex port back to its initial port flag.
This is the flag-level input for transporting genuine physical edges
across substitution, independently of any colouring semantics.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode.InterfaceCode

open SymPlGH.Encoding.IndexRemoval

/-- The step flag embedding sends a port flag of the step to the port flag of the code at the
    corresponding vertex and port. -/
theorem stepFlagEmbedding_portFlag
    {outer n : ℕ} (input : InterfaceCode outer (n + 1))
    (vertex : Fin input.step.code.vertexCount)
    (port : Fin (input.step.code.arity vertex)) :
    input.stepFlagEmbedding
        (input.step.code.portFlag vertex port) =
      input.code.portFlag
        (Fin.cast input.step_vertexCount vertex)
        (Fin.cast (input.step_arity_cast vertex) port) := by
  let oldVertex := Fin.cast input.step_vertexCount vertex
  let oldPort := Fin.cast (input.step_arity_cast vertex) port
  let old := input.stepFlagEmbedding
    (input.step.code.portFlag vertex port)
  let desired := input.code.portFlag oldVertex oldPort
  have hnew : (input.step.code.portFlag vertex port).val =
      compressTwo
        (input.code.boundaryFlag input.leftLastIndex).val
        (input.code.boundaryFlag input.rightLastIndex).val
        desired.val := by
    exact ShapeCode.gluePair_portFlag_val
      input.code input.wellFormed input.leftLastIndex
      input.rightLastIndex input.leftLastIndex_ne_rightLastIndex
      oldVertex oldPort
  have hold :
      compressTwo
        (input.code.boundaryFlag input.leftLastIndex).val
        (input.code.boundaryFlag input.rightLastIndex).val
        old.val =
      (input.step.code.portFlag vertex port).val := by
    exact input.code.survivingFlagEquiv_symm_compress
      input.wellFormed input.leftLastIndex
      input.rightLastIndex input.leftLastIndex_ne_rightLastIndex
      (input.step.code.portFlag vertex port)
  have hneOldFirst : old ≠
      input.code.boundaryFlag input.leftLastIndex := by
    exact ((input.code.survivingFlagEquiv input.wellFormed
      input.leftLastIndex input.rightLastIndex
      input.leftLastIndex_ne_rightLastIndex).symm
        (input.step.code.portFlag vertex port)).property.1
  have hneOldSecond : old ≠
      input.code.boundaryFlag input.rightLastIndex := by
    exact ((input.code.survivingFlagEquiv input.wellFormed
      input.leftLastIndex input.rightLastIndex
      input.leftLastIndex_ne_rightLastIndex).symm
        (input.step.code.portFlag vertex port)).property.2
  have hneDesiredFirst : desired ≠
      input.code.boundaryFlag input.leftLastIndex := by
    exact (input.code.structuralDiagram input.wellFormed)
      |>.portFlag_ne_boundaryFlag oldVertex oldPort input.leftLastIndex
  have hneDesiredSecond : desired ≠
      input.code.boundaryFlag input.rightLastIndex := by
    exact (input.code.structuralDiagram input.wellFormed)
      |>.portFlag_ne_boundaryFlag oldVertex oldPort input.rightLastIndex
  apply Fin.ext
  apply compressTwo_injectiveOn
  · intro heq
    exact (input.code.selectedBoundaryFlags_ne input.wellFormed
      input.leftLastIndex input.rightLastIndex
      input.leftLastIndex_ne_rightLastIndex) (Fin.ext heq)
  · intro heq
    exact hneOldFirst (Fin.ext heq)
  · intro heq
    exact hneOldSecond (Fin.ext heq)
  · intro heq
    exact hneDesiredFirst (Fin.ext heq)
  · intro heq
    exact hneDesiredSecond (Fin.ext heq)
  · exact hold.trans hnew

/-- Every ordered vertex port in the completely closed interface has
exactly its original flag as the fold embedding's origin. -/
theorem closeFlagEmbedding_portFlag
    {outer : ℕ} (arity : ℕ) (input : InterfaceCode outer arity)
    (vertex : Fin (input.close arity).code.vertexCount)
    (port : Fin ((input.close arity).code.arity vertex)) :
    input.closeFlagEmbedding arity
        ((input.close arity).code.portFlag vertex port) =
      input.code.portFlag
        (Fin.cast (input.close_vertexCount arity) vertex)
        (Fin.cast (input.close_arity arity vertex) port) := by
  induction arity with
  | zero => rfl
  | succ n ih =>
      change input.stepFlagEmbedding
          (input.step.closeFlagEmbedding n
            ((input.step.close n).code.portFlag vertex port)) = _
      rw [ih input.step vertex port]
      exact input.stepFlagEmbedding_portFlag
        (Fin.cast (input.step.close_vertexCount n) vertex)
        (Fin.cast (input.step.close_arity n vertex) port)

end SymPlGH.Diagram.ShapeCode.InterfaceCode
