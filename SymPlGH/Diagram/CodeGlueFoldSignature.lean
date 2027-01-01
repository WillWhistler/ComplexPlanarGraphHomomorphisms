module

public import SymPlGH.Diagram.CodeGlueFold

/-!
# Signature transport through interface gluing

Pair gluing removes boundary flags, leaves every internal vertex and its
ordered port arity unchanged, and may create a free circle. The signature
assignment therefore transports through every step of the canonical
interface fold without modifying any tensor.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode.InterfaceCode

universe u

variable {R : Type u} {domainCardinality outerBoundaryCount : ℕ}

/-- At one interface step, each vertex keeps its original arity. -/
@[simp]
theorem step_arity {n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1))
    (vertex : Fin input.code.vertexCount) :
    input.step.code.arity vertex = input.code.arity vertex :=
  rfl

/-- Carry all vertex tensors through the recursive interface closure.
The recursion follows the exact shape-code gluing operation. -/
def closeSignature :
    (interfaceArity : ℕ) →
    (input : InterfaceCode outerBoundaryCount interfaceArity) →
    ((vertex : Fin input.code.vertexCount) →
      Signature R domainCardinality (input.code.arity vertex)) →
    (vertex : Fin (close interfaceArity input).code.vertexCount) →
      Signature R domainCardinality
        ((close interfaceArity input).code.arity vertex)
  | 0, _, signature => signature
  | _ + 1, input, signature =>
      closeSignature _ input.step signature

/-- Signature assignment on the public glued shape. -/
def glueInterfaceSignature {interfaceArity : ℕ}
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (signature :
      (vertex : Fin input.code.vertexCount) →
        Signature R domainCardinality (input.code.arity vertex)) :
    (vertex : Fin input.glueInterface.vertexCount) →
      Signature R domainCardinality
        (input.glueInterface.arity vertex) :=
  closeSignature interfaceArity input signature

end SymPlGH.Diagram.ShapeCode.InterfaceCode
