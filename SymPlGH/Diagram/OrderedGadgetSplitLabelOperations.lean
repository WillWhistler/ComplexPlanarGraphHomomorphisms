module

public import SymPlGH.Bridge.Palette.PaletteAdjacentContextOpeningLast
public import SymPlGH.Bridge.ActualParityDepositProgram
public import SymPlGH.Core.GradedSpliceMatrix
public import SymPlGH.Core.KoszulPhase
public import SymPlGH.Core.PositiveMatrixWordClosure
public import SymPlGH.Diagram.OrderedGadgetAnyWidthInputEpsilonClosureMachine
public import SymPlGH.Diagram.OrderedGadgetBoundedLabelSize

/-!
# Vertex-label budgets under raw gadget gluing

The two-join TM2 copies the host's vertex signatures and appends the
fixed epsilon's signatures. It changes no coefficient payload. This
module records the corresponding uniform encoded label invariant on
arbitrary well-formed gadgets.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH.Diagram
open SymPlGH.Bridge

variable {K : Type} {d : ℕ}

/-- Every vertex label of the gadget has encoded size at most `bound`. -/
def HasLabelBudget
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K d arity))
    (bound : ℕ) {n : ℕ} (gadget : OrderedGadget K d n) : Prop :=
  ∀ vertex : Fin gadget.shape.vertexCount,
    (signatureEncoding (gadget.shape.arity vertex)).size
      (gadget.signature vertex) ≤ bound

private theorem encoded_castArity_size
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K d arity))
    {sourceArity targetArity : ℕ}
    (h : targetArity = sourceArity)
    (signature : Signature K d sourceArity) :
    (signatureEncoding targetArity).size
      (Tensor.castArity h signature) =
        (signatureEncoding sourceArity).size signature := by
  cases h
  rfl

/-- Closing a pair of ports keeps the vertex-label budget. -/
theorem HasLabelBudget.closePair {n : ℕ}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K d arity))
    (bound : ℕ) (gadget : OrderedGadget K d n)
    (hlabels : gadget.HasLabelBudget signatureEncoding bound)
    (first second : Fin n) (hdistinct : first ≠ second) :
    (gadget.closePair first second hdistinct).HasLabelBudget
      signatureEncoding bound := by
  intro vertex
  exact hlabels vertex

/-- Casting the port count keeps the vertex-label budget. -/
theorem HasLabelBudget.castPortCount {m n : ℕ}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K d arity))
    (bound : ℕ) (gadget : OrderedGadget K d m)
    (hlabels : gadget.HasLabelBudget signatureEncoding bound)
    (h : m = n) :
    (gadget.castPortCount h).HasLabelBudget
      signatureEncoding bound := by
  cases h
  exact hlabels

/-- Rotating the external ports keeps the vertex-label budget. -/
theorem HasLabelBudget.rotateExternalN {n : ℕ}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K d arity))
    (bound : ℕ) (gadget : OrderedGadget K d n)
    (hlabels : gadget.HasLabelBudget signatureEncoding bound)
    (steps : ℕ) :
    (gadget.rotateExternalN steps).HasLabelBudget
      signatureEncoding bound := by
  induction steps generalizing gadget with
  | zero => exact hlabels
  | succ steps ih =>
      rw [rotateExternalN_succ]
      apply ih
      exact hlabels

/-- Juxtaposition inherits whichever of its two input vertex
signatures contains a selected output vertex. -/
theorem HasLabelBudget.juxtapose {m n : ℕ}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K d arity))
    (bound : ℕ) (first : OrderedGadget K d m)
    (second : OrderedGadget K d n)
    (hfirst : first.HasLabelBudget signatureEncoding bound)
    (hsecond : second.HasLabelBudget signatureEncoding bound) :
    (first.juxtapose second).HasLabelBudget
      signatureEncoding bound := by
  intro vertex
  refine Fin.addCases (m := first.shape.vertexCount)
    (n := second.shape.vertexCount) ?_ ?_ vertex
  · intro old
    change
      (signatureEncoding
        ((first.shape.disjointUnion second.shape).arity
          (Fin.castAdd second.shape.vertexCount old))).size
        (ShapeCode.disjointUnionSignature first.shape second.shape
          first.signature second.signature
          (Fin.castAdd second.shape.vertexCount old)) ≤ bound
    simp only [ShapeCode.disjointUnionSignature, Fin.addCases_left]
    simpa only [encoded_castArity_size] using hfirst old
  · intro old
    change
      (signatureEncoding
        ((first.shape.disjointUnion second.shape).arity
          (Fin.natAdd first.shape.vertexCount old))).size
        (ShapeCode.disjointUnionSignature first.shape second.shape
          first.signature second.signature
          (Fin.natAdd first.shape.vertexCount old)) ≤ bound
    simp only [ShapeCode.disjointUnionSignature, Fin.addCases_right]
    simpa only [encoded_castArity_size] using hsecond old

end SymPlGH.Diagram.OrderedGadget
