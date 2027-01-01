module

public import SymPlGH.Diagram.OrderedGadget

/-!
# Reversing every vertex port table

The public palette decoder reads a signature's input in reverse local
port order. Reversing each shape port table and each vertex tensor's
inputs together changes neither the underlying flags nor its ordinary
open evaluation. Planarity is a separate geometric obligation.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- Reverse the port order at every vertex. The edge pairing and the
ordered exposed boundary flags stay literally unchanged. -/
def reverseVertexPorts (code : ShapeCode) : ShapeCode where
  flag_count := code.flag_count
  vertexCount := code.vertexCount
  boundaryCount := code.boundaryCount
  attach := code.attach
  pairing := code.pairing
  arity := code.arity
  portFlag := fun vertex port => code.portFlag vertex (Fin.rev port)
  boundaryFlag := code.boundaryFlag
  circles := code.circles

/-- Reversing the ports at every vertex keeps a code well formed. -/
theorem reverseVertexPorts_wellFormed
    (code : ShapeCode) (hwell : code.WellFormed) :
    code.reverseVertexPorts.WellFormed := by
  refine {
    pairing_involutive := hwell.pairing_involutive
    pairing_fixedPointFree := hwell.pairing_fixedPointFree
    attach_portFlag := ?_
    portFlag_injective := ?_
    portFlag_complete := ?_
    attach_boundaryFlag := hwell.attach_boundaryFlag
    boundaryFlag_complete := hwell.boundaryFlag_complete }
  · intro vertex port
    exact hwell.attach_portFlag vertex (Fin.rev port)
  · intro vertex first second heq
    have h := hwell.portFlag_injective vertex heq
    exact Fin.rev_injective h
  · intro vertex flag hattach
    obtain ⟨port, hport⟩ := hwell.portFlag_complete vertex flag hattach
    exact ⟨Fin.rev port, by simpa only [reverseVertexPorts,
      Fin.rev_rev] using hport⟩

/-- The tensor table for a vertex whose flag-port list was reversed. -/
def reverseVertexSignature {R : Type} {d n : ℕ}
    (signature : Signature R d n) : Signature R d n :=
  fun assignment => signature (assignment ∘ Fin.rev)

/-- Reindexing one vertex table is canceled exactly by reversing that
vertex's signature arguments. The equality is pointwise on every
assignment to physical flags. -/
theorem assignmentWeight_reverseVertexPorts
    {R : Type} [CommMonoid R] {d : ℕ}
    (code : ShapeCode) (hwell : code.WellFormed)
    (signature : (vertex : Fin code.vertexCount) →
      Signature R d (code.arity vertex))
    (flags : Fin code.flag_count → Fin d) :
    (code.reverseVertexPorts.denote
      (code.reverseVertexPorts_wellFormed hwell)
      (fun vertex => reverseVertexSignature (signature vertex))).assignmentWeight
        flags =
      (code.denote hwell signature).assignmentWeight flags := by
  unfold HalfEdge.assignmentWeight
  apply Finset.prod_congr rfl
  intro vertex _
  apply congrArg (signature vertex)
  funext port
  change flags (code.portFlag vertex port.rev.rev) =
    flags (code.portFlag vertex port)
  rw [Fin.rev_rev]

/-- Simultaneous reversal of all local port lists and their tensor
tables preserves the ordinary open tensor exactly. -/
theorem evaluate_reverseVertexPorts
    {R : Type} [CommSemiring R] {d : ℕ}
    (code : ShapeCode) (hwell : code.WellFormed)
    (signature : (vertex : Fin code.vertexCount) →
      Signature R d (code.arity vertex))
    (boundary : Fin code.boundaryCount → Fin d) :
    (code.reverseVertexPorts.denote
      (code.reverseVertexPorts_wellFormed hwell)
      (fun vertex => reverseVertexSignature (signature vertex))).evaluate
        boundary =
      (code.denote hwell signature).evaluate boundary := by
  unfold HalfEdge.evaluate
  apply Finset.sum_congr rfl
  intro flags _
  by_cases hcompatible :
      (code.denote hwell signature).Compatible flags boundary
  · have hnew :
        (code.reverseVertexPorts.denote
          (code.reverseVertexPorts_wellFormed hwell)
          (fun vertex => reverseVertexSignature (signature vertex))).Compatible
            flags boundary := hcompatible
    rw [ite_eq_left hnew, ite_eq_left hcompatible]
    exact congrArg ((d : R) ^ code.circles * ·)
      (assignmentWeight_reverseVertexPorts code hwell signature flags)
  · have hnew : ¬
        (code.reverseVertexPorts.denote
          (code.reverseVertexPorts_wellFormed hwell)
          (fun vertex => reverseVertexSignature (signature vertex))).Compatible
            flags boundary := hcompatible
    rw [ite_eq_right hnew, ite_eq_right hcompatible]

end SymPlGH.Diagram.ShapeCode

namespace SymPlGH.Diagram.OrderedGadget

/-- Reindex the local ports and tensor inputs of an ordered gadget.
Its exposed boundary numbering is unchanged. -/
def reverseVertexPorts {R : Type} {d n : ℕ}
    (gadget : OrderedGadget R d n) : OrderedGadget R d n where
  shape := gadget.shape.reverseVertexPorts
  boundaryCount_eq := gadget.boundaryCount_eq
  wellFormed := gadget.shape.reverseVertexPorts_wellFormed gadget.wellFormed
  signature := fun vertex =>
    ShapeCode.reverseVertexSignature (gadget.signature vertex)

/-- Reversing the vertex ports reverses the shape ports. -/
@[simp] theorem reverseVertexPorts_shape {R : Type} {d n : ℕ}
    (gadget : OrderedGadget R d n) :
    gadget.reverseVertexPorts.shape =
      gadget.shape.reverseVertexPorts := rfl

/-- Reversing local port orders changes no structural table length. -/
@[simp] theorem itemCount_reverseVertexPorts {R : Type} {d n : ℕ}
    (gadget : OrderedGadget R d n) :
    gadget.reverseVertexPorts.itemCount = gadget.itemCount := by
  rw [OrderedGadget.itemCount_eq, OrderedGadget.itemCount_eq]
  rfl

/-- Reversing the vertex ports of a gadget does not change its evaluation. -/
theorem evaluate_reverseVertexPorts {R : Type} [CommSemiring R]
    {d n : ℕ} (gadget : OrderedGadget R d n)
    (assignment : Fin n → Fin d) :
    gadget.reverseVertexPorts.evaluate assignment =
      gadget.evaluate assignment := by
  change
    (gadget.shape.reverseVertexPorts.denote
      (gadget.shape.reverseVertexPorts_wellFormed gadget.wellFormed)
      (fun vertex =>
        ShapeCode.reverseVertexSignature (gadget.signature vertex))).evaluate
        (assignment ∘ gadget.boundaryEquiv) =
      (gadget.shape.denote gadget.wellFormed gadget.signature).evaluate
        (assignment ∘ gadget.boundaryEquiv)
  exact gadget.shape.evaluate_reverseVertexPorts gadget.wellFormed
    gadget.signature (assignment ∘ gadget.boundaryEquiv)

end SymPlGH.Diagram.OrderedGadget
