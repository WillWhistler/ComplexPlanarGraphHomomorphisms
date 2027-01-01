module

public import SymPlGH.Source.PairGlueEulerCounts
public import SymPlGH.Diagram.OrderedGadgetPlanarAnyWidthMachine

/-!
# Face-balance certificate for general pair closure

For an arbitrary distinct pair of ordered external ports, planarity of
the closed gadget is equivalent to an exact finite face-count equation.
The equation is a reusable proof obligation for nonadjacent glue
constructions. Its proof is erased from the request word, so the
uniform pair-glue machine gives the same polynomial-time implementation.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Encoding.FinRemoval
open SymPlGH.Diagram.HalfEdge

variable {R : Type} {d : ℕ}

/-- Exact Euler face balance needed when closing two arbitrary distinct
external ports of a typed gadget. -/
def PairClosureFaceBalance {width : ℕ}
    (gadget : OrderedGadget R d width)
    (first second : Fin width) (hdistinct : first ≠ second) : Prop :=
  let original := Source.canonicalMap gadget.shape gadget.wellFormed
  let closed := gadget.closePair first second hdistinct
  let glued := Source.canonicalMap closed.shape closed.wellFormed
  (glued.faceCount : ℤ) + 5 =
    (original.faceCount : ℤ) +
      2 * Source.ShapeCode.componentSpliceDelta
        gadget.shape gadget.wellFormed
        (gadget.codePort first) (gadget.codePort second) +
      (Source.ShapeCode.gluePairVertexLoss
        gadget.shape gadget.wellFormed
        (gadget.codePort first) (gadget.codePort second)
        (gadget.codePort_ne hdistinct) : ℤ)

/-- For a planar input, the face balance is necessary and sufficient for
planarity after *any* distinct pair closure. -/
theorem closePair_isComponentwiseOuterPlane_iff_faceBalance
    {width : ℕ}
    (gadget : OrderedGadget R d width)
    (first second : Fin width) (hdistinct : first ≠ second)
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (gadget.closePair first second hdistinct).IsComponentwiseOuterPlane ↔
      PairClosureFaceBalance gadget first second hdistinct := by
  exact Source.ShapeCode.gluePair_hasTotalGenus_zero_iff_face_balance
    gadget.shape gadget.wellFormed
    (gadget.codePort first) (gadget.codePort second)
    (gadget.codePort_ne hdistinct) hplanar

/-- The exact face-balance condition on an input-selected pair closure. -/
def AnyWidthPairClosureRequest.IsFaceBalanced
    (request : AnyWidthPairClosureRequest R d) : Prop :=
  PairClosureFaceBalance request.2.val.1
    request.2.val.2.1 request.2.val.2.2 request.2.property

/-- The arbitrary-width request retains the exact tensor contraction
law, independently of the geometric certificate. -/
theorem AnyWidthPairClosureRequest.evaluate_close
    [CommSemiring R]
    (request : AnyWidthPairClosureRequest R d)
    (assignment : Fin (request.1 - 2) → Domain d) :
    request.close.2.evaluate assignment =
      contractBoundaryPair request.2.val.1.evaluate
        request.2.val.2.1 request.2.val.2.2
        (assignment ∘ removeTwoEquivOfDistinct
          request.2.val.2.1 request.2.val.2.2
          request.2.property) := by
  rcases request with ⟨width, ⟨⟨gadget, ⟨first, second⟩⟩,
    hdistinct⟩⟩
  exact evaluate_closePair gadget first second hdistinct assignment

/-- A planar pair-closure request with a certificate of its exact face
balance. Neither proof contributes bytes to the request word. -/
def PlanarFaceBalancedPairClosureRequest (R : Type) (d : ℕ) :=
  { request : AnyWidthPairClosureRequest R d //
    request.2.val.1.IsComponentwiseOuterPlane ∧
      request.IsFaceBalanced }

/-- The bit encoding of pair-closure requests that carry a face-balance certificate. -/
noncomputable def planarFaceBalancedPairClosureRequestBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (PlanarFaceBalancedPairClosureRequest R d) :=
  BitEncoding.restrict
    (anyWidthPairClosureRequestBitEncoding signatureEncoding)
    (fun request =>
      request.2.val.1.IsComponentwiseOuterPlane ∧
        request.IsFaceBalanced)

/-- Face balance is sufficient to return a certified planar gadget. -/
def PlanarFaceBalancedPairClosureRequest.close
    (request : PlanarFaceBalancedPairClosureRequest R d) :
    PlanarAnyWidthGadget R d := by
  refine ⟨request.val.close, ?_⟩
  rcases request with ⟨⟨width, ⟨⟨gadget, ⟨first, second⟩⟩,
      hdistinct⟩⟩, ⟨hplanar, hbalance⟩⟩
  exact (closePair_isComponentwiseOuterPlane_iff_faceBalance
    gadget first second hdistinct hplanar).mpr hbalance

/-- The same general pair-glue TM2 handles certified face-balanced
closures, including nonadjacent pairs, with the same complete-output
polynomial bound. -/
noncomputable def planarFaceBalancedPairClosureProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (PlanarFaceBalancedPairClosureRequest R d)
      (PlanarAnyWidthGadget R d)
      (planarFaceBalancedPairClosureRequestBitEncoding
        signatureEncoding)
      (planarAnyWidthGadgetBitEncoding signatureEncoding) where
  run := PlanarFaceBalancedPairClosureRequest.close
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := PlanarFaceBalancedPairClosureRequest.close)
      (raw := (anyWidthPairClosureProgramRawBacked
        signatureEncoding).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := PlanarFaceBalancedPairClosureRequest.close)
      (raw := (anyWidthPairClosureProgramRawBacked
        signatureEncoding).polytime)
    · intro _; rfl
    · intro _; rfl

/-- The face-balanced closure program closes the request. -/
@[simp] theorem planarFaceBalancedPairClosureProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (request : PlanarFaceBalancedPairClosureRequest R d) :
    (planarFaceBalancedPairClosureProgramRawBacked
      signatureEncoding).run request = request.close := rfl

end SymPlGH.Diagram.OrderedGadget
