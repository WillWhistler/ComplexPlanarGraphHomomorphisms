module

public import SymPlGH.Diagram.OrderedGadgetPairGlueMachine
public import SymPlGH.Diagram.OrderedGadgetAdjacentPairPlanarity
public import SymPlGH.Diagram.OrderedGadgetBinary
public import SymPlGH.Diagram.OrderedGadgetAnyWidthMachine

/-!
# Planarity-safe pair closure at an input-selected width

Pair closure of arbitrary distinct boundary ports need not preserve planarity.
The request below certifies either three consecutive positions in the
canonical boundary cycle, or the ordered pair of a two-port boundary. Its
proof carries no bytes: the machine is the uniform pair-glue TM2.
The input gadget's planarity remains a separate hypothesis.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- A sufficient local condition for closing the requested ports while
preserving componentwise outer-planarity. The two-port case uses the
separate two-cycle theorem, since there is no third boundary port. -/
def AnyWidthPairClosureRequest.IsPlanaritySafe
    (request : AnyWidthPairClosureRequest R d) : Prop :=
  (∃ third : Fin request.1,
    third ≠ request.2.val.2.1 ∧
    third ≠ request.2.val.2.2 ∧
    (finRotate request.1).symm request.2.val.2.1 = third ∧
    (finRotate request.1).symm request.2.val.2.2 =
      request.2.val.2.1) ∨
  (∃ hwidth : request.1 = 2,
    Fin.cast hwidth request.2.val.2.1 = 0 ∧
    Fin.cast hwidth request.2.val.2.2 = 1)

/-- A closure request with an erased certificate of safe adjacency. -/
def AnyWidthAdjacentPairClosureRequest (R : Type) (d : ℕ) :=
  { request : AnyWidthPairClosureRequest R d //
    request.IsPlanaritySafe }

/-- The certified request has precisely the bytes of the underlying
variable-width request. -/
noncomputable def anyWidthAdjacentPairClosureRequestBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (AnyWidthAdjacentPairClosureRequest R d) :=
  BitEncoding.restrict
    (anyWidthPairClosureRequestBitEncoding signatureEncoding)
    AnyWidthPairClosureRequest.IsPlanaritySafe

/-- Close the requested ports, retaining the width in the result type. -/
def AnyWidthAdjacentPairClosureRequest.close
    (request : AnyWidthAdjacentPairClosureRequest R d) :
    AnyWidthGadget R d :=
  request.val.close

/-- A safe adjacent closure preserves planarity of its input gadget. -/
theorem AnyWidthPairClosureRequest.close_isComponentwiseOuterPlane
    (request : AnyWidthPairClosureRequest R d)
    (hsafe : request.IsPlanaritySafe)
    (hplanar : request.2.val.1.IsComponentwiseOuterPlane) :
    request.close.IsComponentwiseOuterPlane := by
  rcases request with ⟨width, ⟨⟨gadget, ⟨first, second⟩⟩, hdistinct⟩⟩
  rcases hsafe with htriple | hbinary
  · rcases htriple with
      ⟨third, hthirdFirst, hthirdSecond, hfirst, hsecond⟩
    exact gadget.closePair_adjacent_isComponentwiseOuterPlane
      first second third hdistinct hthirdFirst hthirdSecond
      hfirst hsecond hplanar
  · rcases hbinary with ⟨hwidth, hfirst, hsecond⟩
    change width = 2 at hwidth
    subst width
    simp only [Fin.cast_refl] at hfirst hsecond
    change first = 0 at hfirst
    change second = 1 at hsecond
    subst first
    subst second
    exact gadget.closePair_binary_isComponentwiseOuterPlane hplanar

/-- The certificate exposes the planarity law without unpacking the
request's width, ports or proof. -/
theorem AnyWidthAdjacentPairClosureRequest.close_isComponentwiseOuterPlane
    (request : AnyWidthAdjacentPairClosureRequest R d)
    (hplanar : request.val.2.val.1.IsComponentwiseOuterPlane) :
    request.close.IsComponentwiseOuterPlane :=
  request.val.close_isComponentwiseOuterPlane request.property hplanar

/-- A single standard polynomial-time TM2 closes certified adjacent ports
at every encoded boundary width, with a complete output-size bound. -/
noncomputable def anyWidthAdjacentPairClosureProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthAdjacentPairClosureRequest R d)
      (AnyWidthGadget R d)
      (anyWidthAdjacentPairClosureRequestBitEncoding signatureEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) where
  run := AnyWidthAdjacentPairClosureRequest.close
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := AnyWidthAdjacentPairClosureRequest.close)
      (raw :=
        (anyWidthPairClosureProgramRawBacked signatureEncoding).outputSize)
    · intro request
      rfl
    · intro request
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := AnyWidthAdjacentPairClosureRequest.close)
      (raw :=
        (anyWidthPairClosureProgramRawBacked signatureEncoding).polytime)
    · intro request
      rfl
    · intro request
      rfl

/-- The adjacent pair closure program closes the request. -/
@[simp] theorem anyWidthAdjacentPairClosureProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (request : AnyWidthAdjacentPairClosureRequest R d) :
    (anyWidthAdjacentPairClosureProgramRawBacked
      signatureEncoding).run request = request.close := rfl

end SymPlGH.Diagram.OrderedGadget
