module

public import SymPlGH.Diagram.OrderedGadgetAnyWidthOffsetClosureMachine
public import SymPlGH.Diagram.OrderedGadgetAnyWidthRotationIterateMachine
public import SymPlGH.Diagram.OrderedGadgetAnyWidthMachine

/-!
# Uniform two-join epsilon closure at an input-paid cyclic cut

The complete host gadget is followed by unary survivor width and unary
rotation count. The width equation is checked by the request decoder. One
standard TM2 rotates the host, appends a fixed two-port epsilon gadget,
then closes the final two host ports by two adjacent pair-glue steps.

The machine is purely physical. A separate graded bridge proves the
Koszul coefficient law when the fixed epsilon is an actual palette gadget
with the required signed table and the host has sorted shore certificates.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

abbrev rawEpsilonClosureInput (R : Type) (d : ℕ) :=
  (AnyWidthGadget R d × ℕ) × ℕ

/-- A host of width `remaining+2`, with an input-paid unary survivor
width and unary cyclic rotation count. The equation contributes no bytes. -/
def AnyWidthEpsilonClosureRequest (R : Type) (d : ℕ) :=
  {input : rawEpsilonClosureInput R d //
    input.1.1.1 = input.1.2 + 2}

/-- The bit encoding of requests for the two-join epsilon closure of an ordered gadget of any width
    at a cyclic cut. -/
noncomputable def anyWidthEpsilonClosureRequestBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (AnyWidthEpsilonClosureRequest R d) :=
  BitEncoding.restrict
    (prodBitEncoding
      (prodBitEncoding
        (anyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding)
      unaryNatBitEncoding)
    (fun input => input.1.1.1 = input.1.2 + 2)

noncomputable def rawFirstOffsetProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (epsilon : OrderedGadget R d 2) :
    Program (rawEpsilonClosureInput R d)
      (AnyWidthGadget R d × ℕ)
      (prodBitEncoding
        (prodBitEncoding
          (anyWidthGadgetBitEncoding signatureEncoding)
          unaryNatBitEncoding)
        unaryNatBitEncoding)
      (prodBitEncoding
        (anyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding) := by
  let gadgetEnc := anyWidthGadgetBitEncoding signatureEncoding
  let pairEnc := prodBitEncoding gadgetEnc unaryNatBitEncoding
  let inputEnc := prodBitEncoding pairEnc unaryNatBitEncoding
  let first := projectFirst pairEnc unaryNatBitEncoding
  let getHost := (projectFirst gadgetEnc unaryNatBitEncoding).comp first
  let getRemaining :=
    (projectSecond gadgetEnc unaryNatBitEncoding).comp first
  let getSteps := projectSecond pairEnc unaryNatBitEncoding
  let rotated := (anyWidthRotateNProgramRawBacked
    signatureEncoding).comp (getHost.fanout getSteps)
  let fixedEpsilon := constant inputEnc gadgetEnc
    (⟨2, epsilon⟩ : AnyWidthGadget R d)
  let joined := (anyWidthJuxtaposeProgramRawBacked
    signatureEncoding).comp (rotated.fanout fixedEpsilon)
  let nextOffset := addUnary.comp
    (getRemaining.fanout
      (constant inputEnc unaryNatBitEncoding 1))
  exact joined.fanout nextOffset

@[simp] theorem rawFirstOffsetProgram_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (epsilon : OrderedGadget R d 2)
    (host : AnyWidthGadget R d)
    (remaining steps : ℕ) :
    (rawFirstOffsetProgram signatureEncoding epsilon).run
      ((host, remaining), steps) =
        (host.rotateN steps |>.juxtapose ⟨2, epsilon⟩,
          remaining + 1) := by
  rfl

noncomputable def OrderedGadgetAnyWidthEpsilonClosureMachine.firstOffsetProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (epsilon : OrderedGadget R d 2) :
    Program (AnyWidthEpsilonClosureRequest R d)
      (AnyWidthOffsetClosureRequest R d)
      (anyWidthEpsilonClosureRequestBitEncoding signatureEncoding)
      (anyWidthOffsetClosureRequestBitEncoding signatureEncoding) := by
  let raw := (rawFirstOffsetProgram signatureEncoding epsilon).restrictInput
    (predicate := fun input : rawEpsilonClosureInput R d =>
      input.1.1.1 = input.1.2 + 2)
  have hbound : ∀ input : AnyWidthEpsilonClosureRequest R d,
      (raw.run input).2 + 1 < (raw.run input).1.1 := by
    rintro ⟨⟨⟨host, remaining⟩, steps⟩, hwidth⟩
    change host.1 = remaining + 2 at hwidth
    change ((rawFirstOffsetProgram signatureEncoding epsilon).run
      ((host, remaining), steps)).2 + 1 <
      ((rawFirstOffsetProgram signatureEncoding epsilon).run
        ((host, remaining), steps)).1.1
    rw [rawFirstOffsetProgram_run]
    change remaining + 1 + 1 < host.1 + 2
    omega
  exact raw.certifyOutput hbound
open OrderedGadgetAnyWidthEpsilonClosureMachine

@[simp] theorem firstOffsetProgram_run_val
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (epsilon : OrderedGadget R d 2)
    (input : AnyWidthEpsilonClosureRequest R d) :
    ((firstOffsetProgram signatureEncoding epsilon).run input).val =
      (input.val.1.1.rotateN input.val.2 |>.juxtapose ⟨2, epsilon⟩,
        input.val.1.2 + 1) := by
  change (rawFirstOffsetProgram signatureEncoding epsilon).run
    input.val = _
  rcases input.val with ⟨⟨host, remaining⟩, steps⟩
  exact rawFirstOffsetProgram_run signatureEncoding epsilon host
    remaining steps

private noncomputable def rawSecondOffsetProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (epsilon : OrderedGadget R d 2) :
    Program (AnyWidthEpsilonClosureRequest R d)
      (AnyWidthGadget R d × ℕ)
      (anyWidthEpsilonClosureRequestBitEncoding signatureEncoding)
      (prodBitEncoding
        (anyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding) := by
  let firstClosed :=
    (anyWidthOffsetClosureProgramRawBacked signatureEncoding).comp
      (firstOffsetProgram signatureEncoding epsilon)
  let inputEnc :=
    prodBitEncoding
      (prodBitEncoding
        (anyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding)
      unaryNatBitEncoding
  let getRemaining :=
    ((projectSecond
      (anyWidthGadgetBitEncoding signatureEncoding)
      unaryNatBitEncoding).comp
        (projectFirst
          (prodBitEncoding
            (anyWidthGadgetBitEncoding signatureEncoding)
            unaryNatBitEncoding)
          unaryNatBitEncoding)).restrictInput
            (predicate := fun input : rawEpsilonClosureInput R d =>
              input.1.1.1 = input.1.2 + 2)
  exact firstClosed.fanout getRemaining

private noncomputable def secondOffsetProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (epsilon : OrderedGadget R d 2) :
    Program (AnyWidthEpsilonClosureRequest R d)
      (AnyWidthOffsetClosureRequest R d)
      (anyWidthEpsilonClosureRequestBitEncoding signatureEncoding)
      (anyWidthOffsetClosureRequestBitEncoding signatureEncoding) := by
  let raw := rawSecondOffsetProgram signatureEncoding epsilon
  have hbound : ∀ input : AnyWidthEpsilonClosureRequest R d,
      (raw.run input).2 + 1 < (raw.run input).1.1 := by
    rintro ⟨⟨⟨host, remaining⟩, steps⟩, hwidth⟩
    change host.1 = remaining + 2 at hwidth
    change remaining + 1 < (host.1 + 2) - 2
    omega
  exact raw.certifyOutput hbound

end SymPlGH.Diagram.OrderedGadget
