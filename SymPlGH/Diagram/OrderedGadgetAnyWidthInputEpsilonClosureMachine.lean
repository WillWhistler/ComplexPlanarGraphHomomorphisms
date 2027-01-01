module

public import SymPlGH.Diagram.OrderedGadgetAnyWidthEpsilonClosureMachine

/-!
# Input-paid epsilon closure

The fixed-epsilon closure machine cannot select an epsilon as the
boundary sort changes. This variant receives the complete two-port
epsilon gadget in its source word. Its predicates check the host width
and epsilon width; they contribute no proof bytes.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

abbrev rawInputEpsilonClosureInput (R : Type) (d : ℕ) :=
  ((AnyWidthGadget R d × AnyWidthGadget R d) × ℕ) × ℕ

/-- Complete host and epsilon codes, a unary survivor width, and a
unary rotation count. The epsilon's arity-two condition is checked by
decoding the already paid complete code. -/
def AnyWidthInputEpsilonClosureRequest (R : Type) (d : ℕ) :=
  {input : rawInputEpsilonClosureInput R d //
    input.1.1.1.1 = input.1.2 + 2 ∧ input.1.1.2.1 = 2}

/-- The bit encoding of requests for the input-paid epsilon closure of an ordered gadget of any
    width. -/
noncomputable def anyWidthInputEpsilonClosureRequestBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (AnyWidthInputEpsilonClosureRequest R d) :=
  BitEncoding.restrict
    (prodBitEncoding
      (prodBitEncoding
        (prodBitEncoding
          (anyWidthGadgetBitEncoding signatureEncoding)
          (anyWidthGadgetBitEncoding signatureEncoding))
        unaryNatBitEncoding)
      unaryNatBitEncoding)
    (fun input => input.1.1.1.1 = input.1.2 + 2 ∧
      input.1.1.2.1 = 2)

noncomputable def rawInputFirstOffsetProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (rawInputEpsilonClosureInput R d)
      (AnyWidthGadget R d × ℕ)
      (prodBitEncoding
        (prodBitEncoding
          (prodBitEncoding
            (anyWidthGadgetBitEncoding signatureEncoding)
            (anyWidthGadgetBitEncoding signatureEncoding))
          unaryNatBitEncoding)
        unaryNatBitEncoding)
      (prodBitEncoding
        (anyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding) := by
  let gadgetEnc := anyWidthGadgetBitEncoding signatureEncoding
  let pairEnc := prodBitEncoding gadgetEnc gadgetEnc
  let packedEnc := prodBitEncoding pairEnc unaryNatBitEncoding
  let first := projectFirst packedEnc unaryNatBitEncoding
  let getPair := (projectFirst pairEnc unaryNatBitEncoding).comp first
  let getHost := (projectFirst gadgetEnc gadgetEnc).comp getPair
  let getEpsilon := (projectSecond gadgetEnc gadgetEnc).comp getPair
  let getRemaining :=
    (projectSecond pairEnc unaryNatBitEncoding).comp first
  let getSteps := projectSecond packedEnc unaryNatBitEncoding
  let rotated := (anyWidthRotateNProgramRawBacked
    signatureEncoding).comp (getHost.fanout getSteps)
  let joined := (anyWidthJuxtaposeProgramRawBacked
    signatureEncoding).comp (rotated.fanout getEpsilon)
  let nextOffset := addUnary.comp
    (getRemaining.fanout
      (constant
        (prodBitEncoding packedEnc unaryNatBitEncoding)
        unaryNatBitEncoding 1))
  exact joined.fanout nextOffset

@[simp] theorem rawInputFirstOffsetProgram_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (host epsilon : AnyWidthGadget R d)
    (remaining steps : ℕ) :
    (rawInputFirstOffsetProgram signatureEncoding).run
      (((host, epsilon), remaining), steps) =
        (host.rotateN steps |>.juxtapose epsilon,
          remaining + 1) := by
  rfl

noncomputable def inputFirstOffsetProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthInputEpsilonClosureRequest R d)
      (AnyWidthOffsetClosureRequest R d)
      (anyWidthInputEpsilonClosureRequestBitEncoding signatureEncoding)
      (anyWidthOffsetClosureRequestBitEncoding signatureEncoding) := by
  let raw := (rawInputFirstOffsetProgram signatureEncoding).restrictInput
    (predicate := fun input : rawInputEpsilonClosureInput R d =>
      input.1.1.1.1 = input.1.2 + 2 ∧ input.1.1.2.1 = 2)
  have hbound : ∀ input : AnyWidthInputEpsilonClosureRequest R d,
      (raw.run input).2 + 1 < (raw.run input).1.1 := by
    rintro ⟨⟨⟨⟨host, epsilon⟩, remaining⟩, steps⟩,
      ⟨hwidth, hepsilon⟩⟩
    change host.1 = remaining + 2 at hwidth
    change epsilon.1 = 2 at hepsilon
    change ((rawInputFirstOffsetProgram signatureEncoding).run
      (((host, epsilon), remaining), steps)).2 + 1 <
      ((rawInputFirstOffsetProgram signatureEncoding).run
        (((host, epsilon), remaining), steps)).1.1
    rw [rawInputFirstOffsetProgram_run]
    change remaining + 1 + 1 < host.1 + epsilon.1
    omega
  exact raw.certifyOutput hbound

@[simp] theorem inputFirstOffsetProgram_run_val
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : AnyWidthInputEpsilonClosureRequest R d) :
    ((inputFirstOffsetProgram signatureEncoding).run input).val =
      (input.val.1.1.1.rotateN input.val.2 |>.juxtapose
        input.val.1.1.2, input.val.1.2 + 1) := by
  change (rawInputFirstOffsetProgram signatureEncoding).run input.val = _
  rcases input.val with ⟨⟨⟨host, epsilon⟩, remaining⟩, steps⟩
  exact rawInputFirstOffsetProgram_run signatureEncoding host epsilon
    remaining steps

end SymPlGH.Diagram.OrderedGadget
