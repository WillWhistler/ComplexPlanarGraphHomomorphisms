module

public import SymPlGH.Diagram.OrderedGadgetPlanarAnyWidthOperatorMachine
public import SymPlGH.Diagram.OrderedGadgetPlanarAnyWidthRotationIterateMachine
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Uniform cyclic placement of equality cups

The width-`w` identity row is the self-dual equality cup on `2w` ordered
ports. Placing it next to an arbitrary gadget and rotating the outer
boundary locates the whole cup block at any cyclic position. The two
parameters are unary because they pay for the generated row and the number
of rotation steps. The resulting machine is uniform in both parameters and
the original gadget width.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- Forget the operator reading, retaining all physical gadget bytes. -/
def AnyWidthOperator.asGadget
    (operator : AnyWidthOperator R d) : AnyWidthGadget R d :=
  ⟨operator.1 + operator.1, operator.2⟩

theorem operator_input_encode
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (operator : AnyWidthOperator R d) :
    (prodBitEncoding
      (anyWidthGadgetBitEncoding signatureEncoding)
      unaryNatBitEncoding).encode
        (operator.asGadget, operator.1) =
      (anyWidthOperatorBitEncoding signatureEncoding).encode
        operator := by
  rfl

/-- Erasing the operator reading is a standard machine because the first
framed input component is exactly the desired gadget word. -/
noncomputable def anyWidthOperatorAsGadgetProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthOperator R d) (AnyWidthGadget R d)
      (anyWidthOperatorBitEncoding signatureEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) where
  run := AnyWidthOperator.asGadget
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun operator : AnyWidthOperator R d =>
        (operator.asGadget, operator.1))
      (function := AnyWidthOperator.asGadget)
      (raw := (projectFirst
        (anyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding).outputSize)
    · exact operator_input_encode signatureEncoding
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun operator : AnyWidthOperator R d =>
        (operator.asGadget, operator.1))
      (function := AnyWidthOperator.asGadget)
      (raw := (projectFirst
        (anyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding).polytime)
    · exact operator_input_encode signatureEncoding
    · intro _; rfl

/-- The operator program returns the gadget of an operator. -/
@[simp] theorem anyWidthOperatorAsGadgetProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (operator : AnyWidthOperator R d) :
    (anyWidthOperatorAsGadgetProgramRawBacked
      signatureEncoding).run operator = operator.asGadget :=
  rfl

/-- One standard TM2 prints an arbitrary-width identity row as a plain
open gadget, with no extra unary width field in the output word. -/
noncomputable def anyWidthCupProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program ℕ (AnyWidthGadget R d)
      unaryNatBitEncoding
      (anyWidthGadgetBitEncoding signatureEncoding) :=
  (anyWidthOperatorAsGadgetProgramRawBacked
    signatureEncoding).comp
      (anyWidthIdentityProgramRawBacked signatureEncoding)

/-- The cup program returns the identity gadget of double width. -/
@[simp] theorem anyWidthCupProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (width : ℕ) :
    (anyWidthCupProgramRawBacked signatureEncoding).run width =
      (⟨width + width, identity R d width⟩ : AnyWidthGadget R d) := by
  rfl

/-- Insert a contiguous equality-cup block and choose its cyclic starting
position by a repeated external-boundary rotation. -/
def AnyWidthGadget.cupAt
    (gadget : AnyWidthGadget R d)
    (width turns : ℕ) : AnyWidthGadget R d :=
  AnyWidthGadget.rotateN turns
    (AnyWidthGadget.juxtapose
      (⟨width + width, identity R d width⟩ : AnyWidthGadget R d)
      gadget)

/-- Attaching a cup keeps a gadget componentwise outer plane. -/
theorem AnyWidthGadget.cupAt_isComponentwiseOuterPlane
    (gadget : AnyWidthGadget R d)
    (width turns : ℕ)
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (gadget.cupAt width turns).IsComponentwiseOuterPlane := by
  apply AnyWidthGadget.rotateN_isComponentwiseOuterPlane
  exact AnyWidthGadget.juxtapose_isComponentwiseOuterPlane
    _ gadget (identity_isComponentwiseOuterPlane R d width) hplanar

/-- The exact tensor of a cup placed at a cyclic boundary position. The
first block enforces equality of its row and column tuples. -/
theorem AnyWidthGadget.cupAt_evaluate
    [CommSemiring R]
    (gadget : AnyWidthGadget R d)
    (width turns : ℕ)
    (assignment : Fin ((width + width) + gadget.1) → Domain d) :
    (gadget.cupAt width turns).2.evaluate assignment =
      (if operatorRow width
            ((rotateAssignmentN turns assignment) ∘
              Fin.castAdd gadget.1) =
          operatorColumn width
            ((rotateAssignmentN turns assignment) ∘
              Fin.castAdd gadget.1)
       then 1 else 0) *
        gadget.2.evaluate
          ((rotateAssignmentN turns assignment) ∘
            Fin.natAdd (width + width)) := by
  change
    (((identity R d width).juxtapose gadget.2).rotateExternalN
      turns).evaluate assignment = _
  rw [evaluate_rotateExternalN, evaluate_juxtapose,
    evaluate_identity]

noncomputable abbrev OrderedGadgetAnyWidthCupMachine.gadgetEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :=
  anyWidthGadgetBitEncoding signatureEncoding
open OrderedGadgetAnyWidthCupMachine

noncomputable abbrev cupRequestEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :=
  prodBitEncoding (gadgetEncoding signatureEncoding)
    (prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding)

/-- One standard TM2 places a width-`w` equality cup at any unary-specified
cyclic position of a gadget with arbitrary encoded boundary width. -/
noncomputable def anyWidthCupAtProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthGadget R d × (ℕ × ℕ)) (AnyWidthGadget R d)
      (cupRequestEncoding signatureEncoding)
      (gadgetEncoding signatureEncoding) := by
  let gadgetEnc := gadgetEncoding signatureEncoding
  let pairEnc := prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding
  let getGadget := projectFirst gadgetEnc pairEnc
  let getPair := projectSecond gadgetEnc pairEnc
  let getWidth := (projectFirst unaryNatBitEncoding
    unaryNatBitEncoding).comp getPair
  let getTurns := (projectSecond unaryNatBitEncoding
    unaryNatBitEncoding).comp getPair
  let cup := (anyWidthCupProgramRawBacked signatureEncoding).comp getWidth
  let joined := (anyWidthJuxtaposeProgramRawBacked
    signatureEncoding).comp (cup.fanout getGadget)
  exact ((anyWidthRotateNProgramRawBacked
    signatureEncoding).comp (joined.fanout getTurns)).transport
      (fun input => input.1.cupAt input.2.1 input.2.2)
      (by
        rintro ⟨gadget, width, turns⟩
        simp [AnyWidthGadget.cupAt, getGadget, getPair,
          getWidth, getTurns, cup, joined]
        exact congrArg (AnyWidthGadget.rotateN turns)
          (anyWidthJuxtaposeProgramRawBacked_run
            signatureEncoding
            (⟨width + width, identity R d width⟩ : AnyWidthGadget R d)
            gadget))

/-- The cup-at program attaches a cup. -/
@[simp] theorem anyWidthCupAtProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (gadget : AnyWidthGadget R d)
    (width turns : ℕ) :
    (anyWidthCupAtProgramRawBacked
      signatureEncoding).run (gadget, (width, turns)) =
        gadget.cupAt width turns :=
  rfl

/-- A planar input with unary cup width and cyclic placement count. -/
abbrev PlanarCupAtRequest (R : Type) (d : ℕ) :=
  PlanarAnyWidthGadget R d × (ℕ × ℕ)

/-- The width-`w` equality cup with an erased planarity certificate. -/
def PlanarAnyWidthGadget.cup (width : ℕ) :
    PlanarAnyWidthGadget R d :=
  ⟨⟨width + width, identity R d width⟩,
    identity_isComponentwiseOuterPlane R d width⟩

/-- One standard TM2 prints planar equality cups at every unary width. -/
noncomputable def planarAnyWidthCupProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program ℕ (PlanarAnyWidthGadget R d)
      unaryNatBitEncoding
      (planarAnyWidthGadgetBitEncoding signatureEncoding) where
  run := PlanarAnyWidthGadget.cup
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := PlanarAnyWidthGadget.cup (R := R) (d := d))
      (raw := (anyWidthCupProgramRawBacked
        signatureEncoding).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := PlanarAnyWidthGadget.cup (R := R) (d := d))
      (raw := (anyWidthCupProgramRawBacked
        signatureEncoding).polytime)
    · intro _; rfl
    · intro _; rfl

/-- The planar cup program returns the planar cup. -/
@[simp] theorem planarAnyWidthCupProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (width : ℕ) :
    (planarAnyWidthCupProgramRawBacked
      signatureEncoding).run width =
        PlanarAnyWidthGadget.cup (R := R) (d := d) width :=
  rfl

/-- Planarity is retained by cup placement. -/
def PlanarAnyWidthGadget.cupAt
    (gadget : PlanarAnyWidthGadget R d)
    (width turns : ℕ) : PlanarAnyWidthGadget R d :=
  ⟨gadget.val.cupAt width turns,
    gadget.val.cupAt_isComponentwiseOuterPlane
      width turns gadget.property⟩

/-- Cup placement on planar gadgets has the same exact tensor law as on
their underlying width-carrying gadgets. -/
theorem PlanarAnyWidthGadget.cupAt_evaluate
    [CommSemiring R]
    (gadget : PlanarAnyWidthGadget R d)
    (width turns : ℕ)
    (assignment : Fin ((width + width) + gadget.val.1) → Domain d) :
    (gadget.cupAt width turns).val.2.evaluate assignment =
      (if operatorRow width
            ((rotateAssignmentN turns assignment) ∘
              Fin.castAdd gadget.val.1) =
          operatorColumn width
            ((rotateAssignmentN turns assignment) ∘
              Fin.castAdd gadget.val.1)
       then 1 else 0) *
        gadget.val.2.evaluate
          ((rotateAssignmentN turns assignment) ∘
            Fin.natAdd (width + width)) :=
  gadget.val.cupAt_evaluate width turns assignment

/-- The planar certificate is erased from the request and result words. -/
noncomputable def planarCupAtRequestBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (PlanarCupAtRequest R d) :=
  prodBitEncoding
    (planarAnyWidthGadgetBitEncoding signatureEncoding)
    (prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding)

/-- The same cup-placement machine returns an erased-proof planar gadget. -/
noncomputable def planarAnyWidthCupAtProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (PlanarCupAtRequest R d) (PlanarAnyWidthGadget R d)
      (planarCupAtRequestBitEncoding signatureEncoding)
      (planarAnyWidthGadgetBitEncoding signatureEncoding) where
  run input := input.1.cupAt input.2.1 input.2.2
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun input : PlanarCupAtRequest R d =>
        (input.1.val, input.2))
      (function := fun input : PlanarCupAtRequest R d =>
        input.1.cupAt input.2.1 input.2.2)
      (raw := (anyWidthCupAtProgramRawBacked
        signatureEncoding).outputSize)
    · intro input; rfl
    · intro input; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : PlanarCupAtRequest R d =>
        (input.1.val, input.2))
      (function := fun input : PlanarCupAtRequest R d =>
        input.1.cupAt input.2.1 input.2.2)
      (raw := (anyWidthCupAtProgramRawBacked
        signatureEncoding).polytime)
    · intro input; rfl
    · intro input; rfl

/-- The planar cup-at program attaches a cup. -/
@[simp] theorem planarAnyWidthCupAtProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (gadget : PlanarAnyWidthGadget R d)
    (width turns : ℕ) :
    (planarAnyWidthCupAtProgramRawBacked
      signatureEncoding).run (gadget, (width, turns)) =
        gadget.cupAt width turns :=
  rfl

end SymPlGH.Diagram.OrderedGadget
