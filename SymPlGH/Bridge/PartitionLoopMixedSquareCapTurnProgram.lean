module

public import SymPlGH.Bridge.PaletteActual.PaletteActualBoundaryMirrorTurnWord
public import SymPlGH.Bridge.Palette.PaletteFlagGadgetBoundarySide
public import SymPlGH.Core.PartitionLoopPencilAlgebra
public import Mathlib.Tactic
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthVerticalMachine
public import SymPlGH.Diagram.OrderedGadgetPairGlueMachine
public import SymPlGH.Diagram.OrderedGadgetRotationMachine
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Costed width-one mixed-square cap turn

One fixed unit equality cap is placed after a source-paid actual mixed-square
gadget. The adjacent middle ports are joined, and the two remaining ports
are rotated. The output retains a proof of its right-shore boundary word;
neither source nor output certificate contributes bytes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}
variable (palette : Palette F d)

/-- A complete actual operator code whose encoded square width is one. -/
def ActualWidthOneMixedOperator :=
  {operator : ActualPaletteAnyWidthOperator palette // operator.val.1 = 1}

/-- The width and actualness witnesses are erased from the source code. -/
noncomputable def actualWidthOneMixedOperatorBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (ActualWidthOneMixedOperator palette) :=
  BitEncoding.restrict
    (actualPaletteAnyWidthOperatorBitEncoding palette signatureEncoding)
    (fun operator => operator.val.1 = 1)

/-- An actual planar two-port code with the right-shore boundary word. -/
def ActualRightBinaryBoundaryCode :=
  {gadget : OrderedGadget F d 2 //
    gadget.IsComponentwiseOuterPlane ∧
      ∃ cert : PaletteFlagGadget palette gadget,
        cert.typedColour = fun _ : Fin 2 => false}

/-- The right-shore, planarity, and palette proofs have no encoded payload. -/
noncomputable def actualRightBinaryBoundaryBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (ActualRightBinaryBoundaryCode palette) :=
  BitEncoding.restrict (rawBackedBitEncoding signatureEncoding) _

/-- Recover the erased palette and shore certificates from a right-shore
code when a theorem needs the formal-boundary interface. -/
noncomputable def ActualRightBinaryBoundaryCode.toFormalBoundary
    (code : ActualRightBinaryBoundaryCode palette) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) := by
  classical
  let cert := Classical.choose code.property.2
  have hword := Classical.choose_spec code.property.2
  exact ⟨code.val, code.property.1, cert, hword⟩

/-- Read the physical width-one operator as a fixed two-port gadget. -/
def ActualWidthOneMixedOperator.gadget
    (input : ActualWidthOneMixedOperator palette) :
    OrderedGadget F d 2 := by
  rcases input with ⟨⟨⟨width, gadget⟩, _⟩, hwidth⟩
  cases hwidth
  exact gadget

/-- The input's actualness certificate gives the standard mixed shore
word on the extracted two-port gadget. -/
noncomputable def ActualWidthOneMixedOperator.boundary
    (input : ActualWidthOneMixedOperator palette) :
    PaletteFormalBoundary palette
      (PaletteFlagGadget.standardColour 1 1) := by
  classical
  rcases input with ⟨⟨⟨width, gadget⟩, hactual⟩, hwidth⟩
  cases hwidth
  let cert := Classical.choose hactual.2
  have hstandard := Classical.choose_spec hactual.2
  exact ⟨gadget, hactual.1, cert, hstandard⟩

/-- The boundary of a width-one mixed operator has the operator's gadget. -/
@[simp] theorem ActualWidthOneMixedOperator.boundary_gadget
    (input : ActualWidthOneMixedOperator palette) :
    input.boundary.gadget = input.gadget := by
  rcases input with ⟨⟨⟨width, gadget⟩, hactual⟩, hwidth⟩
  cases hwidth
  rfl

/-- The source and extracted gadget have identical raw-backed bytes. -/
theorem actualWidthOneMixedOperator_gadget_encode
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (input : ActualWidthOneMixedOperator palette) :
    (anyWidthGadgetBitEncoding signatureEncoding).encode
        ⟨2, input.gadget⟩ =
      (anyWidthGadgetBitEncoding signatureEncoding).encode
        (rawOperator input.val.val).1 := by
  rcases input with ⟨⟨⟨width, gadget⟩, hactual⟩, hwidth⟩
  cases hwidth
  rfl

/-- Erasing the fixed-width operator wrapper is the identity on its
complete physical gadget word. -/
noncomputable def actualWidthOneMixedGadgetProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (ActualWidthOneMixedOperator palette) (OrderedGadget F d 2)
      (actualWidthOneMixedOperatorBitEncoding palette signatureEncoding)
      (rawBackedBitEncoding signatureEncoding) :=
  Program.ofPolytime _ _
    (ActualWidthOneMixedOperator.gadget palette) (by
      apply PolytimeComputable.transport_encoding
        (inputMap := fun input : ActualWidthOneMixedOperator palette =>
          rawOperator input.val.val)
        (function := ActualWidthOneMixedOperator.gadget palette)
        (raw := (projectFirst
          (anyWidthGadgetBitEncoding signatureEncoding)
          unaryNatBitEncoding).polytime)
      · intro input
        rfl
      · intro input
        have h := actualWidthOneMixedOperator_gadget_encode palette
          signatureEncoding input
        change (anyWidthGadgetBitEncoding signatureEncoding).encode
            (rawOperator input.val.val).1 =
          (anyWidthGadgetBitEncoding signatureEncoding).encode
            ⟨2, input.gadget⟩
        exact h.symm)

/-- The raw output is the literal three-step collar: append the fixed
opposite-shore cap, join ports one and two, and rotate the two survivors. -/
noncomputable def actualWidthOneMixedCapTurnRawProgram
    (caps : ActualEqualityCaps palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (ActualWidthOneMixedOperator palette) (OrderedGadget F d 2)
      (actualWidthOneMixedOperatorBitEncoding palette signatureEncoding)
      (rawBackedBitEncoding signatureEncoding) := by
  let G : BitEncoding (OrderedGadget F d 2) :=
    rawBackedBitEncoding signatureEncoding
  let source := actualWidthOneMixedGadgetProgram palette signatureEncoding
  let cap : Program (ActualWidthOneMixedOperator palette)
      (OrderedGadget F d 2)
      (actualWidthOneMixedOperatorBitEncoding palette signatureEncoding)
      G := constant _ G (caps.cap true).gadget
  let joined := (juxtaposeProgramRawBacked signatureEncoding).comp
    (source.fanout cap)
  let closed :=
    (closePairProgramRawBacked signatureEncoding
      (1 : Fin 4) (2 : Fin 4) (by decide)).comp joined
  exact (rotateExternalProgramRawBacked signatureEncoding).comp closed

/-- The raw cap turn program juxtaposes the input with the caps and turns. -/
@[simp] theorem actualWidthOneMixedCapTurnRawProgram_run
    (caps : ActualEqualityCaps palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (input : ActualWidthOneMixedOperator palette) :
    (actualWidthOneMixedCapTurnRawProgram palette caps
      signatureEncoding).run input =
      ((input.gadget.juxtapose (caps.cap true).gadget).closePair
        (1 : Fin 4) (2 : Fin 4) (by decide)).rotateExternal := by
  rfl

/-- The standard mixed word becomes the uniform right-shore word after
the unit cap turn and cyclic rotation. -/
theorem widthOneCapTurn_word :
    turnWord 1 (PaletteFlagGadget.standardColour 1 1) =
      fun _ : Fin 2 => false := by
  funext port
  fin_cases port <;> decide

/-- The exact proof-carrying boundary represented by the raw cap-turn
machine. The cap is selected by the fixed final output shore. -/
noncomputable def actualWidthOneMixedCapTurnBoundary
    (caps : ActualEqualityCaps palette)
    (input : ActualWidthOneMixedOperator palette) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) := by
  let boundary : ActualWordBoundary palette 2 :=
    ⟨PaletteFlagGadget.standardColour 1 1, input.boundary⟩
  let turned := boundary.turnRotate caps
  have hword : turned.word = fun _ : Fin 2 => false := by
    rw [boundary.turnRotate_word caps]
    exact widthOneCapTurn_word
  exact turned.diagram.relabelColour hword

private theorem formalBoundary_gadget_relabelColour
    {word newWord : Fin 2 → Bool}
    (boundary : PaletteFormalBoundary palette word)
    (hword : word = newWord) :
    (boundary.relabelColour hword).gadget = boundary.gadget := by
  cases hword
  rfl

private theorem formalBoundary_gadget_turnLastByCap_two
    {word : Fin 2 → Bool}
    (host : PaletteFormalBoundary palette word)
    (cap : PaletteFormalBoundary palette
      (fun _ : Fin 2 => !word (Fin.last 1))) :
    (host.turnLastByCap cap).gadget =
      (host.gadget.juxtapose cap.gadget).closePair
        (1 : Fin 4) (2 : Fin 4) (by decide) := by
  unfold PaletteFormalBoundary.turnLastByCap
  rw [formalBoundary_gadget_relabelColour]
  unfold PaletteFormalBoundary.attachEqualityCapLast
  unfold PaletteFormalBoundary.closeAdjacentCanonical
  rw [formalBoundary_gadget_relabelColour]
  rfl

theorem actualWidthOneMixedCapTurnBoundary_gadget
    (caps : ActualEqualityCaps palette)
    (input : ActualWidthOneMixedOperator palette) :
    (actualWidthOneMixedCapTurnBoundary palette caps input).gadget =
      ((input.gadget.juxtapose (caps.cap true).gadget).closePair
        (1 : Fin 4) (2 : Fin 4) (by decide)).rotateExternal := by
  have hsource := input.boundary_gadget palette
  unfold actualWidthOneMixedCapTurnBoundary
  rw [formalBoundary_gadget_relabelColour]
  change ((input.boundary.turnLastByCap
      (caps.cap (PaletteFlagGadget.standardColour 1 1
        (Fin.last 1)))).rotate).gadget = _
  change ((input.boundary.turnLastByCap (caps.cap true)).rotate).gadget = _
  change (input.boundary.turnLastByCap (caps.cap true)).gadget.rotateExternal = _
  have hturn := formalBoundary_gadget_turnLastByCap_two
    palette input.boundary (caps.cap true)
  rw [hsource] at hturn
  exact congrArg OrderedGadget.rotateExternal hturn

/-- A standard two-tape program prints the complete actual right-shore
binary gadget. The fixed cap's code is compiled into this fixed-palette
machine; the mixed operator's complete code is supplied as input. -/
noncomputable def actualWidthOneMixedCapTurnProgram
    (caps : ActualEqualityCaps palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (ActualWidthOneMixedOperator palette)
      (ActualRightBinaryBoundaryCode palette)
      (actualWidthOneMixedOperatorBitEncoding palette signatureEncoding)
      (actualRightBinaryBoundaryBitEncoding palette signatureEncoding) :=
  (actualWidthOneMixedCapTurnRawProgram palette caps
    signatureEncoding).certifyOutput (fun input => by
      let right := actualWidthOneMixedCapTurnBoundary palette caps input
      have h := actualWidthOneMixedCapTurnBoundary_gadget
        palette caps input
      rw [actualWidthOneMixedCapTurnRawProgram_run]
      rw [← h]
      exact ⟨right.planar, ⟨right.cert, right.word⟩⟩)

/-- The cap turn program juxtaposes the input with the caps and turns. -/
@[simp] theorem actualWidthOneMixedCapTurnProgram_run_val
    (caps : ActualEqualityCaps palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (input : ActualWidthOneMixedOperator palette) :
    ((actualWidthOneMixedCapTurnProgram palette caps
      signatureEncoding).run input).val =
      ((input.gadget.juxtapose (caps.cap true).gadget).closePair
        (1 : Fin 4) (2 : Fin 4) (by decide)).rotateExternal := by
  exact actualWidthOneMixedCapTurnRawProgram_run
    palette caps signatureEncoding input

end SymPlGH.Bridge
