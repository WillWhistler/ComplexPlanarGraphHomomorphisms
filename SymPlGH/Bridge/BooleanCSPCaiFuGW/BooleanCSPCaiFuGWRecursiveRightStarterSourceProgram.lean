module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRecursiveRightStarterPaidValue
public import SymPlGH.Bridge.PartitionLoopMixedSquareCapTurnProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentTwoPortBoxShape
public import SymPlGH.Diagram.OrderedGadgetMachine
public import SymPlGH.Diagram.OrderedGadgetRotationMachine
public import SymPlGH.Diagram.OrderedGadgetPairGlueMachine
public import SymPlGH.Complexity.Structured.Constant

/-!
# Costed physical right-shore recursive starter

From a unary marker list, a standard TM2 prints a capped vertical power of
the actual one-wire transfer. A second standard TM2 rotates the powered
boundary, appends the named right binary generator, glues the two ordered
middle ports, and rotates the surviving boundary. The output retains its
actual right-shore palette certificate and literal complete physical code.
For equality degrees three and four its ordered tensor is `(G * Bₖ)^i * G`.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
variable {K : Type} [Field K]

/-- The polynomial-time program sending `input` to `(actualWidthOneRightStarterRawBoundary palette
    G input).gadget`. -/
noncomputable def actualWidthOneRightStarterRawProgram
    (palette : Palette K 2)
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity)) :
    Program (ActualWidthOneMixedOperator palette)
      (OrderedGadget K 2 2)
      (actualWidthOneMixedOperatorBitEncoding palette signatureEncoding)
      (rawBackedBitEncoding signatureEncoding) := by
  let U := actualWidthOneMixedOperatorBitEncoding palette signatureEncoding
  let R := rawBackedBitEncoding (n := 2) signatureEncoding
  let host := constant U R G.gadget
  let box := actualWidthOneMixedGadgetProgram palette signatureEncoding
  let rot := rotateExternalProgramRawBacked (n := 2) signatureEncoding
  let joined := (juxtaposeProgramRawBacked signatureEncoding).comp
    ((rot.comp host).fanout (rot.comp box))
  let closed := (closePairProgramRawBacked signatureEncoding
    (1 : Fin 4) (2 : Fin 4) (by decide)).comp joined
  exact rot.comp closed

/-- A mixed width-one operator as a fixed-width operator. -/
def ActualWidthOneMixedOperator.toFixed
    {palette : Palette K 2}
    (input : ActualWidthOneMixedOperator palette) :
    ActualPaletteFixedWidthOperator palette 1 := by
  rcases input with ⟨⟨⟨width, gadget⟩, hactual⟩, hwidth⟩
  cases hwidth
  exact ⟨gadget, hactual⟩

private theorem recolor_gadget {palette : Palette K 2} {n : ℕ}
    {word newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word) (h : word = newWord) :
    (diagram.relabelColour h).gadget = diagram.gadget := by
  cases h
  rfl

/-- The right starter boundary of a width-one operator. -/
noncomputable def actualWidthOneRightStarterRawBoundary
    (palette : Palette K 2)
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (input : ActualWidthOneMixedOperator palette) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  (((G.rotate.juxtapose input.boundary.rotate).closeAdjacentCanonical
      (1 : Fin 4) (2 : Fin 4) (0 : Fin 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).rotate).relabelColour (by
        funext i
        fin_cases i <;> decide)

/-- The raw right starter program computes the gadget of the raw right starter boundary. -/
theorem actualWidthOneRightStarterRawProgram_run
    (palette : Palette K 2)
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (input : ActualWidthOneMixedOperator palette) :
    (actualWidthOneRightStarterRawProgram palette G signatureEncoding).run input =
      (actualWidthOneRightStarterRawBoundary palette G input).gadget := by
  rcases input with ⟨⟨⟨width, gadget⟩, hactual⟩, hwidth⟩
  cases hwidth
  simp only [actualWidthOneRightStarterRawProgram,
    juxtaposeProgramRawBacked, rotateExternalProgramRawBacked,
    actualWidthOneMixedGadgetProgram]
  simp only [actualWidthOneRightStarterRawBoundary, recolor_gadget,
    PaletteFormalBoundary.closeAdjacentCanonical,
    PaletteFormalBoundary.closeAdjacent,
    PaletteFormalBoundary.rotate]
  rfl

/-- A costed physical join whose output retains the actual right-boundary
certificate and the original palette labels. -/
noncomputable def actualWidthOneRightStarterCodeProgram
    (palette : Palette K 2)
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity)) :
    Program (ActualWidthOneMixedOperator palette)
      (ActualRightBinaryBoundaryCode palette)
      (actualWidthOneMixedOperatorBitEncoding palette signatureEncoding)
      (actualRightBinaryBoundaryBitEncoding palette signatureEncoding) := by
  let raw := actualWidthOneRightStarterRawProgram palette G signatureEncoding
  have hcert (input : ActualWidthOneMixedOperator palette) :
      raw.run input ∈ {gadget : OrderedGadget K 2 2 |
        gadget.IsComponentwiseOuterPlane ∧
          ∃ cert : PaletteFlagGadget palette gadget,
            cert.typedColour = fun _ : Fin 2 => false} := by
    rw [actualWidthOneRightStarterRawProgram_run]
    exact ⟨(actualWidthOneRightStarterRawBoundary palette G input).planar,
      ⟨(actualWidthOneRightStarterRawBoundary palette G input).cert,
        (actualWidthOneRightStarterRawBoundary palette G input).word⟩⟩
  exact raw.certifyOutput hcert

/-- The width-one right starter code program writes the right starter code. -/
theorem actualWidthOneRightStarterCodeProgram_run_val
    (palette : Palette K 2)
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (input : ActualWidthOneMixedOperator palette) :
    ((actualWidthOneRightStarterCodeProgram palette G signatureEncoding).run input).val =
      (actualWidthOneRightStarterRawBoundary palette G input).gadget := by
  exact actualWidthOneRightStarterRawProgram_run palette G signatureEncoding input

set_option maxHeartbeats 700000 in
private theorem rawBoundary_attachLast_value
    (palette : Palette K 2)
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (input : ActualWidthOneMixedOperator palette)
    (assignment : Fin 2 → Fin 2) :
    (actualWidthOneRightStarterRawBoundary palette G input).sourceValue assignment =
      (G.rotate.attachTwoPortAtLast input.boundary.rotate
        (by decide)).sourceValue assignment := by
  rcases input with ⟨⟨⟨width, gadget⟩, hactual⟩, hwidth⟩
  cases hwidth
  unfold actualWidthOneRightStarterRawBoundary
  rw [PaletteFormalBoundary.sourceValue_relabelColour]
  unfold PaletteFormalBoundary.attachTwoPortAtLast
    PaletteFormalBoundary.attachTwoPortAtLastRaw
  rfl

private theorem widthOneInput_boundary_eq_formal
    (palette : Palette K 2)
    (input : ActualWidthOneMixedOperator palette) :
    input.boundary = actualWidthOneFormalBoundary input.toFixed := by
  rcases input with ⟨⟨⟨width, gadget⟩, hactual⟩, hwidth⟩
  cases hwidth
  rfl

private theorem rotate_two_sourceValue
    {palette : Palette K 2} {word : Fin 2 → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (assignment : Fin 2 → Fin 2) :
    diagram.rotate.sourceValue assignment =
      diagram.rotateBack.sourceValue assignment := by
  rw [PaletteFormalBoundary.sourceValue_rotateBack]
  rw [PaletteFormalBoundary.sourceValue_rotate]
  change diagram.gadget.evaluate (assignment ∘ finRotate 2) =
    diagram.gadget.evaluate (assignment ∘ (finRotate 2).symm)
  have h : (finRotate 2).symm = finRotate 2 := by
    ext i
    fin_cases i <;> rfl
  rw [h]

/-- The raw right starter boundary has the values of the powered right starter. -/
theorem actualWidthOneRightStarterRawBoundary_value
    (palette : Palette K 2)
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (input : ActualWidthOneMixedOperator palette)
    (assignment : Fin 2 → Fin 2) :
    (actualWidthOneRightStarterRawBoundary palette G input).sourceValue assignment =
      (actualWidthOneRightPoweredStarter G input.toFixed).sourceValue assignment := by
  rw [rawBoundary_attachLast_value]
  unfold actualWidthOneRightPoweredStarter PaletteFormalBoundary.attachTwoPortAtFirst
  simp only [PaletteFormalBoundary.sourceValue_relabelColour]
  rw [PaletteFormalBoundary.sourceValue_attachTwoPortAtLast]
  rw [PaletteFormalBoundary.sourceValue_attachTwoPortAtLast]
  unfold PaletteFormalBoundary.twoPortLastContract
  apply Finset.sum_congr rfl
  intro z _
  rw [rotate_two_sourceValue G]
  rw [← widthOneInput_boundary_eq_formal palette input]
  rw [rotate_two_sourceValue input.boundary]

/-- Converting a width-one mixed operator to a fixed-width operator and back to any width gives the
    original operator. -/
theorem ActualWidthOneMixedOperator.toFixed_asAnyWidth
    (palette : Palette K 2)
    (input : ActualWidthOneMixedOperator palette) :
    input.toFixed.asAnyWidth = input.val := by
  rcases input with ⟨⟨⟨width, gadget⟩, hactual⟩, hwidth⟩
  cases hwidth
  rfl

private theorem actualFixedWidthOne_asAnyWidth_injective
    (palette : Palette K 2) :
    Function.Injective
      (ActualPaletteFixedWidthOperator.asAnyWidth
        (palette := palette) (width := 1)) := by
  intro first second h
  rcases first with ⟨first, hfirst⟩
  rcases second with ⟨second, hsecond⟩
  cases h
  rfl

/-- The source-paid program printing the powers of a width-one operator. -/
noncomputable def actualFixedPowerWidthOneProgram
    (palette : Palette K 2)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (entry : ActualPaletteFixedWidthOperator palette 1) :
    Program (List Unit) (ActualWidthOneMixedOperator palette)
      (listBitEncoding unitBitEncoding)
      (actualWidthOneMixedOperatorBitEncoding palette signatureEncoding) := by
  let A := actualPaletteAnyWidthOperatorBitEncoding palette signatureEncoding
  let power := actualFixedPowerProgram palette signatureEncoding 1 entry
  let second := (projectSecond unaryNatBitEncoding A).comp power
  have hwidth (markers : List Unit) : (second.run markers).val.1 = 1 := by
    obtain ⟨result, hrun, _⟩ :=
      actualFixedPowerProgram_exact palette signatureEncoding 1 entry markers
    change (power.run markers).2.val.1 = 1
    rw [hrun]
    rfl
  exact second.certifyOutput hwidth

/-- The width-one power program produces an operator whose matrix is the power of the entry matrix. -/
theorem actualFixedPowerWidthOneProgram_result
    (palette : Palette K 2)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (entry : ActualPaletteFixedWidthOperator palette 1)
    (markers : List Unit) :
    ∃ result : ActualPaletteFixedWidthOperator palette 1,
      ((actualFixedPowerWidthOneProgram palette signatureEncoding entry).run
        markers).toFixed = result ∧
      result.val.operatorMatrix = entry.val.operatorMatrix ^ markers.length := by
  obtain ⟨result, hrun, hmatrix⟩ :=
    actualFixedPowerProgram_exact palette signatureEncoding 1 entry markers
  refine ⟨result, ?_, hmatrix⟩
  apply Subtype.ext
  let input := (actualFixedPowerWidthOneProgram palette signatureEncoding entry).run markers
  have hinput : input.val = result.asAnyWidth := by
    change ((actualFixedPowerProgram palette signatureEncoding 1 entry).run markers).2 = _
    rw [hrun]
  have hfixed := input.toFixed_asAnyWidth palette
  rw [hinput] at hfixed
  exact congrArg Subtype.val
    (actualFixedWidthOne_asAnyWidth_injective palette hfixed)

/-- The program printing the right starters of the powers of a width-one operator. -/
noncomputable def actualWidthOneRightStarterPowerProgram
    (palette : Palette K 2)
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (entry : ActualPaletteFixedWidthOperator palette 1) :
    Program (List Unit) (ActualRightBinaryBoundaryCode palette)
      (listBitEncoding unitBitEncoding)
      (actualRightBinaryBoundaryBitEncoding palette signatureEncoding) :=
  (actualWidthOneRightStarterCodeProgram palette G signatureEncoding).comp
    (actualFixedPowerWidthOneProgram palette signatureEncoding entry)

/-- The value of the gadget printed by the right starter power program is the corresponding power
    of the one-wire transfer applied to the start. -/
theorem actualWidthOneRightStarterPowerProgram_value
    (palette : Palette K 2)
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (entry : ActualPaletteFixedWidthOperator palette 1)
    (markers : List Unit) (u v : Fin 2) :
    ((actualWidthOneRightStarterPowerProgram palette G signatureEncoding entry).run
      markers).toFormalBoundary.sourceValue ![u,v] =
      ((show Matrix (Fin 2) (Fin 2) K from
          fun row column =>
            (entry.val.operatorMatrix ^ markers.length) ![column] ![row]) *
        actualRightStarterGMatrix G) u v := by
  obtain ⟨result, hresult, hmatrix⟩ :=
    actualFixedPowerWidthOneProgram_result palette signatureEncoding entry markers
  let input := (actualFixedPowerWidthOneProgram palette signatureEncoding entry).run markers
  have hcode :
      ((actualWidthOneRightStarterPowerProgram palette G signatureEncoding entry).run
        markers).val =
        (actualWidthOneRightStarterRawBoundary palette G input).gadget := by
    exact actualWidthOneRightStarterCodeProgram_run_val palette G signatureEncoding input
  change ((actualWidthOneRightStarterPowerProgram palette G signatureEncoding entry).run
      markers).val.evaluate ![u,v] = _
  rw [hcode]
  change (actualWidthOneRightStarterRawBoundary palette G input).sourceValue
    ![u,v] = _
  rw [actualWidthOneRightStarterRawBoundary_value]
  rw [hresult]
  rw [actualWidthOneRightPoweredStarter_value]
  simp only [hmatrix]

/-- The degree-four right starter power boundary on `markers` is `(G * B) ^ markers.length * G`,
    with `G` the generator and `B` the degree-four recursive `B` matrix. -/
theorem guoWilliamsFourRightStarterPowerProgram_value (a b : K)
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (markers : List Unit) (u v : Fin 2) :
    ((actualWidthOneRightStarterPowerProgram (guoWilliamsF2Palette a b)
      (guoWilliamsF2GeneratorBoundary a b) signatureEncoding
      (guoWilliamsFourRecursiveTransfer a b)).run
        markers).toFormalBoundary.sourceValue ![u,v] =
      (((guoWilliamsGenerator a b *
          guoWilliamsFourRecursiveBMatrix a b) ^ markers.length) *
        guoWilliamsGenerator a b) u v := by
  rw [actualWidthOneRightStarterPowerProgram_value]
  rw [guoWilliamsFourRightPower_matrix,
    guoWilliamsGeneratorBoundary_rightMatrix]

end SymPlGH.Bridge
