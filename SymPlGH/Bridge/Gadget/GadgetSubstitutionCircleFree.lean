module

public import SymPlGH.Bridge.Gadget.GadgetSubstitutionFamily
public import SymPlGH.Bridge.Challenge.ChallengePaletteClosedInsertion
public import SymPlGH.Bridge.Challenge.ChallengePaletteInsertionBoundary
public import SymPlGH.Diagram.CodeGlueFoldBipartite

/-!
# Free circles under certified palette substitution

An interface glue creates a free circle exactly when its two selected
boundary flags already form a vertexless strand. The boundary-end
certificate used for colour-safe palette insertion excludes this case at
every step. This module records the exact circle count, including any free
circles already present in the replacement gadget.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode.InterfaceCode

/-- A certified interface step cannot close a vertexless strand. -/
theorem BipartiteBoundaryCertificate.step_circles
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1))
    (colour : Fin input.code.vertexCount → Bool)
    (boundaryColour : Fin input.code.boundaryCount → Bool)
    (hcertificate : input.BipartiteBoundaryCertificate
      colour boundaryColour) :
    input.step.code.circles = input.code.circles := by
  have hleft := hcertificate.2.1 input.leftLastIndex
  have hsemantic :=
    (ShapeCode.boundaryEndColour_iff_structuralDiagram
      input.code input.wellFormed colour input.leftLastIndex
      (boundaryColour input.leftLastIndex)).mp hleft
  have hopen : input.code.pairing
      (input.code.boundaryFlag input.leftLastIndex) ≠
      input.code.boundaryFlag input.rightLastIndex :=
    hsemantic.not_pairing_boundaryFlag
      (input.code.structuralDiagram input.wellFormed)
      colour input.leftLastIndex input.rightLastIndex
      (boundaryColour input.leftLastIndex)
  change (input.code.gluePair input.wellFormed
    input.leftLastIndex input.rightLastIndex
    input.leftLastIndex_ne_rightLastIndex).circles = _
  rw [ShapeCode.gluePair_circles, ite_eq_right hopen]

/-- Closing a certified interface preserves the initial free-circle count. -/
theorem BipartiteBoundaryCertificate.glueInterface_circles
    {outerBoundaryCount : ℕ} (interfaceArity : ℕ) :
    ∀ (input : InterfaceCode outerBoundaryCount interfaceArity)
      (colour : Fin input.code.vertexCount → Bool)
      (boundaryColour : Fin input.code.boundaryCount → Bool),
      input.BipartiteBoundaryCertificate colour boundaryColour →
      input.glueInterface.circles = input.code.circles := by
  induction interfaceArity with
  | zero =>
      intro input colour boundaryColour hcertificate
      rfl
  | succ n ih =>
      intro input colour boundaryColour hcertificate
      calc
        input.glueInterface.circles =
            input.step.glueInterface.circles := rfl
        _ = input.step.code.circles :=
          ih input.step colour
            (stepBoundaryColour input boundaryColour)
            (hcertificate.step input colour boundaryColour)
        _ = input.code.circles :=
          hcertificate.step_circles input colour boundaryColour

end SymPlGH.Diagram.ShapeCode.InterfaceCode

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.LabelledCode

/-- Exact circle count for oriented insertion when its prepared interface
has a physical boundary-end certificate. -/
theorem insertOrientedDependent_circles_of_certificate
    (input : ValidOrientedInsertionInputDependent (fun _ => Bool × ℕ))
    (colour : Fin
      (prepareOrientedInsertionDependent input).shapeInput.input.code.vertexCount → Bool)
    (boundaryColour : Fin
      (prepareOrientedInsertionDependent input).shapeInput.input.code.boundaryCount → Bool)
    (hcertificate :
      (prepareOrientedInsertionDependent input).shapeInput.input.BipartiteBoundaryCertificate
        colour boundaryColour) :
    (insertOrientedDependent input).shape.circles =
      input.host.shape.circles + input.gadget.shape.circles := by
  let prepared := (prepareOrientedInsertionDependent input).shapeInput.input
  have hclosed :=
    hcertificate.glueInterface_circles
      (input.host.shape.arity input.removed)
      prepared colour boundaryColour
  calc
    (insertOrientedDependent input).shape.circles =
        prepared.glueInterface.circles := rfl
    _ = prepared.code.circles := hclosed
    _ = input.host.shape.circles + input.gadget.shape.circles := by
      change ((input.host.shape.exciseVertex input.hostWellFormed
        input.removed).disjointUnion
          input.gadget.shape.reverseBoundary).circles = _
      simp [ShapeCode.reverseBoundary]

/-- The actual palette colours supply the circle-free interface
certificate whenever all cut and gadget legs reach physical vertices on
opposite shores. Existing circles inside either input remain counted. -/
theorem insertOrientedDependent_circles_of_cutColours
    {K : Type} {d : ℕ} (palette : Palette K d)
    (input : ValidOrientedInsertionInputDependent (fun _ => Bool × ℕ))
    (hhost : PaletteColorConsistent palette input.host)
    (hgadget : PaletteColorConsistent palette input.gadget)
    (side : Bool)
    (hostColour :
      Fin (exciseDependent input.hostExcision).shape.boundaryCount → Bool)
    (hhostBoundary : BoundaryColoured
      (exciseDependent input.hostExcision) hostColour)
    (hcut : ∀ port : Fin (input.host.shape.arity input.removed),
      hostColour
        (Fin.natAdd input.host.shape.boundaryCount port) ≠ side)
    (hgadgetBoundary : BoundaryMeetsSide input.gadget side) :
    (insertOrientedDependent input).shape.circles =
      input.host.shape.circles + input.gadget.shape.circles := by
  have hcutConsistent : PaletteColorConsistent palette
      (exciseDependent input.hostExcision) :=
    PaletteColorConsistent.exciseDependent palette
      input.hostExcision hhost
  have hreverseConsistent : PaletteColorConsistent palette
      (reverseBoundaryDependent input.gadget) :=
    PaletteColorConsistent.reverseBoundaryDependent palette
      input.gadget hgadget
  have hpreparedConsistent : PaletteColorConsistent palette
      (preparedOrientedUnionDependent input) :=
    PaletteColorConsistent.disjointUnionDependent palette
      (exciseDependent input.hostExcision)
      (reverseBoundaryDependent input.gadget)
      hcutConsistent hreverseConsistent
  let boundaryColour :=
    preparedInsertionBoundaryColour input hostColour (fun _ => side)
  have hboundary := preparedInsertionBoundaryColour_valid
    input hostColour (fun _ => side) hhostBoundary hgadgetBoundary
  have hopposite := preparedInsertionBoundaryColour_opposite_const
    input hostColour side hcut
  have hcertificate :
      (prepareOrientedInsertionDependent input).shapeInput.input.BipartiteBoundaryCertificate
        (fun vertex =>
          ((prepareOrientedInsertionDependent input).signatureCode vertex).1)
        boundaryColour :=
    ⟨hpreparedConsistent.2, hboundary, hopposite⟩
  exact insertOrientedDependent_circles_of_certificate
    input _ boundaryColour hcertificate

/-- A closed bipartite host exposes vertex-ended opposite-shore legs
when a vertex is excised. Inserting an actual same-shore gadget therefore
adds exactly its pre-existing free circles and none at the interface. -/
theorem insertOrientedDependent_circles_closedHost
    {K : Type} {d : ℕ} (palette : Palette K d)
    (input : ValidOrientedInsertionInputDependent (fun _ => Bool × ℕ))
    (hhost : PaletteColorConsistent palette input.host)
    (hgadget : PaletteColorConsistent palette input.gadget)
    (hclosed : input.host.shape.boundaryCount = 0)
    (hgadgetBoundary : BoundaryMeetsSide input.gadget
      (input.host.signatureCode input.removed).1) :
    (insertOrientedDependent input).shape.circles =
      input.host.shape.circles + input.gadget.shape.circles := by
  let side := (input.host.signatureCode input.removed).1
  let hostColour :
      Fin (exciseDependent input.hostExcision).shape.boundaryCount → Bool :=
    fun _ => !side
  have hhostBoundary : BoundaryColoured
      (exciseDependent input.hostExcision) hostColour :=
    exciseDependent_boundaryColoured_of_closed
      input.hostExcision hclosed hhost.2
  have hcut : ∀ port : Fin (input.host.shape.arity input.removed),
      hostColour
        (Fin.natAdd input.host.shape.boundaryCount port) ≠ side := by
    intro port
    exact Bool.not_ne_self side
  exact insertOrientedDependent_circles_of_cutColours
    palette input hhost hgadget side hostColour
    hhostBoundary hcut hgadgetBoundary

/-- Each certified replacement in the fixed-palette elimination has no
new circle at the glued interface. The only possible increment is the
circle count already present in the chosen physical replacement gadget. -/
theorem ClosedPalettePlaneCode.replaceForeign_circles
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    (host.replaceForeign P newLeft newRight
      family removed hforeign).code.shape.circles =
      host.code.shape.circles +
        (host.replacement P newLeft newRight
          family removed hforeign).gadget.shape.circles := by
  let input := host.replacementInput P newLeft newRight
    family removed hforeign
  let replacement := host.replacement P newLeft newRight
    family removed hforeign
  have hgadget := host.replacement_extendedPlane
    P newLeft newRight family removed hforeign
  change (insertOrientedDependent input).shape.circles = _
  exact insertOrientedDependent_circles_closedHost
    (P.palette.extend newLeft newRight) input
    host.plane.colorConsistent hgadget.colorConsistent
    host.closed replacement.boundary

end SymPlGH.Bridge
