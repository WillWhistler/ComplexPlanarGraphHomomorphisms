module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWQuarticPhysicalOrbit
public import SymPlGH.Bridge.Gadget.GadgetSubstitutionEncodingSize
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.FixedUnaryPower
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Standard TM2 writer for the literal quartic orbit

One unary marker pays for each application of the fixed four-port
transfer. The cap comes from additive structural growth and the
fixed-palette encoding bound.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykQuartic

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

noncomputable section

variable {K : Type} [Field K]

/-- The cost bound of writing an open boundary over a palette. -/
def openBoundaryCost {d : ℕ} (palette : Palette K d) : ℕ :=
  let labelBound := palette.left.length + palette.right.length + 6
  2001 * ((2 * labelBound + 5) * 1001 + 1) ^ 3

/-- If a boundary has at most `items` items, its encoded size as an open boundary is at most
    `openBoundaryCost palette * (items + 1) ^ 9`. -/
theorem openBoundary_size_le {d n : ℕ} {palette : Palette K d} {word : Fin n → Bool}
    (boundary : PaletteFormalBoundary palette word) (items : ℕ)
    (itemBound : boundary.gadget.itemCount ≤ items) :
    (paletteLabelledOpenBoundaryEncoding palette word).size (PaletteLabelledOpenBoundary.ofBoundary boundary) ≤
      openBoundaryCost palette * (items + 1) ^ 9 := by
  let code := boundary.cert.labelledCode
  let shape := boundary.gadget.shape
  let labelBound := palette.left.length + palette.right.length + 6
  have circleBits : natBitEncoding.size shape.circles ≤ shape.circles := by
    rw [natBitEncoding_size_eq_natSize]
    exact natSize_le_self _
  have tableBound : shape.flag_count + shape.vertexCount + shape.boundaryCount + shape.portCount +
      natBitEncoding.size shape.circles + 1 ≤ items + 1 := by
    change shape.itemCount ≤ items at itemBound
    simp only [ShapeCode.itemCount] at itemBound
    omega
  have directShape : ShapeCode.bitEncoding.size code.shape ≤ 1000 * (items + 1) ^ 3 :=
    (ShapeCode.bitEncoding_size_le_cubic_tableBits shape).trans (by gcongr)
  have directCode := LabelledCode.bitEncoding_size_le_linear_shape closedVertexLabelEncoding code
    labelBound (closedVertexLabel_size_le_of_supported palette code boundary.cert.supported)
  have rawCode := LabelledCode.rawBacked_size_le_direct_cubic closedVertexLabelEncoding code
  let budget := (items + 1) ^ 3
  let labelFactor := 2 * labelBound + 5
  have budgetPos : 1 ≤ budget := Nat.one_le_pow _ _ (by omega)
  have direct : closedLabelledBitEncoding.size code + 1 ≤ (labelFactor * 1001 + 1) * budget := by
    calc
      _ ≤ labelFactor * (ShapeCode.bitEncoding.size code.shape + 1) + 1 :=
        Nat.add_le_add_right directCode _
      _ ≤ labelFactor * (1000 * budget + 1) + 1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right directShape _)) _
      _ ≤ labelFactor * (1001 * budget) + budget := by
        have shapeBound : 1000 * budget + 1 ≤ 1001 * budget := by omega
        exact Nat.add_le_add (Nat.mul_le_mul_left _ shapeBound) budgetPos
      _ = _ := by ring
  calc
    _ ≤ 2001 * (closedLabelledBitEncoding.size code + 1) ^ 3 := rawCode
    _ ≤ 2001 * ((labelFactor * 1001 + 1) * budget) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left direct _)
    _ = _ := by simp only [openBoundaryCost, labelFactor, labelBound, budget, mul_pow, ← pow_mul, mul_assoc]

abbrev Markers_booleanCSPCaiFuGWQuarticOrbitCodeProgram := List Unit
abbrev BooleanCSPCaiFuGWQuarticOrbitCodeProgram.markerBits := listBitEncoding unitBitEncoding
open BooleanCSPCaiFuGWQuarticOrbitCodeProgram

/-- The labelled open boundaries of the orbit. -/
abbrev OrbitCode (a b : K) :=
  PaletteLabelledOpenBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)

/-- The bit encoding of `OrbitCode a b`. -/
abbrev orbitCodeBits (a b : K) : BitEncoding (OrbitCode a b) :=
  paletteLabelledOpenBoundaryEncoding (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)

variable {a b : K} {degree : ℕ} (operation : Transfer a b degree)

def BooleanCSPCaiFuGWQuarticOrbitCodeProgram.orbitStepProgram :
    Program (OrbitCode a b × Unit) (OrbitCode a b)
      (prodBitEncoding (orbitCodeBits a b) unitBitEncoding) (orbitCodeBits a b) :=
  let palette := guoWilliamsF2Palette a b
  let source := projectFirst (orbitCodeBits a b) unitBitEncoding
  let block := constant (prodBitEncoding (orbitCodeBits a b) unitBitEncoding)
    (paletteLabelledOpenBoundaryEncoding palette ![false,false,true,true])
    (PaletteLabelledOpenBoundary.ofBoundary operation.boundary)
  (PaletteLabelledOpenBoundary.applyLastPairProgram palette false false).comp (source.fanout block)

private theorem orbitStepProgram_exact (source : RightBoundary a b) :
    (orbitStepProgram operation).run (PaletteLabelledOpenBoundary.ofBoundary source, ()) =
      PaletteLabelledOpenBoundary.ofBoundary (operation.boundary.applyLastPair source) :=
  PaletteLabelledOpenBoundary.applyLastPairProgram_ofBoundary source operation.boundary

private theorem orbitStateAfter (source : RightBoundary a b) (markers : Markers_booleanCSPCaiFuGWQuarticOrbitCodeProgram) :
    stateAfter (orbitStepProgram operation).run (PaletteLabelledOpenBoundary.ofBoundary source) markers =
      PaletteLabelledOpenBoundary.ofBoundary (operation.iterate source markers.length) := by
  induction markers generalizing source with
  | nil => rfl
  | cons marker markers ih =>
    cases marker
    change stateAfter (orbitStepProgram operation).run
      ((orbitStepProgram operation).run (PaletteLabelledOpenBoundary.ofBoundary source, ())) markers = _
    rw [orbitStepProgram_exact, ih, operation.iterate_step]
    rfl

def orbitItemFactor : ℕ :=
  (guoWilliamsF2GeneratorBoundary a b).gadget.itemCount + operation.boundary.gadget.itemCount + 1

def orbitCapFactor : ℕ :=
  openBoundaryCost (guoWilliamsF2Palette a b) * orbitItemFactor operation ^ 9

private def orbitCap (markers : Markers_booleanCSPCaiFuGWQuarticOrbitCodeProgram) : ℕ :=
  orbitCapFactor operation * (markers.length + 1) ^ 9

def markerMonomialProgram (degree factor : ℕ) :
    Program Markers_booleanCSPCaiFuGWQuarticOrbitCodeProgram ℕ markerBits unaryNatBitEncoding := by
  let fixed := constant markerBits unaryNatBitEncoding
  let length := framedListLengthUnary unitBitEncoding
  let lengthPlusOne := addUnary.comp (length.fanout (fixed 1))
  let power := (fixedUnaryPower degree).comp lengthPlusOne
  exact mulUnary.comp ((fixed factor).fanout power)

private theorem markerMonomialProgram_exact (degree factor : ℕ) (markers : Markers_booleanCSPCaiFuGWQuarticOrbitCodeProgram) :
    (markerMonomialProgram degree factor).run markers = factor * (markers.length + 1) ^ degree := by
  simp only [markerMonomialProgram, Program.comp_run, Program.fanout_run,
    constant_run, mulUnary_run, fixedUnaryPower_run, addUnary_run, framedListLengthUnary_run]

def orbitCapProgram : Program Markers_booleanCSPCaiFuGWQuarticOrbitCodeProgram ℕ markerBits unaryNatBitEncoding :=
  markerMonomialProgram 9 (orbitCapFactor operation)

private theorem orbitCapProgram_exact (markers : Markers_booleanCSPCaiFuGWQuarticOrbitCodeProgram) :
    (orbitCapProgram operation).run markers = orbitCap operation markers :=
  markerMonomialProgram_exact 9 (orbitCapFactor operation) markers

/-- Read one physical copy of the transfer per unit marker, starting
with the original right generator. -/
def Transfer.orbitCodeProgram : Program Markers_booleanCSPCaiFuGWQuarticOrbitCodeProgram (OrbitCode a b) markerBits (orbitCodeBits a b) :=
  let bits := orbitCodeBits a b
  let initial := PaletteLabelledOpenBoundary.ofBoundary (guoWilliamsF2GeneratorBoundary a b)
  let fold := cappedThreadFold bits unitBitEncoding (orbitStepProgram operation) initial
  let input := ((orbitCapProgram operation).fanout (constant markerBits bits initial)).fanout
    (Program.identity markerBits)
  ((projectSecond unaryNatBitEncoding bits).comp fold).comp input

/-- The orbit code program writes the orbit boundary for the given markers. -/
theorem Transfer.orbitCodeProgram_exact (markers : Markers_booleanCSPCaiFuGWQuarticOrbitCodeProgram) :
    operation.orbitCodeProgram.run markers =
      PaletteLabelledOpenBoundary.ofBoundary (operation.orbit markers.length) := by
  let bits := orbitCodeBits a b
  let source := guoWilliamsF2GeneratorBoundary a b
  let initial := PaletteLabelledOpenBoundary.ofBoundary source
  let step := orbitStepProgram operation
  change ((cappedThreadFold bits unitBitEncoding step initial).run
    (((orbitCapProgram operation).run markers, initial), markers)).2 = _
  rw [orbitCapProgram_exact]
  have prefixBound (consumed remaining : Markers_booleanCSPCaiFuGWQuarticOrbitCodeProgram) (split : markers = consumed ++ remaining) :
      bits.size (stateAfter step.run initial consumed) ≤ orbitCap operation markers := by
    change bits.size (stateAfter (orbitStepProgram operation).run
      (PaletteLabelledOpenBoundary.ofBoundary source) consumed) ≤ _
    rw [orbitStateAfter]
    have lengthBound : consumed.length ≤ markers.length := by simp [split]
    let items := source.gadget.itemCount + markers.length * operation.boundary.gadget.itemCount
    have itemBound : (operation.iterate source consumed.length).gadget.itemCount ≤ items :=
      (operation.iterate_itemCount_le source consumed.length).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ lengthBound) _)
    have itemsFit : items + 1 ≤ orbitItemFactor operation * (markers.length + 1) := by
      simp only [items, orbitItemFactor, source, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      rw [Nat.mul_comm operation.boundary.gadget.itemCount markers.length]
      omega
    calc
      _ ≤ openBoundaryCost (guoWilliamsF2Palette a b) * (items + 1) ^ 9 :=
        openBoundary_size_le _ items itemBound
      _ ≤ openBoundaryCost (guoWilliamsF2Palette a b) *
          (orbitItemFactor operation * (markers.length + 1)) ^ 9 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left itemsFit _)
      _ = _ := by simp only [orbitCap, orbitCapFactor, mul_pow, mul_assoc]
  rw [cappedThreadFold_run_of_prefixBound bits unitBitEncoding step initial initial
    (orbitCap operation markers) markers prefixBound]
  exact orbitStateAfter operation source markers

end

end SymPlGH.Bridge.KowalczykQuartic
