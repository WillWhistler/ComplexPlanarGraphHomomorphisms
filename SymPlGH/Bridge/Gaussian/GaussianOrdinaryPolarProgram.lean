module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryNumericKoszulPhase
public import SymPlGH.Complexity.Structured.FramedListSet
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Bridge.Palette.PaletteLabelTableAppend
public import SymPlGH.Bridge.Gadget.GadgetCanonicalReduction
public import SymPlGH.Bridge.Palette.PaletteBoundaryJuxtaposition
public import SymPlGH.Bridge.Palette.PaletteClosedFrameSemantics
public import SymPlGH.Core.KoszulMaskSign
public import SymPlGH.Bridge.RawEdgeSortRowProgram
public import SymPlGH.Bridge.WrappedPairFirst
public import SymPlGH.Reduction.EncodedFiniteQuery
public import SymPlGH.Bridge.CoefficientFieldChangeHardness
public import SymPlGH.Diagram.CodeLabelledClosedEdgeSplice

/-!
# Costed polar coefficients for ordinary chart occupations

The quadratic public Koszul phase can be polarized by three exact phase
evaluations. This machine computes one coefficient at every physical edge
of a Boolean base list. Its input base is only a solution of the vertex
parity equations; no coefficient support is asserted.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Algorithm.Pfaffian

/-- Boolean exclusive or is addition in the binary field. -/
theorem boolFlipBit_xor (first second : Bool) :
    boolFlipBit (first ^^ second) =
      boolFlipBit first + boolFlipBit second := by
  cases first <;> cases second <;> decide

end SymPlGH.Bridge

namespace SymPlGH.Bridge.Gaussian


open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_gaussianOrdinaryPolarProgram := natBitEncoding
abbrev B_gaussianOrdinaryPolarProgram := boolBitEncoding
abbrev LB_gaussianOrdinaryPolarProgram := listBitEncoding B_gaussianOrdinaryPolarProgram
abbrev GaussianOrdinaryPolarProgram.CodeBits := prodBitEncoding numericCodeBitEncoding LB_gaussianOrdinaryPolarProgram
open GaussianOrdinaryPolarProgram
abbrev GaussianOrdinaryPolarProgram.InputBits := prodBitEncoding CodeBits N_gaussianOrdinaryPolarProgram

/-- Flip one bit of a framed row. Out-of-range indices leave the row
unchanged, which makes this a total numeric function. -/
def ordinaryToggleBit (bits : List Bool) (index : ℕ) : List Bool :=
  bits.set index (!(bits[index]?.getD false))

/-- One-hot row with the same physical length as the supplied row. -/
def ordinaryUnitBit (bits : List Bool) (index : ℕ) : List Bool :=
  (bits.map fun _ => false).set index true

/-- Numeric polar coefficient computed by three full phase calls. -/
def numericOrdinaryPolarAt
    (code : NumericCode) (bits : List Bool) (index : ℕ) : Bool :=
  numericOrdinaryKoszulPhase code (ordinaryToggleBit bits index) ^^
    numericOrdinaryKoszulPhase code bits ^^
    numericOrdinaryKoszulPhase code (ordinaryUnitBit bits index)

/-- Standard TM2 program for one numeric polar coefficient. -/
noncomputable def numericOrdinaryPolarAtProgram :
    Program ((NumericCode × List Bool) × ℕ) Bool InputBits B_gaussianOrdinaryPolarProgram := by
  let context : Program _ _ InputBits CodeBits :=
    projectFirst CodeBits N_gaussianOrdinaryPolarProgram
  let index : Program _ _ InputBits N_gaussianOrdinaryPolarProgram :=
    projectSecond CodeBits N_gaussianOrdinaryPolarProgram
  let code : Program _ _ InputBits numericCodeBitEncoding :=
    (projectFirst numericCodeBitEncoding LB_gaussianOrdinaryPolarProgram).comp context
  let bits : Program _ _ InputBits LB_gaussianOrdinaryPolarProgram :=
    (projectSecond numericCodeBitEncoding LB_gaussianOrdinaryPolarProgram).comp context
  let current : Program _ _ InputBits B_gaussianOrdinaryPolarProgram :=
    (selectFramedListGetD B_gaussianOrdinaryPolarProgram false).comp (index.fanout bits)
  let flipped : Program _ _ InputBits B_gaussianOrdinaryPolarProgram :=
    (ofFiniteDomain B_gaussianOrdinaryPolarProgram B_gaussianOrdinaryPolarProgram (!·)).comp current
  let changed : Program _ _ InputBits LB_gaussianOrdinaryPolarProgram :=
    (setFramedList B_gaussianOrdinaryPolarProgram).comp ((index.fanout flipped).fanout bits)
  let zeroes : Program _ _ InputBits LB_gaussianOrdinaryPolarProgram :=
    (mapFramedList (constant B_gaussianOrdinaryPolarProgram B_gaussianOrdinaryPolarProgram false)).comp bits
  let unit : Program _ _ InputBits LB_gaussianOrdinaryPolarProgram :=
    (setFramedList B_gaussianOrdinaryPolarProgram).comp
      ((index.fanout (constant InputBits B_gaussianOrdinaryPolarProgram true)).fanout zeroes)
  let qChanged : Program _ _ InputBits B_gaussianOrdinaryPolarProgram :=
    numericOrdinaryKoszulPhaseProgram.comp (code.fanout changed)
  let qBase : Program _ _ InputBits B_gaussianOrdinaryPolarProgram :=
    numericOrdinaryKoszulPhaseProgram.comp (code.fanout bits)
  let qUnit : Program _ _ InputBits B_gaussianOrdinaryPolarProgram :=
    numericOrdinaryKoszulPhaseProgram.comp (code.fanout unit)
  let xor : Program (Bool × Bool) Bool
      (prodBitEncoding B_gaussianOrdinaryPolarProgram B_gaussianOrdinaryPolarProgram) B_gaussianOrdinaryPolarProgram :=
    ofFiniteDomain (prodBitEncoding B_gaussianOrdinaryPolarProgram B_gaussianOrdinaryPolarProgram) B_gaussianOrdinaryPolarProgram
      (fun input => input.1 ^^ input.2)
  exact xor.comp ((xor.comp (qChanged.fanout qBase)).fanout qUnit)

/-- The polar program computes the polar value at an index. -/
@[simp] theorem numericOrdinaryPolarAtProgram_run
    (code : NumericCode) (bits : List Bool) (index : ℕ) :
    numericOrdinaryPolarAtProgram.run ((code, bits), index) =
      numericOrdinaryPolarAt code bits index := by
  simp only [numericOrdinaryPolarAtProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    constant_run, ofFiniteDomain_run,
    selectFramedListGetD_run, setFramedList_run,
    mapFramedList_run, numericOrdinaryKoszulPhaseProgram_run]
  rfl

/-- Compute all polar coefficients in source-edge order. -/
def numericOrdinaryPolarRow
    (code : NumericCode) (bits : List Bool) : List Bool :=
  bits.mapIdx fun index _ => numericOrdinaryPolarAt code bits index

/-- Standard TM2 row machine retaining the complete code and base. -/
noncomputable def numericOrdinaryPolarRowProgram :
    Program (NumericCode × List Bool) (List Bool)
      CodeBits LB_gaussianOrdinaryPolarProgram := by
  let entry := prodBitEncoding N_gaussianOrdinaryPolarProgram B_gaussianOrdinaryPolarProgram
  let input := prodBitEncoding CodeBits entry
  let selected : Program _ _ input N_gaussianOrdinaryPolarProgram :=
    (projectFirst N_gaussianOrdinaryPolarProgram B_gaussianOrdinaryPolarProgram).comp (projectSecond CodeBits entry)
  let context : Program _ _ input CodeBits :=
    projectFirst CodeBits entry
  let client : Program _ _ input B_gaussianOrdinaryPolarProgram :=
    numericOrdinaryPolarAtProgram.comp (context.fanout selected)
  let bits : Program _ _ CodeBits LB_gaussianOrdinaryPolarProgram :=
    projectSecond numericCodeBitEncoding LB_gaussianOrdinaryPolarProgram
  exact (retainedWordRow client).comp
    ((Program.identity CodeBits).fanout
      ((enumerateFramedList B_gaussianOrdinaryPolarProgram).comp bits))

/-- The polar row program computes the polar row of an assignment. -/
@[simp] theorem numericOrdinaryPolarRowProgram_run
    (code : NumericCode) (bits : List Bool) :
    numericOrdinaryPolarRowProgram.run (code, bits) =
      numericOrdinaryPolarRow code bits := by
  simp [numericOrdinaryPolarRowProgram, numericOrdinaryPolarRow,
    List.mapIdx_eq_ofFn]
  funext index
  rfl

/-- The polar row has one entry per bit. -/
@[simp] theorem numericOrdinaryPolarRow_length
    (code : NumericCode) (bits : List Bool) :
    (numericOrdinaryPolarRow code bits).length = bits.length := by
  simp [numericOrdinaryPolarRow]

/-- The public binary vector of a complete Boolean edge row. -/
def ordinaryListVector (code : RawCode) (bits : List Bool) :
    Fin code.edgeCount → ZMod 2 :=
  fun edge => boolFlipBit (bits[edge.val]?.getD false)

private theorem boolFlipBit_not (bit : Bool) :
    boolFlipBit (!bit) = boolFlipBit bit + 1 := by
  cases bit <;> decide

/-- A numeric one-hot list is the corresponding basis vector. -/
theorem ordinaryUnitBit_vector
    (code : RawCode) (bits : List Bool)
    (hlength : bits.length = code.edgeCount)
    (selected : Fin code.edgeCount) :
    ordinaryListVector code
      (ordinaryUnitBit bits selected.val) =
      Pi.single selected 1 := by
  funext edge
  have hselected : selected.val < bits.length := by
    simpa only [hlength] using selected.isLt
  have hedge : edge.val < bits.length := by
    simpa only [hlength] using edge.isLt
  change boolFlipBit
      (((bits.map fun _ => false).set selected.val true)[edge.val]?.getD false) =
    Pi.single (M := fun _ : Fin code.edgeCount => ZMod 2)
      selected 1 edge
  rw [List.getElem?_set_of_lt true _ (by simpa using hedge)]
  by_cases h : selected = edge
  · subst edge
    simp [boolFlipBit]
  · have hv : selected.val ≠ edge.val :=
      fun heq => h (Fin.ext heq)
    simp [h, hv]

/-- Toggling an actual edge adds its basis vector in characteristic
two, independently of whether the base has chart support. -/
theorem ordinaryToggleBit_vector
    (code : RawCode) (bits : List Bool)
    (hlength : bits.length = code.edgeCount)
    (selected : Fin code.edgeCount) :
    ordinaryListVector code
      (ordinaryToggleBit bits selected.val) =
      ordinaryListVector code bits + Pi.single selected 1 := by
  funext edge
  have hselected : selected.val < bits.length := by
    simpa only [hlength] using selected.isLt
  have hedge : edge.val < bits.length := by
    simpa only [hlength] using edge.isLt
  simp only [ordinaryListVector, Pi.add_apply,
    ordinaryToggleBit]
  rw [List.getElem?_set_of_lt _ _ hedge]
  by_cases h : edge = selected
  · subst selected
    simp [boolFlipBit_not, List.getElem?_eq_getElem hedge]
  · have hv : edge.val ≠ selected.val :=
      fun heq => h (Fin.ext heq)
    simp [h, Ne.symm hv]

/-- Every printed polar bit is the literal public coefficient of
the Koszul quadratic form. -/
theorem numericOrdinaryPolarAt_rawCode
    (code : RawCode) (bits : List Bool)
    (hlength : bits.length = code.edgeCount)
    (selected : Fin code.edgeCount) :
    boolFlipBit
      (numericOrdinaryPolarAt code.toNumeric bits selected.val) =
      koszulPolarCoefficient code
        (ordinaryListVector code bits) selected := by
  rw [numericOrdinaryPolarAt, boolFlipBit_xor,
    boolFlipBit_xor]
  have htoggle :
      (ordinaryToggleBit bits selected.val).length =
        code.edgeCount := by simp [ordinaryToggleBit, hlength]
  have hunit :
      (ordinaryUnitBit bits selected.val).length =
        code.edgeCount := by simp [ordinaryUnitBit, hlength]
  rw [numericOrdinaryKoszulPhase_rawCode code _ htoggle,
    numericOrdinaryKoszulPhase_rawCode code _ hlength,
    numericOrdinaryKoszulPhase_rawCode code _ hunit]
  change koszulBinaryPhase code
      (ordinaryListVector code (ordinaryToggleBit bits selected.val)) +
      koszulBinaryPhase code (ordinaryListVector code bits) +
      koszulBinaryPhase code
        (ordinaryListVector code (ordinaryUnitBit bits selected.val)) =
    koszulPolar code (ordinaryListVector code bits)
      (Pi.single selected 1)
  rw [ordinaryToggleBit_vector code bits hlength selected,
    ordinaryUnitBit_vector code bits hlength selected,
    koszulBinaryPhase_add]
  let qbase := koszulBinaryPhase code (ordinaryListVector code bits)
  let qunit := koszulBinaryPhase code (Pi.single selected 1)
  let polar := koszulPolar code (ordinaryListVector code bits)
    (Pi.single selected 1)
  change (qbase + qunit + polar) + qbase + qunit = polar
  calc
    _ = (qbase + qbase) + (qunit + qunit) + polar := by abel
    _ = polar := by simp [CharTwo.add_self_eq_zero]

/-- The entire printed row has exactly the public polar coefficients
in the original source-edge order. -/
theorem numericOrdinaryPolarRow_rawCode
    (code : RawCode) (bits : List Bool)
    (hlength : bits.length = code.edgeCount)
    (edge : Fin code.edgeCount) :
    boolFlipBit
      ((numericOrdinaryPolarRow code.toNumeric bits)[edge.val]?.getD false) =
      koszulPolarCoefficient code
        (ordinaryListVector code bits) edge := by
  have hedge : edge.val < bits.length := by
    simpa only [hlength] using edge.isLt
  rw [numericOrdinaryPolarRow,
    List.getElem?_mapIdx,
    List.getElem?_eq_getElem hedge]
  simp only [Option.map_some, Option.getD_some]
  exact numericOrdinaryPolarAt_rawCode code bits hlength edge

end SymPlGH.Bridge.Gaussian
