module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryAuxiliaryPairPhaseProgram
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPlanarSigningProgram

/-!
# Costed corrected ordinary bordered-chart signing

The exact compiler mode-word phase contains one transposition per
occupied Boolean wire and the fixed pair crossing of odd auxiliary
vertex blocks. The program flips every affine wire-sign bit and adds
the public edge-count parity and costed auxiliary phase to the
global phase. This is the correction required by the proved mode
permutation law. Its whole-matrix Pfaffian contraction remains a
separate theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian


open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev B_gaussianOrdinaryCorrectedSigningProgram := boolBitEncoding
abbrev LB_gaussianOrdinaryCorrectedSigningProgram := listBitEncoding B_gaussianOrdinaryCorrectedSigningProgram

noncomputable def ordinaryNotBitProgram :
    Program Bool Bool B_gaussianOrdinaryCorrectedSigningProgram B_gaussianOrdinaryCorrectedSigningProgram :=
  ofFiniteDomain B_gaussianOrdinaryCorrectedSigningProgram B_gaussianOrdinaryCorrectedSigningProgram Bool.not

/-- One exact sign-bit flip for every physical wire, retaining the
same source-paid framed row length. -/
noncomputable def planeInputOrdinaryCorrectedMaskProgram
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program (PlaneInput P) (List Bool)
      (planeInputBitEncoding P) LB_gaussianOrdinaryCorrectedSigningProgram :=
  (mapFramedList ordinaryNotBitProgram).comp
    (planeInputOrdinaryAffineMaskProgram tables)

/-- The corrected mask program returns the affine mask with every entry negated. -/
@[simp] theorem planeInputOrdinaryCorrectedMaskProgram_run
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    (planeInputOrdinaryCorrectedMaskProgram tables).run input =
      ((planeInputOrdinaryAffineMaskProgram tables).run
        input).map Bool.not := by
  simp only [planeInputOrdinaryCorrectedMaskProgram,
    Program.comp_run, mapFramedList_run]
  apply List.map_congr_left
  intro bit _
  cases bit <;> decide

/-- The corrected mask has one entry per edge. -/
theorem planeInputOrdinaryCorrectedMaskProgram_length
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    ((planeInputOrdinaryCorrectedMaskProgram tables).run
      input).length = input.val.edgeCount := by
  rw [planeInputOrdinaryCorrectedMaskProgram_run,
    List.length_map]
  exact planeInputOrdinaryAffineMaskProgram_length
    tables input

/-- The exact signed-wire records obtained from the corrected
one-bit-per-edge row. -/
noncomputable def ordinaryPlanarCorrectedWireSigning
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P) :
    OrdinaryCostedWireSigning P where
  records := (ordinarySignedWireRecordsProgram P).comp
    (planeInputOrdinaryCorrectedMaskProgram tables)
  canonical :=
    (OrdinaryCostedWireSigning.ofBits P
      (planeInputOrdinaryCorrectedMaskProgram tables)
      (planeInputOrdinaryCorrectedMaskProgram_length tables)).canonical

/-- The corrected wire signing records are the signed wire records of the corrected mask. -/
@[simp] theorem ordinaryPlanarCorrectedWireSigning_records_eq
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P) :
    (ordinaryPlanarCorrectedWireSigning tables).records =
      (ordinarySignedWireRecordsProgram P).comp
        (planeInputOrdinaryCorrectedMaskProgram tables) := rfl

/-- The corrected wire signing program writes the signed wire records. -/
theorem ordinaryPlanarCorrectedWireSigning_records_run
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    (ordinaryPlanarCorrectedWireSigning tables).records.run input =
      canonicalWireEdges
        ((planeInputOrdinaryCorrectedMaskProgram tables).run input).length
        (fun edge =>
          if ((planeInputOrdinaryCorrectedMaskProgram tables).run input)[edge.val]
          then (-1 : P.K) else 1) := by
  rw [ordinaryPlanarCorrectedWireSigning_records_eq,
    Program.comp_run, ordinarySignedWireRecordsProgram_run]

/-- The costed auxiliary constant, read from the compiler's own
left-then-right local packet count row. -/
noncomputable def planeInputOrdinaryAuxiliaryPairPhaseProgram
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program (PlaneInput P) Bool
      (planeInputBitEncoding P) B_gaussianOrdinaryCorrectedSigningProgram :=
  (ordinaryAuxiliaryPairPhaseProgram.comp
    (rawCodeOrdinaryAuxiliaryCountsProgram tables)).comp
      (Program.ofPolytime
        (planeInputBitEncoding P) rawCodeBitEncoding
        Subtype.val
        (SymPlGH.Bridge.ClosedOfficialEncoding.planeInput_rawCode_polytime P))

/-- On a plane input, the auxiliary pair phase program applies the auxiliary pair phase program to
    the auxiliary counts of the raw code. -/
@[simp] theorem planeInputOrdinaryAuxiliaryPairPhaseProgram_run
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    (planeInputOrdinaryAuxiliaryPairPhaseProgram tables).run
      input =
        ordinaryAuxiliaryPairPhaseProgram.run
          ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
            input.val) := rfl

/-- The auxiliary pair phase program computes the auxiliary pair phases. -/
theorem planeInputOrdinaryAuxiliaryPairPhaseProgram_correct
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2) :
    boolFlipBit
        ((planeInputOrdinaryAuxiliaryPairPhaseProgram tables).run
          input) =
      auxiliaryPairCrossPhase
        (ordinaryCompiledModeBlocks tables input.val
          assignment) := by
  rw [planeInputOrdinaryAuxiliaryPairPhaseProgram_run,
    ordinaryAuxiliaryPairPhaseProgram_correct]
  exact (ordinaryCompiled_auxiliaryPairCrossPhase_eq_counts
    tables input.val assignment).symm

/-- The edge-count parity is read from the physically printed
affine sign row, whose exact length is the official edge count. -/
noncomputable def planeInputOrdinaryEdgeParityProgram
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program (PlaneInput P) Bool
      (planeInputBitEncoding P) B_gaussianOrdinaryCorrectedSigningProgram :=
  SymPlGH.Complexity.TM2NatParity.program.comp
    ((lengthFramedList B_gaussianOrdinaryCorrectedSigningProgram).comp
      (planeInputOrdinaryAffineMaskProgram tables))

/-- The edge parity program returns the parity of the number of edges. -/
@[simp] theorem planeInputOrdinaryEdgeParityProgram_run
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    (planeInputOrdinaryEdgeParityProgram tables).run input =
      input.val.edgeCount.bodd := by
  simp only [planeInputOrdinaryEdgeParityProgram,
    Program.comp_run, lengthFramedList_run]
  have hrun (count : ℕ) :
      SymPlGH.Complexity.TM2NatParity.program.run count =
        count.bodd := rfl
  rw [hrun]
  rw [planeInputOrdinaryAffineMaskProgram_length]

noncomputable def ordinaryCorrectedXorProgram :
    Program (Bool × Bool) Bool
      (prodBitEncoding B_gaussianOrdinaryCorrectedSigningProgram B_gaussianOrdinaryCorrectedSigningProgram) B_gaussianOrdinaryCorrectedSigningProgram :=
  ofFiniteDomain (prodBitEncoding B_gaussianOrdinaryCorrectedSigningProgram B_gaussianOrdinaryCorrectedSigningProgram) B_gaussianOrdinaryCorrectedSigningProgram
    (fun bits => bits.1 ^^ bits.2)

/-- Correct the old q-only global phase by the parity of all public
edge reversals and the fixed auxiliary vertex-pair phase. -/
noncomputable def planeInputOrdinaryCorrectedPhaseProgram
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program (PlaneInput P) Bool
      (planeInputBitEncoding P) B_gaussianOrdinaryCorrectedSigningProgram :=
  ordinaryCorrectedXorProgram.comp
    ((ordinaryCorrectedXorProgram.comp
      ((planeInputOrdinaryPfaffianPhaseProgram tables).fanout
        (planeInputOrdinaryEdgeParityProgram tables))).fanout
      (planeInputOrdinaryAuxiliaryPairPhaseProgram tables))

/-- The corrected phase program computes the corrected phase. -/
@[simp] theorem planeInputOrdinaryCorrectedPhaseProgram_run
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    (planeInputOrdinaryCorrectedPhaseProgram tables).run input =
      (((planeInputOrdinaryPfaffianPhaseProgram tables).run
          input ^^ input.val.edgeCount.bodd) ^^
        (planeInputOrdinaryAuxiliaryPairPhaseProgram tables).run
          input) := by
  simp [planeInputOrdinaryCorrectedPhaseProgram,
    ordinaryCorrectedXorProgram]

private theorem boolFlipBit_not
    (bit : Bool) :
    boolFlipBit (!bit) = boolFlipBit bit + 1 := by
  cases bit <;> decide

/-- Flipping one signed wire bit adds exactly one to its binary
orientation exponent, including on a zero-length wire row. -/
theorem planeInputOrdinaryCorrectedMask_edge
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (edge : Fin input.val.edgeCount) :
    ordinaryListVector input.val
        ((planeInputOrdinaryCorrectedMaskProgram tables).run
          input) edge =
      ordinaryListVector input.val
        ((planeInputOrdinaryAffineMaskProgram tables).run
          input) edge + 1 := by
  let bits := (planeInputOrdinaryAffineMaskProgram tables).run input
  have hlen := planeInputOrdinaryAffineMaskProgram_length
    tables input
  have hedge : edge.val < bits.length := by
    rw [hlen]
    exact edge.isLt
  rw [planeInputOrdinaryCorrectedMaskProgram_run]
  change boolFlipBit ((bits.map Bool.not)[edge.val]?.getD false) =
    boolFlipBit (bits[edge.val]?.getD false) + 1
  simp only [List.getElem?_map,
    List.getElem?_eq_getElem hedge, Option.map_some,
    Option.getD_some]
  exact boolFlipBit_not _

/-- Over any set of edges, the corrected mask sums modulo two to the affine mask sum plus the
    cardinality of the set. -/
theorem planeInputOrdinaryCorrectedMask_wireSum
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (wireMask : Finset (Fin input.val.edgeCount)) :
    (∑ edge ∈ wireMask,
      ordinaryListVector input.val
        ((planeInputOrdinaryCorrectedMaskProgram tables).run
          input) edge) =
      (∑ edge ∈ wireMask,
        ordinaryListVector input.val
          ((planeInputOrdinaryAffineMaskProgram tables).run
            input) edge) +
        (wireMask.card : ZMod 2) := by
  simp_rw [planeInputOrdinaryCorrectedMask_edge]
  rw [Finset.sum_add_distrib]
  simp

/-- Modulo two, the total occupation of a wire mask is the number of edges plus the cardinality of
    the mask. -/
theorem ordinaryOccupationOfWireMask_sum
    {e : ℕ} (wireMask : Finset (Fin e)) :
    (∑ edge : Fin e,
      ordinaryOccupationOfWireMask wireMask edge) =
      (e : ZMod 2) + (wireMask.card : ZMod 2) := by
  classical
  simp only [ordinaryOccupationOfWireMask,
    Finset.sum_ite, Finset.sum_const_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : ({x | x ∉ wireMask} : Finset (Fin e)) =
      wireMaskᶜ := by ext x; simp
  rw [zero_add, hc, Finset.card_compl]
  simp only [Fintype.card_fin]
  have hle : wireMask.card ≤ e := by
    simpa using Finset.card_le_univ wireMask
  rw [Nat.cast_sub hle, CharTwo.sub_eq_add]

end SymPlGH.Bridge.Gaussian
