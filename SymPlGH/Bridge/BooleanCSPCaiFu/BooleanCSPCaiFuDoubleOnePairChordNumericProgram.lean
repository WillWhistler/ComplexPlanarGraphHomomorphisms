module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubleOnePairChordLeftRowsProgram
public import SymPlGH.Bridge.Challenge.ChallengeRawCodeSerializer

/-!
# Paid complete RawCode for one binary parity pair chord

The complete writer retains all old left and right labels and ordered
ports, inserts two new edge IDs at the selected old left corners,
appends one ordered right binary row, and increments the edge count.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuDoubleOnePairChordNumericProgram := natBitEncoding
abbrev LN_booleanCSPCaiFuDoubleOnePairChordNumericProgram := listBitEncoding N_booleanCSPCaiFuDoubleOnePairChordNumericProgram
abbrev R_booleanCSPCaiFuDoubleOnePairChordNumericProgram := numericRowBitEncoding
abbrev BooleanCSPCaiFuDoubleOnePairChordNumericProgram.LR := listBitEncoding R_booleanCSPCaiFuDoubleOnePairChordNumericProgram
open BooleanCSPCaiFuDoubleOnePairChordNumericProgram
abbrev BooleanCSPCaiFuDoubleOnePairChordNumericProgram.Sides := prodBitEncoding LR LR
abbrev Input_booleanCSPCaiFuDoubleOnePairChordNumericProgram := prodBitEncoding rawCodeBitEncoding
  pairChordRowControlsBitEncoding

/-- The program printing the numeric code of one binary parity pair chord. -/
noncomputable def caiFuDoubleOnePairChordNumericProgram
    (binaryLabel : ℕ) :
    Program (RawCode × PairChordRowControls) NumericCode
      Input_booleanCSPCaiFuDoubleOnePairChordNumericProgram numericCodeBitEncoding := by
  let I := Input_booleanCSPCaiFuDoubleOnePairChordNumericProgram
  let raw : Program _ RawCode I rawCodeBitEncoding :=
    projectFirst rawCodeBitEncoding pairChordRowControlsBitEncoding
  let controls : Program _ PairChordRowControls I
      pairChordRowControlsBitEncoding :=
    projectSecond rawCodeBitEncoding pairChordRowControlsBitEncoding
  let numeric : Program _ NumericCode I numericCodeBitEncoding :=
    Gaussian.rawCodeToNumericProgram.comp raw
  let edgeCount : Program _ ℕ I N_booleanCSPCaiFuDoubleOnePairChordNumericProgram :=
    (projectFirst N_booleanCSPCaiFuDoubleOnePairChordNumericProgram Sides).comp numeric
  let sides : Program _ (List NumericRow × List NumericRow) I Sides :=
    (projectSecond N_booleanCSPCaiFuDoubleOnePairChordNumericProgram Sides).comp numeric
  let right : Program _ (List NumericRow) I LR :=
    (projectSecond LR LR).comp sides
  let two : Program _ ℕ I N_booleanCSPCaiFuDoubleOnePairChordNumericProgram := constant I N_booleanCSPCaiFuDoubleOnePairChordNumericProgram 2
  let newCount : Program _ ℕ I N_booleanCSPCaiFuDoubleOnePairChordNumericProgram :=
    add.comp (edgeCount.fanout two)
  let newLeft : Program _ (List NumericRow) I LR :=
    caiFuPairChordLeftRowsProgram.comp (raw.fanout controls)
  let label : Program _ ℕ I N_booleanCSPCaiFuDoubleOnePairChordNumericProgram := constant I N_booleanCSPCaiFuDoubleOnePairChordNumericProgram binaryLabel
  let first : Program _ (List ℕ) I LN_booleanCSPCaiFuDoubleOnePairChordNumericProgram :=
    (singletonFramedList N_booleanCSPCaiFuDoubleOnePairChordNumericProgram).comp edgeCount
  let second : Program _ (List ℕ) I LN_booleanCSPCaiFuDoubleOnePairChordNumericProgram :=
    (singletonFramedList N_booleanCSPCaiFuDoubleOnePairChordNumericProgram).comp (successor.comp edgeCount)
  let ports : Program _ (List ℕ) I LN_booleanCSPCaiFuDoubleOnePairChordNumericProgram :=
    (appendFramedList N_booleanCSPCaiFuDoubleOnePairChordNumericProgram).comp (first.fanout second)
  let newRow : Program _ NumericRow I R_booleanCSPCaiFuDoubleOnePairChordNumericProgram := label.fanout ports
  let newRight : Program _ (List NumericRow) I LR :=
    (appendFramedList R_booleanCSPCaiFuDoubleOnePairChordNumericProgram).comp
      (right.fanout ((singletonFramedList R_booleanCSPCaiFuDoubleOnePairChordNumericProgram).comp newRow))
  exact newCount.fanout (newLeft.fanout newRight)

/-- The double one-pair chord numeric program computes the numeric chord code. -/
@[simp] theorem caiFuDoubleOnePairChordNumericProgram_run
    (binaryLabel : ℕ) (base : RawCode)
    (controls : PairChordRowControls) :
    (caiFuDoubleOnePairChordNumericProgram binaryLabel).run
      (base, controls) =
      (base.edgeCount + 2,
        (caiFuPairChordLeftRowsProgram.run (base, controls),
          base.right.map Row.toNumeric ++
            [(binaryLabel, [base.edgeCount, base.edgeCount + 1])])) := by
  simp [caiFuDoubleOnePairChordNumericProgram, RawCode.toNumeric]

/-- Exact proof-erased complete numeric output at two named sites. -/
theorem caiFuDoubleOnePairChordNumericProgram_exact
    (base : RawCode) (sites : PairChordSelectedRows base)
    (binaryLabel : ℕ) :
    (caiFuDoubleOnePairChordNumericProgram binaryLabel).run
      (base, (sites.firstRow.val,
        (sites.firstPort.val,
          (sites.secondRow.val, sites.secondPort.val)))) =
      (caiFuDoubleOnePairChordCode base sites binaryLabel).toNumeric := by
  rw [caiFuDoubleOnePairChordNumericProgram_run,
    sites.caiFuPairChordLeftRowsProgram_exact]
  simp only [RawCode.toNumeric,
    caiFuDoubleOnePairChordCode_left,
    caiFuDoubleOnePairChordCode_right, Prod.mk.injEq]
  refine ⟨rfl, rfl, ?_⟩
  have hold :
      (base.right.map (Row.mapEdges (pairChordOldEdge base))).map
          Row.toNumeric =
        base.right.map Row.toNumeric := by
    rw [List.map_map]
    apply List.map_congr_left
    intro row _
    cases row
    simp [Row.toNumeric, Row.mapEdges, pairChordOldEdge]
  change base.right.map Row.toNumeric ++
      [(binaryLabel, [base.edgeCount, base.edgeCount + 1])] =
    (base.right.map (Row.mapEdges (pairChordOldEdge base)) ++
      [({ label := binaryLabel,
          ports := [pairChordFirstEdge base,
            pairChordSecondEdge base] } : Row (base.edgeCount + 2))]).map
        Row.toNumeric
  rw [List.map_append, hold]
  simp [Row.toNumeric, pairChordFirstEdge,
    pairChordSecondEdge]

/-- Standard-TM2 serialization of the complete certified physical
binary-row incidence code. -/
noncomputable def caiFuDoubleOnePairChordWordProgram
    (binaryLabel : ℕ) :
    Program (RawCode × PairChordRowControls) (List Alphabet)
      Input_booleanCSPCaiFuDoubleOnePairChordNumericProgram alphabetWordBitEncoding :=
  numericRawCodeSerializerProgram.comp
    (caiFuDoubleOnePairChordNumericProgram binaryLabel)

/-- The double one-pair chord word program writes the chord code for the selected rows. -/
theorem caiFuDoubleOnePairChordWordProgram_exact
    (base : RawCode) (sites : PairChordSelectedRows base)
    (binaryLabel : ℕ) :
    (caiFuDoubleOnePairChordWordProgram binaryLabel).run
      (base, (sites.firstRow.val,
        (sites.firstPort.val,
          (sites.secondRow.val, sites.secondPort.val)))) =
      encodeRawCode (caiFuDoubleOnePairChordCode base sites binaryLabel) := by
  rw [caiFuDoubleOnePairChordWordProgram, Program.comp_run,
    caiFuDoubleOnePairChordNumericProgram_exact]
  exact numericRawCodeStatementWord_toNumeric
    (caiFuDoubleOnePairChordCode base sites binaryLabel)

end SymPlGH.Bridge
