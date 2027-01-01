module

public import SymPlGH.Hardness.Sorted.CyclesExtractLive
public import SymPlGH.Bridge.Challenge.ChallengeRawCodeSerializer
public import SymPlGH.Bridge.Challenge.ChallengeClosedOfficialEncoding
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import SymPlGH.Reduction.StructuredFiniteQueryPrecompose
public import SymPlGH.Reduction.StructuredFiniteQueryChangeSemantics
public import SymPlGH.Reduction.StructuredFiniteQueryRecodeValues
public import SymPlGH.Bridge.PlanarHomFieldAnswerRecode
public import SymPlGH.Bridge.PlanarHomFieldAnswerReverse
public import PlanarHom.LocalListRecode
public import PlanarHom.LocalProductRecode
public import SymPlGH.Problem.Four.FourPortZeroPinSampleGrid
public import SymPlGH.Complexity.Structured.UnaryMultiplication

/-!
# The costed reduction of the extraction source to the host

See Lemma 27.12. The printed query words of a checked source are
the numeric forms of plane inputs of the extraction palette; a costed
map reads them as plane inputs (`toPlaneProgram`, by the official raw-code
serializer). The recovery maps the host answers into the field of the
Boolean language, scales them by the powers of two of the value chain and
runs the zero-pin recovery at the nodes `2, 4, …`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev NR_cyclesExtractReduce := numericRowBitEncoding
abbrev CyclesExtractReduce.NC := numericCodeBitEncoding
open CyclesExtractReduce

/-- Numeric rows from the source code to the local code. -/
theorem fp_rowRecode : FP rowE (PlanarHom.Complexity.BitEncoding.ofLocal NR_cyclesExtractReduce) id := by
  have h1 : FP rowE (bNat.prod (LocalListRecode.localListEncoding bNat)) id :=
    ((fp_fst bNat bNat.list).pair ((fp_snd bNat bNat.list).comp
      (LocalListRecode.fp_recode bNat))).congr fun _ => rfl
  exact (h1.comp (LocalProductRecode.fp_recode bNat (LocalListRecode.localListEncoding bNat))).transportOutput
    (fun _ => rfl)

/-- Recoding rows between the two row encodings is polynomial-time computable. -/
theorem fp_rowsRecode : FP rowE.list
    (PlanarHom.Complexity.BitEncoding.ofLocal (SymPlGH.listBitEncoding NR_cyclesExtractReduce)) id := by
  have h := (ListMapMachines.fp_map rowE _ id fp_rowRecode).comp
    (LocalListRecode.fp_recode (PlanarHom.Complexity.BitEncoding.ofLocal NR_cyclesExtractReduce))
  exact (h.transportOutput (fun _ => rfl)).congr fun xs => List.map_id xs

/-- **Numeric codes from the source code to the local code.** -/
theorem fp_codeRecode : FP codeE (PlanarHom.Complexity.BitEncoding.ofLocal NC) id := by
  let LR := PlanarHom.Complexity.BitEncoding.ofLocal (SymPlGH.listBitEncoding NR_cyclesExtractReduce)
  have hsides : FP (rowE.list.prod rowE.list)
      (PlanarHom.Complexity.BitEncoding.ofLocal (SymPlGH.prodBitEncoding (SymPlGH.listBitEncoding NR_cyclesExtractReduce)
        (SymPlGH.listBitEncoding NR_cyclesExtractReduce))) id := by
    have h := (((fp_fst rowE.list rowE.list).comp fp_rowsRecode).pair
      ((fp_snd rowE.list rowE.list).comp fp_rowsRecode)).comp (LocalProductRecode.fp_recode LR LR)
    exact (h.transportOutput (fun _ => rfl)).congr fun _ => rfl
  have h := ((fp_fst bNat (rowE.list.prod rowE.list)).pair
    ((fp_snd bNat (rowE.list.prod rowE.list)).comp hsides)).comp
    (LocalProductRecode.fp_recode bNat _)
  exact (h.transportOutput (fun _ => rfl)).congr fun _ => rfl

variable {d : ℕ} (P : Presentation d)

/-- The numeric words of plane inputs. -/
def IsPlaneWord (q : NumericCode) : Prop := ∃ x : PlaneInput P, x.val.toNumeric = q

/-- **The plane input of a numeric word.** -/
def toPlaneProgram :
    Program {q : NumericCode // IsPlaneWord P q} (PlaneInput P)
      (SymPlGH.BitEncoding.restrict NC (IsPlaneWord P)) (planeInputBitEncoding P) :=
  Program.ofPolytime _ _ (fun q => Classical.choose q.property) (by
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding (rawFunction := numericRawCodeStatementWord)
      (rawInputEncoding := NC) (rawOutputEncoding := alphabetWordBitEncoding)
      (inputMap := fun q : {q : NumericCode // IsPlaneWord P q} => q.val)
    · intro q
      rfl
    · intro q
      have hq := Classical.choose_spec q.property
      change encodeAlphabetWord (numericRawCodeStatementWord q.val) =
        encodeAlphabetWord (encodeRawCode (Classical.choose q.property).val)
      have h2 : numericRawCodeStatementWord q.val =
          encodeRawCode (Classical.choose q.property).val := by
        have := numericRawCodeStatementWord_toNumeric (Classical.choose q.property).val
        rw [hq] at this
        exact this
      rw [h2]
    · exact numericRawCodeSerializerProgram.polytime)

/-! ### The recovery -/

section Recovery

open SymPlGH.SheetSelector SymPlGH.Problem.CSP

variable (P2 : Presentation 2)

abbrev RawBits_cyclesExtractReduce := RawInstance.complexityBitEncoding
abbrev Unary_cyclesExtractReduce := unaryNatBitEncoding

/-- A fixed base to a source-paid unary count. -/
def basePowerProgram (base : P2.K) (count : Program RawInstance ℕ RawBits_cyclesExtractReduce Unary_cyclesExtractReduce) :
    Program RawInstance P2.K RawBits_cyclesExtractReduce P2.bitEncoding :=
  P2.fieldPowerMarkersProgram.comp ((constant RawBits_cyclesExtractReduce P2.bitEncoding base).fanout (unaryMarkers.comp count))

/-- The program returns the base raised to the count. -/
theorem basePowerProgram_run (base : P2.K) (count : Program RawInstance ℕ RawBits_cyclesExtractReduce Unary_cyclesExtractReduce)
    (input : RawInstance) : (basePowerProgram P2 base count).run input = base ^ (count.run input) := by
  simp [basePowerProgram, unaryMarkers]

/-- A constant multiple of a unary count. -/
def scaledCountProgram (k : ℕ) (count : Program RawInstance ℕ RawBits_cyclesExtractReduce Unary_cyclesExtractReduce) :
    Program RawInstance ℕ RawBits_cyclesExtractReduce Unary_cyclesExtractReduce :=
  mulUnary.comp ((constant RawBits_cyclesExtractReduce Unary_cyclesExtractReduce k).fanout count)

/-- The program returns `k` times the count. -/
theorem scaledCountProgram_run (k : ℕ) (count : Program RawInstance ℕ RawBits_cyclesExtractReduce Unary_cyclesExtractReduce)
    (input : RawInstance) : (scaledCountProgram k count).run input = k * count.run input := by
  simp [scaledCountProgram]

/-- The scale of the samples: `2^{mV + eS} / 2^{eV + mS}`. -/
def sampleScaleProgram (m e : ℕ) : Program RawInstance P2.K RawBits_cyclesExtractReduce P2.bitEncoding :=
  let V := SymPlGH.Bridge.RawInstance.variableCountUnaryProgram
  let S := zeroPinScopeCountProgram
  let up := P2.multiplicationProgram.comp
    ((basePowerProgram P2 2 (scaledCountProgram m V)).fanout (basePowerProgram P2 2 (scaledCountProgram e S)))
  let down := P2.multiplicationProgram.comp
    ((basePowerProgram P2 (2 : P2.K)⁻¹ (scaledCountProgram e V)).fanout
      (basePowerProgram P2 (2 : P2.K)⁻¹ (scaledCountProgram m S)))
  P2.multiplicationProgram.comp (up.fanout down)

/-- The scale of the samples. -/
def sampleScale (m e : ℕ) (input : RawInstance) : P2.K :=
  (2 : P2.K) ^ (m * input.variableCount) * (2 : P2.K) ^ (e * input.scopeEntryCount) *
    (((2 : P2.K)⁻¹) ^ (e * input.variableCount) * ((2 : P2.K)⁻¹) ^ (m * input.scopeEntryCount))

/-- The program computes `sampleScale`. -/
theorem sampleScaleProgram_run (m e : ℕ) (input : RawInstance) :
    (sampleScaleProgram P2 m e).run input = sampleScale P2 m e input := by
  simp [sampleScaleProgram, sampleScale, basePowerProgram_run, scaledCountProgram_run,
    zeroPinScopeCountProgram_run, SymPlGH.Bridge.RawInstance.variableCountUnaryProgram_run]

/-- Multiply a sample by the retained scale. -/
def scaleClient : Program (P2.K × P2.K) P2.K
    (prodBitEncoding P2.bitEncoding P2.bitEncoding) P2.bitEncoding :=
  P2.multiplicationProgram

abbrev CyclesExtractReduce.SampleBits := prodBitEncoding (listBitEncoding P2.bitEncoding) (listBitEncoding P2.bitEncoding)

/-- **The recovery program**: the nodes `2, 4, …, 2^{m S + 1}`, the scaled
answers, and the zero-pin recovery `root`. -/
def extractionRecoverProgram (m e : ℕ)
    (root : Program (RawInstance × (List P2.K × List P2.K)) P2.K
      (prodBitEncoding RawBits_cyclesExtractReduce (SampleBits P2)) P2.bitEncoding) :
    Program (RawInstance × List P2.K) P2.K
      (prodBitEncoding RawBits_cyclesExtractReduce (listBitEncoding P2.bitEncoding)) P2.bitEncoding :=
  let values := listBitEncoding P2.bitEncoding
  let raw := projectFirst RawBits_cyclesExtractReduce values
  let answers := projectSecond RawBits_cyclesExtractReduce values
  let scale := (sampleScaleProgram P2 m e).comp raw
  let scaled := (retainedWordRow (scaleClient P2)).comp (scale.fanout answers)
  let nodes := (zeroPinSampleNodesProgram P2 m).comp raw
  root.comp (raw.fanout (nodes.fanout scaled))

/-- The recovery program runs the root program on the input with the powers of two as nodes and the
    scaled answers. -/
theorem extractionRecoverProgram_run (m e : ℕ)
    (root : Program (RawInstance × (List P2.K × List P2.K)) P2.K
      (prodBitEncoding RawBits_cyclesExtractReduce (SampleBits P2)) P2.bitEncoding)
    (input : RawInstance) (answers : List P2.K) :
    (extractionRecoverProgram P2 m e root).run (input, answers) =
      root.run (input, (List.ofFn fun i : Fin (m * input.scopeEntryCount + 1) => (2 : P2.K) ^ (i.val + 1),
        answers.map fun x => sampleScale P2 m e input * x)) := by
  simp only [extractionRecoverProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, retainedWordRow_run, scaleClient, P2.multiplicationProgram_run,
    sampleScaleProgram_run, zeroPinSampleNodesProgram_run]

end Recovery


end SymPlGH.Hardness.Sorted.Cycles.Extract
