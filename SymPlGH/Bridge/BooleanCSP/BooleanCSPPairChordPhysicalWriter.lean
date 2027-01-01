module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordRawInstanceProgram
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordRotationAcceptance
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawIncidencePhysicalRowsPrinter
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPlanarSigningProgram
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Source-paid physical writer for one planar pair chord

The input carries a certified planar incidence source and four encoded
row/port positions. The standard TM2 program prints the numeric CSP
with one appended fixed-label binary constraint and the two enlarged
physical variable rows. The base-incidence serializer then
prints the exact official raw-code word. On named same-face sites, the
physical output is the word of a certified planar source and has the
fixed-language partition function stated below.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPPairChordPhysicalWriter := natBitEncoding
private abbrev L := listBitEncoding N_booleanCSPPairChordPhysicalWriter
private abbrev LL := listBitEncoding L
abbrev BooleanCSPPairChordPhysicalWriter.SourceBits := prodBitEncoding RawInstance.complexityBitEncoding
  rawCodeBitEncoding
open BooleanCSPPairChordPhysicalWriter

/-- The input of the physical pair-chord writer: a raw instance, a raw code and the row controls. -/
abbrev PairChordPhysicalInput := (RawInstance × RawCode) × PairChordRowControls
/-- The bit encoding of `PairChordPhysicalInput`, as pairs of `SourceBits` and
    `pairChordRowControlsBitEncoding`. -/
abbrev pairChordPhysicalInputBitEncoding : BitEncoding PairChordPhysicalInput :=
  prodBitEncoding SourceBits pairChordRowControlsBitEncoding

/-- The polynomial-time program sending `raw` to `raw.edgeCount`. -/
noncomputable def rawCodeEdgeCountProgram :
    Program RawCode ℕ rawCodeBitEncoding N_booleanCSPPairChordPhysicalWriter :=
  (projectFirst N_booleanCSPPairChordPhysicalWriter
    (prodBitEncoding (listBitEncoding numericRowBitEncoding)
      (listBitEncoding numericRowBitEncoding))).comp
        Gaussian.rawCodeToNumericProgram

/-- The edge count program computes the edge count of a raw code. -/
@[simp] theorem rawCodeEdgeCountProgram_run (raw : RawCode) :
    rawCodeEdgeCountProgram.run raw = raw.edgeCount := rfl

/-- The program writing the physical base incidence after one pair chord. -/
noncomputable def pairChordPhysicalRawProgram (pairLabel : ℕ) :
    Program PairChordPhysicalInput PhysicalBooleanCSPBaseIncidence
      pairChordPhysicalInputBitEncoding
      physicalBooleanCSPBaseIncidenceBitEncoding := by
  let I := pairChordPhysicalInputBitEncoding
  let B := RawInstance.complexityBitEncoding
  let R := rawCodeBitEncoding
  let C := pairChordRowControlsBitEncoding
  let source : Program _ (RawInstance × RawCode) I SourceBits :=
    projectFirst SourceBits C
  let code : Program _ RawInstance I B := (projectFirst B R).comp source
  let raw : Program _ RawCode I R := (projectSecond B R).comp source
  let controls : Program _ PairChordRowControls I C :=
    projectSecond SourceBits C
  let firstRow : Program _ ℕ I N_booleanCSPPairChordPhysicalWriter :=
    (projectFirst N_booleanCSPPairChordPhysicalWriter (prodBitEncoding N_booleanCSPPairChordPhysicalWriter (prodBitEncoding N_booleanCSPPairChordPhysicalWriter N_booleanCSPPairChordPhysicalWriter))).comp controls
  let tail₁ : Program _ (ℕ × (ℕ × ℕ)) I
      (prodBitEncoding N_booleanCSPPairChordPhysicalWriter (prodBitEncoding N_booleanCSPPairChordPhysicalWriter N_booleanCSPPairChordPhysicalWriter)) :=
    (projectSecond N_booleanCSPPairChordPhysicalWriter (prodBitEncoding N_booleanCSPPairChordPhysicalWriter (prodBitEncoding N_booleanCSPPairChordPhysicalWriter N_booleanCSPPairChordPhysicalWriter))).comp controls
  let tail₂ : Program _ (ℕ × ℕ) I (prodBitEncoding N_booleanCSPPairChordPhysicalWriter N_booleanCSPPairChordPhysicalWriter) :=
    (projectSecond N_booleanCSPPairChordPhysicalWriter (prodBitEncoding N_booleanCSPPairChordPhysicalWriter N_booleanCSPPairChordPhysicalWriter)).comp tail₁
  let secondRow : Program _ ℕ I N_booleanCSPPairChordPhysicalWriter := (projectFirst N_booleanCSPPairChordPhysicalWriter N_booleanCSPPairChordPhysicalWriter).comp tail₂
  let oldRows := rawIncidenceVariableRowsProgram.comp raw
  let edgeCount := rawCodeEdgeCountProgram.comp raw
  let targetRows := pairChordRowsProgram.comp
    ((edgeCount.fanout oldRows).fanout controls)
  let targetCode := (pairChordRawInstanceProgram pairLabel).comp
    (code.fanout (firstRow.fanout secondRow))
  exact targetCode.fanout targetRows

/-- The raw pair chord program writes the extended raw instance and its geometry. -/
@[simp] theorem pairChordPhysicalRawProgram_run
    (pairLabel : ℕ) (code : RawInstance) (raw : RawCode)
    (controls : PairChordRowControls) :
    (pairChordPhysicalRawProgram pairLabel).run ((code, raw), controls) =
      ((pairChordRawInstanceProgram pairLabel).run
        (code, (controls.1, controls.2.2.1)),
       pairChordRowsProgram.run
         ((raw.edgeCount, raw.left.map (fun row => row.ports.map Fin.val)),
           controls)) := by
  simp [pairChordPhysicalRawProgram]

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- The certified input of the pair-chord writer. -/
abbrev PairChordCertifiedInput :=
  FixedLanguageRawPlanarIncidenceSource P language × PairChordRowControls

/-- The bit encoding of `PairChordCertifiedInput P language`. -/
noncomputable abbrev pairChordCertifiedInputBitEncoding :
    BitEncoding (PairChordCertifiedInput P language) :=
  prodBitEncoding (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
    pairChordRowControlsBitEncoding

/-- The polynomial-time program sending `input` to `(pairChordPhysicalRawProgram
    language.signatureCount).run (input.1.val, input.2)`. -/
noncomputable def pairChordPhysicalProgram :
    Program (PairChordCertifiedInput P language)
      PhysicalBooleanCSPBaseIncidence
      (pairChordCertifiedInputBitEncoding P language)
      physicalBooleanCSPBaseIncidenceBitEncoding :=
  (pairChordPhysicalRawProgram language.signatureCount).restrictFirstInput

/-- The pair chord program writes the extended instance with a new pair label. -/
@[simp] theorem pairChordPhysicalProgram_run
    (input : PairChordCertifiedInput P language) :
    (pairChordPhysicalProgram P language).run input =
      (pairChordPhysicalRawProgram language.signatureCount).run
        (input.1.val, input.2) := rfl

end SymPlGH.Bridge
