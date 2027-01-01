module

public import SymPlGH.Source.Numeric.NumericPhysicalFaceGaugeWholeProgram
public import SymPlGH.Source.Numeric.NumericPhysicalChargeRequestsProgram

/-!
# Complete source-paid physical face-gauge printer

The local-prefix and root signed requests are computed from the same
map and certificate tables used by the face-row compiler. The only
additional inputs are the fixed-family label row and the dual-root
face identifier.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_numericPhysicalFaceGaugeFullProgram := natBitEncoding
abbrev LN_numericPhysicalFaceGaugeFullProgram := listBitEncoding N_numericPhysicalFaceGaugeFullProgram
abbrev NumericPhysicalFaceGaugeFullProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN_numericPhysicalFaceGaugeFullProgram LN_numericPhysicalFaceGaugeFullProgram) N_numericPhysicalFaceGaugeFullProgram
open NumericPhysicalFaceGaugeFullProgram
abbrev NumericPhysicalFaceGaugeFullProgram.SourceEncoding := prodBitEncoding HeaderEncoding LN_numericPhysicalFaceGaugeFullProgram
abbrev InputEncoding_numericPhysicalFaceGaugeFullProgram :=
  prodBitEncoding (prodBitEncoding SourceEncoding LN_numericPhysicalFaceGaugeFullProgram) N_numericPhysicalFaceGaugeFullProgram

/-- Print the complete fixed-language face-gauge code, including all
physical signed-charge requests, in standard TM2 time. -/
noncomputable def numericPhysicalFaceGaugeFullProgram
    (faceCount : ℕ) :
    Program
      (((((List ℕ × List ℕ) × ℕ) × List ℕ) × List ℕ) × ℕ)
      RawInstance InputEncoding_numericPhysicalFaceGaugeFullProgram
      RawInstance.complexityBitEncoding := by
  let sourceLabels : Program _ _ InputEncoding_numericPhysicalFaceGaugeFullProgram
      (prodBitEncoding SourceEncoding LN_numericPhysicalFaceGaugeFullProgram) :=
    projectFirst (prodBitEncoding SourceEncoding LN_numericPhysicalFaceGaugeFullProgram) N_numericPhysicalFaceGaugeFullProgram
  let dualRoot : Program _ _ InputEncoding_numericPhysicalFaceGaugeFullProgram N_numericPhysicalFaceGaugeFullProgram :=
    projectSecond (prodBitEncoding SourceEncoding LN_numericPhysicalFaceGaugeFullProgram) N_numericPhysicalFaceGaugeFullProgram
  let source : Program _ _ InputEncoding_numericPhysicalFaceGaugeFullProgram SourceEncoding :=
    (projectFirst SourceEncoding LN_numericPhysicalFaceGaugeFullProgram).comp sourceLabels
  let requests : Program _ _ InputEncoding_numericPhysicalFaceGaugeFullProgram
      (listBitEncoding (prodBitEncoding
        (prodBitEncoding N_numericPhysicalFaceGaugeFullProgram N_numericPhysicalFaceGaugeFullProgram)
        (listBitEncoding (prodBitEncoding N_numericPhysicalFaceGaugeFullProgram boolBitEncoding)))) :=
    numericPhysicalChargeRequestsProgram.comp
      (source.fanout dualRoot)
  let rootRequests : Program _ _ InputEncoding_numericPhysicalFaceGaugeFullProgram
      (prodBitEncoding N_numericPhysicalFaceGaugeFullProgram
        (listBitEncoding (prodBitEncoding
          (prodBitEncoding N_numericPhysicalFaceGaugeFullProgram N_numericPhysicalFaceGaugeFullProgram)
          (listBitEncoding (prodBitEncoding N_numericPhysicalFaceGaugeFullProgram boolBitEncoding))))) :=
    dualRoot.fanout requests
  exact (numericPhysicalFaceGaugeWholeProgram faceCount).comp
    (sourceLabels.fanout rootRequests)

/-- The full face gauge program is the whole program with the computed charge requests. -/
@[simp] theorem numericPhysicalFaceGaugeFullProgram_run
    (faceCount : ℕ)
    (source : ((List ℕ × List ℕ) × ℕ) × List ℕ)
    (labels : List ℕ) (dualRoot : ℕ) :
    (numericPhysicalFaceGaugeFullProgram faceCount).run
      ((source, labels), dualRoot) =
      (numericPhysicalFaceGaugeWholeProgram faceCount).run
        ((source, labels),
          (dualRoot,
            numericPhysicalChargeRequestsProgram.run
              (source, dualRoot))) :=
  rfl

end SymPlGH.Source
