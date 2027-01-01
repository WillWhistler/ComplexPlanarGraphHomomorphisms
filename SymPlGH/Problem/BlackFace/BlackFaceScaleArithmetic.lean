module

public import SymPlGH.Problem.BlackFace.BlackFaceScaleMarkers
public import SymPlGH.Bridge.Challenge.ChallengeFieldListProduct
public import SymPlGH.Statement.FieldPowerProgram

/-!
# Presented-field arithmetic for the written coupon scales

A site record contains its root factor, its literal consecutive
split factors, its arm marker word and the common unit/read factor
per arm. An empty arm and split word uses only the root factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured PlanarCounting.Statement

abbrev U_blackFaceScaleArithmetic := listBitEncoding unitBitEncoding

abbrev BlackFaceScaleArithmetic.V {dim : ℕ} (field : SymPlGH.Statement.Presentation dim) : BitEncoding field.K :=
  valueBitEncoding field
open BlackFaceScaleArithmetic

variable {dim : ℕ}

/-- Power over the public exact field, charged to an actual marker word. -/
def checkerboardScalePowerProgram (field : SymPlGH.Statement.Presentation dim) :
    Program (field.K × List Unit) field.K (prodBitEncoding (V field) U_blackFaceScaleArithmetic) (V field) :=
  let adapters := presentation_value_encoding_adapters field
  adapters.toStatementProgram.comp
    (field.fieldPowerMarkersProgram.comp (adapters.toCoordinatesProgram.mapFirst U_blackFaceScaleArithmetic))

/-- The scale power program raises the scale to the length of the word. -/
@[simp] theorem checkerboardScalePowerProgram_run (field : SymPlGH.Statement.Presentation dim) (a : field.K) (word : List Unit) :
    (checkerboardScalePowerProgram field).run (a,word) = a^word.length := by
  simp [checkerboardScalePowerProgram,ValueEncodingAdapters.toCoordinatesProgram,ValueEncodingAdapters.toStatementProgram]

/-- Root, split factors, arm markers and the per-arm scale. -/
abbrev CheckerboardSiteScaleRecord (K : Type) := (K × List K) × (List Unit × K)

/-- The bit encoding of `CheckerboardSiteScaleRecord field.K`. -/
abbrev checkerboardSiteScaleRecordBits (field : SymPlGH.Statement.Presentation dim) : BitEncoding (CheckerboardSiteScaleRecord field.K) :=
  prodBitEncoding (prodBitEncoding (V field) (listBitEncoding (V field))) (prodBitEncoding U_blackFaceScaleArithmetic (V field))

/-- The value of a site scale record. -/
def checkerboardSiteScaleRecordValue {K : Type} [CommMonoid K] (site : CheckerboardSiteScaleRecord K) : K :=
  site.1.1 * site.1.2.prod * site.2.2 ^ site.2.1.length

/-- Consume the exact multipliers attached to one placed site. -/
def checkerboardSiteScaleProgram (field : SymPlGH.Statement.Presentation dim) :
    Program (CheckerboardSiteScaleRecord field.K) field.K (checkerboardSiteScaleRecordBits field) (V field) := by
  let value := V field
  let mul := bitizedFieldMultiplicationProgram field
  let group := prodBitEncoding value (listBitEncoding value)
  let arm := prodBitEncoding U_blackFaceScaleArithmetic value
  let rootSplit := projectFirst group arm
  let arms := (checkerboardScalePowerProgram field).comp ((swapProduct U_blackFaceScaleArithmetic value).comp (projectSecond group arm))
  let root := (projectFirst value (listBitEncoding value)).comp rootSplit
  let splits := (bitizedFieldListProductProgram field).comp
    ((projectSecond value (listBitEncoding value)).comp rootSplit)
  exact mul.comp ((mul.comp (root.fanout splits)).fanout arms)

/-- Running `checkerboardSiteScaleProgram` on `site` returns `checkerboardSiteScaleRecordValue
    site`. -/
@[simp] theorem checkerboardSiteScaleProgram_run (field : SymPlGH.Statement.Presentation dim) (site : CheckerboardSiteScaleRecord field.K) :
    (checkerboardSiteScaleProgram field).run site = checkerboardSiteScaleRecordValue site := by
  rcases site with ⟨⟨root,splits⟩,⟨arms,base⟩⟩
  simp only [checkerboardSiteScaleProgram,checkerboardSiteScaleRecordValue,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,swapProduct_run,checkerboardScalePowerProgram_run,
    bitizedFieldMultiplicationProgram_run,bitizedFieldListProductProgram_run]

/-- The two original shore families, including nullary records. -/
abbrev CheckerboardSiteScaleRows (K : Type) := List (CheckerboardSiteScaleRecord K) × List (CheckerboardSiteScaleRecord K)

/-- The bit encoding of `CheckerboardSiteScaleRows field.K`. -/
abbrev checkerboardSiteScaleRowsBits (field : SymPlGH.Statement.Presentation dim) : BitEncoding (CheckerboardSiteScaleRows field.K) :=
  prodBitEncoding (listBitEncoding (checkerboardSiteScaleRecordBits field)) (listBitEncoding (checkerboardSiteScaleRecordBits field))

/-- The polynomial-time program sending `sites` to `(sites.1.map
    checkerboardSiteScaleRecordValue).prod * (sites.2.map checkerboardSiteScaleRecordValue).prod`. -/
def checkerboardSiteScaleRowsProgram (field : SymPlGH.Statement.Presentation dim) :
    Program (CheckerboardSiteScaleRows field.K) field.K (checkerboardSiteScaleRowsBits field) (V field) :=
  let row := (bitizedFieldListProductProgram field).comp
    (mapFramedList (checkerboardSiteScaleProgram field))
  (bitizedFieldMultiplicationProgram field).comp (row.parallel row)

/-- The site scale rows program returns the product of the record values of all left and all right
    site rows. -/
@[simp] theorem checkerboardSiteScaleRowsProgram_run (field : SymPlGH.Statement.Presentation dim) (sites : CheckerboardSiteScaleRows field.K) :
    (checkerboardSiteScaleRowsProgram field).run sites =
      (sites.1.map checkerboardSiteScaleRecordValue).prod * (sites.2.map checkerboardSiteScaleRecordValue).prod := by
  rcases sites with ⟨left,right⟩
  simp only [checkerboardSiteScaleRowsProgram,Program.comp_run,Program.parallel_run,bitizedFieldMultiplicationProgram_run,
    bitizedFieldListProductProgram_run,mapFramedList_run]
  rw [funext (checkerboardSiteScaleProgram_run field)]

/-- A numerator multiplier and the exact site, signed-edge and
face denominator for decoding one closed oracle answer. -/
def checkerboardScaleFractionsProgram (field : SymPlGH.Statement.Presentation dim)
    (normalizer signedScale productScale traceScale : field.K) :
    Program (CheckerboardSiteScaleRows field.K × CheckerboardScaleMarkers) (field.K × field.K)
      (prodBitEncoding (checkerboardSiteScaleRowsBits field) checkerboardScaleMarkerBits) (prodBitEncoding (V field) (V field)) := by
  let W := prodBitEncoding U_blackFaceScaleArithmetic U_blackFaceScaleArithmetic
  let S := checkerboardSiteScaleRowsBits field
  let input := prodBitEncoding S checkerboardScaleMarkerBits
  let markers := projectSecond S checkerboardScaleMarkerBits
  let edges := (projectFirst U_blackFaceScaleArithmetic U_blackFaceScaleArithmetic).comp ((projectFirst W W).comp markers)
  let signed := (projectSecond U_blackFaceScaleArithmetic U_blackFaceScaleArithmetic).comp ((projectFirst W W).comp markers)
  let products := (projectFirst U_blackFaceScaleArithmetic U_blackFaceScaleArithmetic).comp ((projectSecond W W).comp markers)
  let counits := (projectSecond U_blackFaceScaleArithmetic U_blackFaceScaleArithmetic).comp ((projectSecond W W).comp markers)
  let power (base : field.K) (word : Program _ (List Unit) input U_blackFaceScaleArithmetic) :=
    (checkerboardScalePowerProgram field).comp ((constant input (V field) base).fanout word)
  let sites := (checkerboardSiteScaleRowsProgram field).comp (projectFirst S checkerboardScaleMarkerBits)
  let mul := bitizedFieldMultiplicationProgram field
  let face := mul.comp ((power traceScale counits).fanout (power productScale products))
  let internal := mul.comp (sites.fanout (power signedScale signed))
  exact (power normalizer edges).fanout (mul.comp (internal.fanout face))

/-- The scale fractions program returns the normalizer raised to the first marker count, and the
    product of the site scales with the signed, trace and product scales raised to their marker
    counts. -/
@[simp] theorem checkerboardScaleFractionsProgram_run (field : SymPlGH.Statement.Presentation dim)
    (normalizer signedScale productScale traceScale : field.K)
    (sites : CheckerboardSiteScaleRows field.K) (markers : CheckerboardScaleMarkers) :
    (checkerboardScaleFractionsProgram field normalizer signedScale productScale traceScale).run (sites,markers) =
      (normalizer^markers.1.1.length,
        (checkerboardSiteScaleRowsProgram field).run sites * signedScale^markers.1.2.length *
          (traceScale^markers.2.2.length * productScale^markers.2.1.length)) := by
  simp only [checkerboardScaleFractionsProgram,Program.fanout_run,Program.comp_run,constant_run,projectFirst_run,
    projectSecond_run,checkerboardScalePowerProgram_run,bitizedFieldMultiplicationProgram_run]

end SymPlGH.Record
