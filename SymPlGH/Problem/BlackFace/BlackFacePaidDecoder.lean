module

public import SymPlGH.Problem.BlackFace.BlackFaceLocalScales
public import SymPlGH.Problem.BlackFace.BlackFaceScaleArithmetic
public import SymPlGH.Reduction.ExactProgram
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Decode one written marked checkerboard oracle answer

The selected dart is a numerical compiler parameter. Its black
bit and the validity of the computed checkerboard are proof-only.
The local placement writer supplies one scale record per original
site, with a nullary record at each isolated vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Bridge SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact SymPlGH.TwoSorted
open scoped BigOperators Classical

variable {l r : ℕ} (P : Presentation l r)

/-- The numbered checkerboard of the input has a seed. -/
def HasCheckerboardSeed (input : FieldedInput P × ℕ) : Prop :=
  (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input.1.graph))).1 = true ∧
  ∃ seed : PublicBlackDart input.1.graph, seed.val.val = input.2

/-- A fielded word with its chosen numerical black dart. -/
abbrev SeededCheckerboardInput := {input : FieldedInput P × ℕ // HasCheckerboardSeed P input}

/-- The bit encoding of `SeededCheckerboardInput P`. -/
abbrev seededCheckerboardInputBits : BitEncoding (SeededCheckerboardInput P) :=
  BitEncoding.restrict (prodBitEncoding (fieldedInputBits P) natBitEncoding) (HasCheckerboardSeed P)

namespace SeededCheckerboardInput

variable {P}

/-- The source of a seeded input. -/
abbrev source (input : SeededCheckerboardInput P) := input.val.1

/-- The numbered checkerboard program succeeds on a seeded input. -/
theorem success (input : SeededCheckerboardInput P) :
    (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input.source.graph))).1 = true :=
  input.property.1

/-- The chosen black seed dart. -/
def seed (input : SeededCheckerboardInput P) : PublicBlackDart input.source.graph :=
  Classical.choose input.property.2

/-- The seed of a seeded checkerboard input has the recorded address. -/
theorem seed_address (input : SeededCheckerboardInput P) : input.seed.val.val = input.val.2 :=
  Classical.choose_spec input.property.2

end SeededCheckerboardInput

abbrev F_blackFacePaidDecoder := P.field.toValueCodecPresentation
abbrev BlackFacePaidDecoder.V := valueBitEncoding (F_blackFacePaidDecoder P)
open BlackFacePaidDecoder
abbrev SiteRecord := CheckerboardSiteScaleRecord (F_blackFacePaidDecoder P).K
abbrev BlackFacePaidDecoder.SiteRows := CheckerboardSiteScaleRows (F_blackFacePaidDecoder P).K
abbrev BlackFacePaidDecoder.SiteBits := checkerboardSiteScaleRowsBits (F_blackFacePaidDecoder P)

variable (siteRows : Program (SeededCheckerboardInput P) (SiteRows P) (seededCheckerboardInputBits P) (SiteBits P))
variable (normalizer signedScale productScale traceScale : (F_blackFacePaidDecoder P).K)

/-- Read the marked site ledger and the original scale-marker
words, then recover the answer by one exact field division. -/
def fieldedCheckerboardDecodeProgram :
    Program (SeededCheckerboardInput P × (F_blackFacePaidDecoder P).K) (F_blackFacePaidDecoder P).K
      (prodBitEncoding (seededCheckerboardInputBits P) (V P)) (V P) :=
  let field := F_blackFacePaidDecoder P
  let markers := (fieldedCheckerboardScaleMarkers P).restrictInput (predicate := HasCheckerboardSeed P)
  let fractions := (checkerboardScaleFractionsProgram field normalizer signedScale productScale traceScale).comp
    (siteRows.fanout markers)
  let pair := fractions.comp (projectFirst (seededCheckerboardInputBits P) (V P))
  let numerator := (projectFirst (V P) (V P)).comp pair
  let divisor := (projectSecond (V P) (V P)).comp pair
  let answer := projectSecond (seededCheckerboardInputBits P) (V P)
  let dividend := (bitizedFieldMultiplicationProgram field).comp (numerator.fanout answer)
  (bitizedFieldDivisionProgram field).comp (dividend.fanout divisor)

variable (left : (input : SeededCheckerboardInput P) → Fin input.source.graph.val.leftVertices → SiteRecord P)
variable (right : (input : SeededCheckerboardInput P) → Fin input.source.graph.val.rightVertices → SiteRecord P)

/-- Read the scale at exactly the original site of the written row. -/
def checkerboardSiteScaleFromRows (input : SeededCheckerboardInput P) : PublicBlockVertex input.source.graph → (F_blackFacePaidDecoder P).K :=
  Sum.elim (checkerboardSiteScaleRecordValue ∘ left input) (checkerboardSiteScaleRecordValue ∘ right input)

variable (rowsExact : ∀ input, siteRows.run input = (List.ofFn (left input),List.ofFn (right input)))

attribute [local irreducible] fieldedCheckerboardScaleMarkers checkerboardScaleFractionsProgram

variable {Q : Type} {queryBits : BitEncoding Q} (oracle : Q → (F_blackFacePaidDecoder P).K)
variable (compile : Program (SeededCheckerboardInput P) Q (seededCheckerboardInputBits P) queryBits)
variable (nativeValue : SeededCheckerboardInput P → (F_blackFacePaidDecoder P).K)
variable (placedRead : ∀ input, oracle (compile.run input) = nativeValue input)
variable (localValues : ∀ input,
  normalizer^input.source.graph.val.edges.length * nativeValue input =
    checkerboardCouponScale input.source input.success input.seed productScale traceScale
      (checkerboardSiteScaleFromRows P left right input) (fun _ => signedScale) * fieldedValue P input.source)
variable (siteLive : ∀ input v, checkerboardSiteScaleFromRows P left right input v ≠ 0)
variable (signedLive : signedScale ≠ 0) (productLive : productScale ≠ 0) (traceLive : traceScale ≠ 0)

end SymPlGH.Record
