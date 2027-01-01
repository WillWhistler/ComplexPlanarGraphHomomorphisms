module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPlacedBlocksCertificate

/-!
# Supplied costed wire signing for ordinary matchgate assembly

The local chart records and augmented mode order are the already
checked physical compiler output. A separate costed resource prints
one oriented `+1` or `-1` wire record per public edge. This interface
does not assert that a Kasteleyn signing exists or that its Pfaffian
evaluates the ordinary Holant sum. Both obligations remain explicit.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Problem.Matching
open SymPlGH.Problem.Gaussian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {P : Presentation 2}

noncomputable abbrev ordinaryEdgeListEncoding
    (P : Presentation 2) :=
  listBitEncoding (ordinaryGlobalEdgeEncoding P)

abbrev ordinaryIndexedSignEncoding :=
  prodBitEncoding natBitEncoding boolBitEncoding

/-- Physical TM2 printer for one oriented signed wire record. The
index pays for its binary endpoint shifts, while the bit selects an
exact fixed-field coefficient `-1` or `+1`. -/
noncomputable def ordinarySignedWireEntryProgram
    (P : Presentation 2) :
    Program (ℕ × Bool) (NumericWeightedEdge P.K)
      ordinaryIndexedSignEncoding
      (ordinaryGlobalEdgeEncoding P) := by
  let index := projectFirst natBitEncoding
    boolBitEncoding
  let bit := projectSecond natBitEncoding
    boolBitEncoding
  let endpoints :=
    (SymPlGH.Complexity.TM2NatShift.doubleProgram.fanout
      SymPlGH.Complexity.TM2NatShift.doubleAddOneProgram).comp
        index
  let negative := constant ordinaryIndexedSignEncoding
    P.bitEncoding (-1 : P.K)
  let positive := constant ordinaryIndexedSignEncoding
    P.bitEncoding (1 : P.K)
  let sign := (selectByBool P.bitEncoding).comp
    (bit.fanout (negative.fanout positive))
  exact endpoints.fanout sign

/-- The signed wire entry of pair `i` has weight `-1` or `1` according to the bit. -/
@[simp] theorem ordinarySignedWireEntryProgram_run
    (P : Presentation 2) (index : ℕ) (bit : Bool) :
    (ordinarySignedWireEntryProgram P).run (index, bit) =
      ((2 * index, 2 * index + 1),
        if bit then (-1 : P.K) else 1) := rfl

/-- Enumerate source-paid sign bits and print their exact oriented
wire records in public edge order. -/
noncomputable def ordinarySignedWireRecordsProgram
    (P : Presentation 2) :
    Program (List Bool)
      (List (NumericWeightedEdge P.K))
      (listBitEncoding boolBitEncoding)
      (ordinaryEdgeListEncoding P) :=
  (mapFramedList (ordinarySignedWireEntryProgram P)).comp
    (enumerateFramedList boolBitEncoding)

/-- The signed wire records program writes the signed wire records. -/
@[simp] theorem ordinarySignedWireRecordsProgram_run
    (P : Presentation 2) (bits : List Bool) :
    (ordinarySignedWireRecordsProgram P).run bits =
      canonicalWireEdges bits.length
        (fun edge =>
          if bits[edge.val] then (-1 : P.K) else 1) := by
  rw [ordinarySignedWireRecordsProgram,
    Program.comp_run, mapFramedList_run,
    enumerateFramedList_run]
  rw [canonicalWireEdges,
    List.mapIdx_eq_ofFn, List.ofFn_eq_map]
  simp only [List.map_map]
  rw [List.ofFn_eq_map]
  apply List.map_congr_left
  intro edge _
  simp only [Function.comp_apply,
    ordinarySignedWireEntryProgram_run]
  simp

/-- A supplied polynomial-time wire-record printer. Every official
input receives precisely one `(2e,2e+1,±1)` record per edge. The
existential sign function specifies the printed records; its
computation is paid for by `records`, not assumed free. -/
structure OrdinaryCostedWireSigning
    (P : Presentation 2) where
  records : Program (PlaneInput P)
    (List (NumericWeightedEdge P.K))
    (planeInputBitEncoding P)
    (ordinaryEdgeListEncoding P)
  canonical : ∀ input : PlaneInput P,
    ∃ weight : Fin input.val.edgeCount → P.K,
      (∀ edge, weight edge = 1 ∨ weight edge = -1) ∧
      records.run input =
        canonicalWireEdges input.val.edgeCount weight

/-- Any costed program printing exactly one Boolean bit per public
edge induces a costed signed-wire printer. This construction handles
record enumeration and exact number-field coefficients; a later
Kasteleyn routine need only supply the bits and length proof. -/
noncomputable def OrdinaryCostedWireSigning.ofBits
    (P : Presentation 2)
    (bits : Program (PlaneInput P) (List Bool)
      (planeInputBitEncoding P)
      (listBitEncoding boolBitEncoding))
    (hlen : ∀ input : PlaneInput P,
      (bits.run input).length = input.val.edgeCount) :
    OrdinaryCostedWireSigning P where
  records := (ordinarySignedWireRecordsProgram P).comp bits
  canonical := by
    intro input
    let weight : Fin input.val.edgeCount → P.K :=
      fun edge =>
        if (bits.run input)[Fin.cast (hlen input).symm edge]
        then -1 else 1
    refine ⟨weight, ?_, ?_⟩
    · intro edge
      by_cases hbit :
          (bits.run input)[Fin.cast (hlen input).symm edge] = true
      · right
        change (if (bits.run input)[Fin.cast (hlen input).symm edge]
          then (-1 : P.K) else 1) = -1
        simp [hbit]
      · left
        change (if (bits.run input)[Fin.cast (hlen input).symm edge]
          then (-1 : P.K) else 1) = 1
        simp [hbit]
    · rw [Program.comp_run,
        ordinarySignedWireRecordsProgram_run]
      unfold canonicalWireEdges
      rw [List.ofFn_congr (hlen input)]
      apply congrArg List.ofFn
      funext edge
      simp [weight]

/-- The original all-positive wire printer is a valid costed signing.
It is useful for tests, but the two-parallel-edge example proves it
cannot support the ordinary contraction identity for all charts. -/
noncomputable def ordinaryUnitWireSigning
    (P : Presentation 2) :
    OrdinaryCostedWireSigning P where
  records := (rawCodeOrdinaryWireRecordsProgram P).comp
    (Program.ofPolytime
      (planeInputBitEncoding P)
      rawCodeBitEncoding Subtype.val
      (SymPlGH.Bridge.ClosedOfficialEncoding.planeInput_rawCode_polytime
        P))
  canonical := by
    intro input
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro edge
      exact Or.inl rfl
    · change (rawCodeOrdinaryWireRecordsProgram P).run
        input.val = _
      exact rawCodeOrdinaryWireRecordsProgram_official P input

/-- The unit wire signing gives all wires weight one. -/
@[simp] theorem ordinaryUnitWireSigning_run
    (P : Presentation 2) (input : PlaneInput P) :
    (ordinaryUnitWireSigning P).records.run input =
      canonicalWireEdges input.val.edgeCount
        (fun _ => (1 : P.K)) :=
  rawCodeOrdinaryWireRecordsProgram_official P input

/-- Keep the proved mode and local records, replacing only the wire
list with the supplied signed records. All three lists are produced
by costed programs on the official input encoding. -/
noncomputable def planeInputOrdinarySignedSparseDataProgram
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P) :
    Program (PlaneInput P) (SparseMatrixData P.K)
      (planeInputBitEncoding P)
      (sparseMatrixDataEncoding P) := by
  let raw := planeInputOrdinarySparseDataProgram tables
  let pairEncoding := prodBitEncoding
    (ordinaryEdgeListEncoding P)
    (ordinaryEdgeListEncoding P)
  let modes := (projectFirst
    (listBitEncoding natBitEncoding)
    pairEncoding).comp raw
  let pair := (projectSecond
    (listBitEncoding natBitEncoding)
    pairEncoding).comp raw
  let localRecords := (projectFirst
    (ordinaryEdgeListEncoding P)
    (ordinaryEdgeListEncoding P)).comp pair
  exact modes.fanout (localRecords.fanout signing.records)

/-- The signed sparse data program computes the sparse matrix data of the input with the supplied
    wire signing. -/
@[simp] theorem planeInputOrdinarySignedSparseDataProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P) :
    (planeInputOrdinarySignedSparseDataProgram
      tables signing).run input =
        (((planeInputOrdinarySparseDataProgram
          tables).run input).1,
         (((planeInputOrdinarySparseDataProgram
           tables).run input).2.1,
          signing.records.run input)) := rfl

/-- All printed signed wire records remain off diagonal. -/
theorem OrdinaryCostedWireSigning.offDiagonal
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P) :
    EdgeListOffDiagonal (signing.records.run input) := by
  obtain ⟨weight, _, hrecords⟩ :=
    signing.canonical input
  rw [hrecords]
  exact canonicalWireEdges_offDiagonal _ _

/-- The signed sparse data of a plane input is certified sparse matrix data. -/
theorem planeInputOrdinarySignedSparseDataProgram_certified
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P) :
    IsCertifiedSparseMatrixData P
      ((planeInputOrdinarySignedSparseDataProgram
        tables signing).run input) := by
  obtain ⟨m, hmode, hlocal, _⟩ :=
    planeInputOrdinarySparseDataProgram_certified
      tables input
  refine ⟨m, ?_, ?_, ?_⟩
  · simpa only
      [planeInputOrdinarySignedSparseDataProgram_run]
      using hmode
  · simpa only
      [planeInputOrdinarySignedSparseDataProgram_run]
      using hlocal
  · simpa only
      [planeInputOrdinarySignedSparseDataProgram_run]
      using signing.offDiagonal input

/-- The certified sparse data of a plane input with the supplied wire signing. -/
noncomputable def certifiedOrdinarySignedSparseData
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P) :
    CertifiedSparseMatrixData P :=
  ⟨(planeInputOrdinarySignedSparseDataProgram
      tables signing).run input,
    planeInputOrdinarySignedSparseDataProgram_certified
      tables signing input⟩

/-- The certificate is erased by the matrix input encoding; its
producer pays for both local records and supplied signed wires. -/
noncomputable def certifiedOrdinarySignedSparseDataProgram
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P) :
    Program (PlaneInput P) (CertifiedSparseMatrixData P)
      (planeInputBitEncoding P)
      (certifiedSparseMatrixDataEncoding P) where
  run := certifiedOrdinarySignedSparseData tables signing
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (rawFunction :=
        (planeInputOrdinarySignedSparseDataProgram
          tables signing).run)
      (function := certifiedOrdinarySignedSparseData
        tables signing)
      (raw := (planeInputOrdinarySignedSparseDataProgram
        tables signing).outputSize)
    · intro input; rfl
    · intro input; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (rawFunction :=
        (planeInputOrdinarySignedSparseDataProgram
          tables signing).run)
      (function := certifiedOrdinarySignedSparseData
        tables signing)
      (raw := (planeInputOrdinarySignedSparseDataProgram
        tables signing).polytime)
    · intro input; rfl
    · intro input; rfl

end SymPlGH.Bridge.Gaussian
