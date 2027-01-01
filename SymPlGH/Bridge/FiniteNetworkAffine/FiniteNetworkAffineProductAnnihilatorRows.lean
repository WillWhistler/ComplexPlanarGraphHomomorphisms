module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductLabelDecode
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithRowAddition
public import SymPlGH.Complexity.Structured.PhysicalEncodingSize
public import SymPlGH.Bridge.RawEdgeSortRowProgram
public import SymPlGH.Bridge.Challenge.ChallengeClosedOfficialEncoding

/-!
# Source-paid factor annihilator rows

For each physical edge and each fixed cyclic factor, one row enforces
`order factor * coordinate = 0` in the common modulus. The factor
coefficient is reduced modulo the common modulus before printing, so
even a factor whose order equals that modulus gives a canonical row.
The edge count is unary in this client; an official source adapter can
bound its binary edge count by the physical source bits.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Statement
open FiniteNetworkCyclicSmith

abbrev N_finiteNetworkAffineProductAnnihilatorRows := natBitEncoding
abbrev Pair_finiteNetworkAffineProductAnnihilatorRows := prodBitEncoding N_finiteNetworkAffineProductAnnihilatorRows N_finiteNetworkAffineProductAnnihilatorRows
abbrev FiniteNetworkAffineProductAnnihilatorRows.Factor := Pair_finiteNetworkAffineProductAnnihilatorRows
open FiniteNetworkAffineProductAnnihilatorRows
abbrev EdgeFactor := prodBitEncoding N_finiteNetworkAffineProductAnnihilatorRows Factor
abbrev Row_finiteNetworkAffineProductAnnihilatorRows := prodBitEncoding (listBitEncoding Pair_finiteNetworkAffineProductAnnihilatorRows) N_finiteNetworkAffineProductAnnihilatorRows
abbrev Rows_finiteNetworkAffineProductAnnihilatorRows := listBitEncoding Row_finiteNetworkAffineProductAnnihilatorRows
abbrev FiniteNetworkAffineProductAnnihilatorRows.Factors := listBitEncoding Factor
abbrev FiniteNetworkAffineProductAnnihilatorRows.Edges := listBitEncoding N_finiteNetworkAffineProductAnnihilatorRows

namespace FixedAffineProductPresentation

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- Fixed factor number and canonical annihilator coefficient. -/
def annihilatorFactorTable : List (ℕ × ℕ) :=
  List.ofFn fun factor : Fin C.factorCount =>
    (factor.val, C.order factor % C.commonModulus)

/-- One sparse numeric row for one edge-factor coordinate. -/
def annihilatorRow (edge : ℕ)
    (factor : Fin C.factorCount) : NumericRow :=
  ([(C.variableIndex edge factor.val,
      C.order factor % C.commonModulus)], 0)

/-- Edge-major, factor-minor rows for a physically paid edge count. -/
def annihilatorRows (edgeCount : ℕ) : List NumericRow :=
  (List.range edgeCount).flatMap fun edge =>
    List.ofFn fun factor : Fin C.factorCount =>
      C.annihilatorRow edge factor

/-- One multiplication/addition operation produces the same flat
variable number as the coupon row writer. -/
noncomputable def annihilatorRowClient :
    Program (ℕ × (ℕ × ℕ)) NumericRow
      EdgeFactor Row_finiteNetworkAffineProductAnnihilatorRows := by
  let edge : Program _ ℕ EdgeFactor N_finiteNetworkAffineProductAnnihilatorRows := projectFirst N_finiteNetworkAffineProductAnnihilatorRows Factor
  let factorData : Program _ (ℕ × ℕ) EdgeFactor Factor :=
    projectSecond N_finiteNetworkAffineProductAnnihilatorRows Factor
  let factor : Program _ ℕ EdgeFactor N_finiteNetworkAffineProductAnnihilatorRows :=
    (projectFirst N_finiteNetworkAffineProductAnnihilatorRows N_finiteNetworkAffineProductAnnihilatorRows).comp factorData
  let coefficient : Program _ ℕ EdgeFactor N_finiteNetworkAffineProductAnnihilatorRows :=
    (projectSecond N_finiteNetworkAffineProductAnnihilatorRows N_finiteNetworkAffineProductAnnihilatorRows).comp factorData
  let index : Program _ ℕ EdgeFactor N_finiteNetworkAffineProductAnnihilatorRows :=
    (affineProductVariableIndexProgram C.factorCount).comp
      (edge.fanout factor)
  let term : Program _ (ℕ × ℕ) EdgeFactor Pair_finiteNetworkAffineProductAnnihilatorRows :=
    index.fanout coefficient
  let terms : Program _ (List (ℕ × ℕ)) EdgeFactor
      (listBitEncoding Pair_finiteNetworkAffineProductAnnihilatorRows) :=
    (singletonFramedList Pair_finiteNetworkAffineProductAnnihilatorRows).comp term
  exact terms.fanout (constant EdgeFactor N_finiteNetworkAffineProductAnnihilatorRows 0)

/-- The annihilator row client writes the annihilator row of an edge and factor. -/
@[simp] theorem annihilatorRowClient_run
    (edge factor coefficient : ℕ) :
    C.annihilatorRowClient.run
      (edge, (factor, coefficient)) =
      ([(C.variableIndex edge factor, coefficient)], 0) := by
  simp [annihilatorRowClient,
    FixedAffineProductPresentation.variableIndex]


/-- The output row count is paid by a unary source edge count; the
factor table is a fixed program constant. -/
noncomputable def annihilatorRowsProgram :
    Program ℕ (List NumericRow)
      unaryNatBitEncoding Rows_finiteNetworkAffineProductAnnihilatorRows := by
  let edges : Program _ (List ℕ)
      unaryNatBitEncoding Edges := unaryRange
  let factors : Program _ (List (ℕ × ℕ))
      unaryNatBitEncoding Factors :=
    constant unaryNatBitEncoding Factors C.annihilatorFactorTable
  let pairs : Program _ (List (ℕ × (ℕ × ℕ)))
      unaryNatBitEncoding (listBitEncoding EdgeFactor) :=
    (cartesianFramedList N_finiteNetworkAffineProductAnnihilatorRows Factor).comp
      (edges.fanout factors)
  exact (mapFramedList C.annihilatorRowClient).comp pairs

/-- The annihilator rows program computes the annihilator rows. -/
@[simp] theorem annihilatorRowsProgram_run (edgeCount : ℕ) :
    C.annihilatorRowsProgram.run edgeCount =
      C.annihilatorRows edgeCount := by
  simp [annihilatorRowsProgram, annihilatorRows,
    annihilatorFactorTable, annihilatorRow,
    cartesianFramedList_run,
    List.map_flatMap, List.map_ofFn]
  apply List.flatMap_congr
  intro edge _
  congr 1

/-- A canonical numeric coordinate satisfies its printed factor row
exactly when it satisfies the factor annihilator condition. -/
theorem annihilatorRow_equation_iff
    (edge : ℕ) (factor : Fin C.factorCount)
    (valueAt : ℕ → ℕ) :
    (((C.annihilatorRow edge factor).1.map fun term =>
      term.2 * valueAt term.1).sum % C.commonModulus =
        (C.annihilatorRow edge factor).2) ↔
      (C.order factor *
        valueAt (C.variableIndex edge factor.val)) %
          C.commonModulus = 0 := by
  simp [annihilatorRow, Nat.mul_mod]

/-- All generated factor rows are valid sparse rows for the declared
flat product dimension, even when that dimension is zero. -/
theorem annihilatorRows_systemValid (edgeCount : ℕ) :
    SystemValid C.commonModulus
      (edgeCount * C.factorCount,
        C.annihilatorRows edgeCount) := by
  refine ⟨C.commonPositive, ?_⟩
  intro row hrow
  obtain ⟨edge, hedge, hfactor⟩ :=
    List.mem_flatMap.mp hrow
  obtain ⟨factor, heq⟩ := List.mem_ofFn.mp hfactor
  subst row
  refine ⟨by simp [annihilatorRow, C.commonPositive], ?_⟩
  intro term hterm
  have htermEq : term =
      (C.variableIndex edge factor.val,
        C.order factor % C.commonModulus) := by
    simpa [annihilatorRow] using hterm
  subst term
  exact ⟨C.variableIndex_lt edgeCount
      ⟨edge, List.mem_range.mp hedge⟩ factor,
    Nat.mod_lt _ C.commonPositive⟩

/-- On an official plane input the encoded bit length pays for a
unary copy of the actual edge count. The printer remains total on its
full semantic input type. -/
noncomputable def officialAnnihilatorRowsProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneInput P) (List NumericRow)
      (planeInputBitEncoding P) Rows_finiteNetworkAffineProductAnnihilatorRows := by
  let erase : Program (PlaneInput P) RawCode
      (planeInputBitEncoding P) rawCodeBitEncoding :=
    { run := Subtype.val
      outputSize :=
        ClosedOfficialEncoding.planeInput_rawCode_outputSize P
      polytime :=
        ClosedOfficialEncoding.planeInput_rawCode_polytime P }
  let count : Program _ ℕ (planeInputBitEncoding P) N_finiteNetworkAffineProductAnnihilatorRows :=
    SidePortSort.rawEdgeCountProgram.comp erase
  let budget : Program _ ℕ (planeInputBitEncoding P)
      unaryNatBitEncoding :=
    physicalEncodingSizeUnary (planeInputBitEncoding P)
  let unaryCount : Program _ ℕ (planeInputBitEncoding P)
      unaryNatBitEncoding :=
    boundedBinaryToUnary.comp (count.fanout budget)
  exact C.annihilatorRowsProgram.comp unaryCount

/-- The annihilator rows program computes the factor annihilator rows for the edges of the input. -/
@[simp] theorem officialAnnihilatorRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (input : PlaneInput P) :
    (C.officialAnnihilatorRowsProgram P).run input =
      C.annihilatorRows input.val.edgeCount := by
  have hedge := edgeCount_le_encodePlaneInput_length P input
  have hsource : input.val.edgeCount ≤
      (planeInputBitEncoding P).size input := by
    simp only [planeInputBitEncoding,
      bitizedEncoding_size]
    omega
  simp only [officialAnnihilatorRowsProgram, Program.comp_run,
    Program.fanout_run, boundedBinaryToUnary_run,
    physicalEncodingSizeUnary_run]
  rw [C.annihilatorRowsProgram_run]
  change C.annihilatorRows
      (min input.val.edgeCount
        ((planeInputBitEncoding P).size input)) = _
  rw [Nat.min_eq_left hsource]

end FixedAffineProductPresentation

end SymPlGH.Bridge
