module

public import SymPlGH.Complexity.SizeRelation
public import SymPlGH.Diagram.RawGlueFold
public import SymPlGH.Diagram.RawGlueSize
public import SymPlGH.Encoding.Product
public import Mathlib.Tactic.Linarith

/-!
# Encoded-size growth of total raw interface gluing

Naively composing the cubic one-pair representation bound once per
interface port would lose the intended polynomial statement.  This module
instead proves the aggregate invariants of the complete fold:

- table entry counts never increase;
- non-scalar table payload bit lengths remain bounded by the initial code;
- the free-circle count grows numerically by at most the interface arity.

These facts give one direct cubic output-size bound under an exact encoding
of `(code, outerBoundaryCount, interfaceArity)`.  This is a representation
theorem, not a running-time theorem.  Correctness, parsing, effectivity,
source preservation, and bit-machine time have separate audit roots.
-/

@[expose] public section

namespace SymPlGH.Diagram.RawShapeCode

open SymPlGH.Encoding.IndexRemoval

/-- Exact external encoding for a raw interface-fold input. -/
def glueInterfaceInputBitEncoding :
    BitEncoding GlueInterfaceInput :=
  prodBitEncoding bitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)

/-- Uniform bit bound for all non-scalar table payloads of a raw shape. -/
structure TablePayloadBitSizeBound
    (code : RawShapeCode) (bound : ℕ) : Prop where
  attach :
    ∀ {entry}, entry ∈ code.attach →
      natBitEncoding.size entry ≤ bound
  pairing :
    ∀ {entry}, entry ∈ code.pairing →
      natBitEncoding.size entry ≤ bound
  arity :
    ∀ {entry}, entry ∈ code.arity →
      natBitEncoding.size entry ≤ bound
  portFlag :
    ∀ {row}, row ∈ code.portFlag →
      ∀ {entry}, entry ∈ row →
        natBitEncoding.size entry ≤ bound
  boundaryFlag :
    ∀ {entry}, entry ∈ code.boundaryFlag →
      natBitEncoding.size entry ≤ bound

/-- The complete raw encoding bounds every initial table payload. -/
theorem table_payload_bit_size_bound
    (code : RawShapeCode) :
    TablePayloadBitSizeBound code
      (bitEncoding.size code) := by
  constructor
  · intro entry hentry
    exact
      tableEntry_bitSize_le code
        (by simp [serialise]) hentry
  · intro entry hentry
    exact
      tableEntry_bitSize_le code
        (by simp [serialise]) hentry
  · intro entry hentry
    exact
      tableEntry_bitSize_le code
        (by simp [serialise]) hentry
  · intro row hrow entry hentry
    exact
      tableEntry_bitSize_le code
        (by simp [serialise, hrow]) hentry
  · intro entry hentry
    exact
      tableEntry_bitSize_le code
        (by simp [serialise]) hentry

private theorem TablePayloadBitSizeBound.partnerIndex
    {code : RawShapeCode} {bound : ℕ}
    (hbound : TablePayloadBitSizeBound code bound)
    (flag : ℕ) :
    natBitEncoding.size (code.partnerIndex flag) ≤
      bound := by
  by_cases hflag : flag < code.pairing.length
  · rw [RawShapeCode.partnerIndex,
      List.getD_eq_getElem
        (l := code.pairing) (d := 0) hflag]
    exact
      hbound.pairing
        (List.getElem_mem hflag)
  · rw [RawShapeCode.partnerIndex,
      List.getD_eq_default code.pairing 0
        (Nat.le_of_not_gt hflag)]
    change 0 ≤ bound
    omega

private theorem TablePayloadBitSizeBound.rewirePartner
    {code : RawShapeCode} {bound : ℕ}
    (hbound : TablePayloadBitSizeBound code bound)
    (firstFlag secondFlag partner : ℕ)
    (hpartner : partner ∈ code.pairing) :
    natBitEncoding.size
        (RawShapeCode.rewirePartner
          firstFlag secondFlag
          (code.partnerIndex firstFlag)
          (code.partnerIndex secondFlag)
          partner) ≤
      bound := by
  unfold RawShapeCode.rewirePartner
  split
  · exact hbound.partnerIndex secondFlag
  · split
    · exact hbound.partnerIndex firstFlag
    · exact hbound.pairing hpartner

/-- One total raw pair glue preserves every non-scalar table-payload bit
bound exactly. -/
theorem TablePayloadBitSizeBound.gluePair
    {code : RawShapeCode} {bound : ℕ}
    (hbound : TablePayloadBitSizeBound code bound)
    (firstBoundary secondBoundary : ℕ) :
    TablePayloadBitSizeBound
      (code.gluePair firstBoundary secondBoundary)
      bound := by
  constructor
  · intro entry hentry
    simp only [RawShapeCode.gluePair,
      List.mem_map] at hentry
    rcases hentry with
      ⟨oldEntry, holdErased, rfl⟩
    have hold : oldEntry ∈ code.attach :=
      eraseTwo_subset _ _ _ holdErased
    exact
      (natBitEncoding_size_mono
        (compressBoundaryAttachment_le
          firstBoundary secondBoundary
          oldEntry)).trans
        (hbound.attach hold)
  · intro entry hentry
    simp only [RawShapeCode.gluePair,
      List.mem_map] at hentry
    rcases hentry with
      ⟨rewiredEntry, hrewiredErased, rfl⟩
    have hrewired :
        rewiredEntry ∈
          code.pairing.map
            (RawShapeCode.rewirePartner
              (code.boundaryFlagIndex
                firstBoundary)
              (code.boundaryFlagIndex
                secondBoundary)
              (code.partnerIndex
                (code.boundaryFlagIndex
                  firstBoundary))
              (code.partnerIndex
                (code.boundaryFlagIndex
                  secondBoundary))) :=
      eraseTwo_subset _ _ _ hrewiredErased
    rw [List.mem_map] at hrewired
    rcases hrewired with
      ⟨oldPartner, holdPartner, rfl⟩
    exact
      (natBitEncoding_size_mono
        (compressTwo_le
          (code.boundaryFlagIndex firstBoundary)
          (code.boundaryFlagIndex secondBoundary)
          (RawShapeCode.rewirePartner
            (code.boundaryFlagIndex firstBoundary)
            (code.boundaryFlagIndex secondBoundary)
            (code.partnerIndex
              (code.boundaryFlagIndex firstBoundary))
            (code.partnerIndex
              (code.boundaryFlagIndex secondBoundary))
            oldPartner))).trans
        (hbound.rewirePartner
          (code.boundaryFlagIndex firstBoundary)
          (code.boundaryFlagIndex secondBoundary)
          oldPartner holdPartner)
  · intro entry hentry
    exact hbound.arity hentry
  · intro row hrow entry hentry
    simp only [RawShapeCode.gluePair,
      List.mem_map] at hrow
    rcases hrow with ⟨oldRow, holdRow, rfl⟩
    rw [List.mem_map] at hentry
    rcases hentry with
      ⟨oldEntry, holdEntry, rfl⟩
    exact
      (natBitEncoding_size_mono
        (compressTwo_le
          (code.boundaryFlagIndex firstBoundary)
          (code.boundaryFlagIndex secondBoundary)
          oldEntry)).trans
        (hbound.portFlag holdRow holdEntry)
  · intro entry hentry
    simp only [RawShapeCode.gluePair,
      List.mem_map] at hentry
    rcases hentry with
      ⟨oldEntry, holdErased, rfl⟩
    have hold : oldEntry ∈ code.boundaryFlag :=
      eraseTwo_subset _ _ _ holdErased
    exact
      (natBitEncoding_size_mono
        (compressTwo_le
          (code.boundaryFlagIndex firstBoundary)
          (code.boundaryFlagIndex secondBoundary)
          oldEntry)).trans
        (hbound.boundaryFlag hold)

/-- The complete raw interface fold preserves a non-scalar payload bound. -/
theorem TablePayloadBitSizeBound.glueInterface
    {code : RawShapeCode} {bound : ℕ}
    (hbound : TablePayloadBitSizeBound code bound)
    (outerBoundaryCount interfaceArity : ℕ) :
    TablePayloadBitSizeBound
      (RawShapeCode.glueInterface
        outerBoundaryCount interfaceArity code)
      bound := by
  induction interfaceArity generalizing code with
  | zero =>
      exact hbound
  | succ n induction =>
      rw [RawShapeCode.glueInterface_succ]
      exact
        induction
          (hbound.gluePair
            (outerBoundaryCount + n)
            (outerBoundaryCount + (n + 1) + n))

/-- One pair glue increases the free-circle counter by at most one. -/
theorem gluePair_circles_le
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) :
    (code.gluePair
      firstBoundary secondBoundary).circles ≤
      code.circles + 1 := by
  simp only [RawShapeCode.gluePair]
  split <;> omega

/-- The complete fold increases the free-circle counter by at most the
requested interface arity. -/
theorem glueInterface_circles_le
    (code : RawShapeCode)
    (outerBoundaryCount interfaceArity : ℕ) :
    (glueInterface outerBoundaryCount
      interfaceArity code).circles ≤
      code.circles + interfaceArity := by
  induction interfaceArity generalizing code with
  | zero =>
      rw [glueInterface_zero]
      omega
  | succ n induction =>
      rw [glueInterface_succ]
      exact
        (induction
          (code.gluePair
            (outerBoundaryCount + n)
            (outerBoundaryCount +
              (n + 1) + n))).trans
          (by
            have hstep :=
              gluePair_circles_le code
                (outerBoundaryCount + n)
                (outerBoundaryCount +
                  (n + 1) + n)
            omega)

end SymPlGH.Diagram.RawShapeCode
