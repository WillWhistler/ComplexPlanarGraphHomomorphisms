module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuRightDiagonalPower
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFinisherSlopeRows
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Statement.FieldPowerProgram

/-!
# Paid samples for right diagonal interpolation

A unary degree gives one index and two exact entries per nonnegative
exponent up to that degree. The ratios are distinct when the original
ratio has no positive power equal to one.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured

noncomputable section

variable (P : Presentation 2)

def unarySuccessor : Program ℕ ℕ unaryNatBitEncoding unaryNatBitEncoding :=
  (framedListLengthUnary unitBitEncoding).comp
    ((appendFramedList unitBitEncoding).comp
      (unaryMarkers.fanout (constant unaryNatBitEncoding (listBitEncoding unitBitEncoding) [()])))

@[simp] theorem unarySuccessor_run (n : ℕ) : unarySuccessor.run n = n + 1 := by
  simp [unarySuccessor, unaryMarkers]

abbrev degreeAndIndexBits := prodBitEncoding unaryNatBitEncoding natBitEncoding

/-- Bounded sample indices are realized by an actual unary list. The
same degree from the source caps the request at every encoded word. -/
def caiFuRightDiagonalMarkerProgram : Program (ℕ × ℕ) (List Unit)
    degreeAndIndexBits (listBitEncoding unitBitEncoding) :=
  unaryMarkers.comp (boundedBinaryToUnary.comp
    ((projectSecond unaryNatBitEncoding natBitEncoding).fanout
      (projectFirst unaryNatBitEncoding natBitEncoding)))

/-- For `i ≤ n`, the marker program on `(n, i)` prints `i` markers. -/
theorem caiFuRightDiagonalMarkerProgram_run {n i : ℕ} (within : i ≤ n) :
    caiFuRightDiagonalMarkerProgram.run (n,i) = List.replicate i () := by
  simp [caiFuRightDiagonalMarkerProgram, unaryMarkers, boundedBinaryToUnary_run_of_le _ _ within]

def fixedEntryProgram (wireScale weight : P.K) :
    Program (ℕ × ℕ) P.K degreeAndIndexBits (valueBitEncoding P) :=
  let raw := P.fieldPowerMarkersProgram.comp
    ((constant degreeAndIndexBits P.bitEncoding (weight * wireScale)).fanout caiFuRightDiagonalMarkerProgram)
  let power := (presentation_value_encoding_adapters P).toStatementProgram.comp raw
  (bitizedFieldMultiplicationProgram P).comp
    (power.fanout (constant degreeAndIndexBits (valueBitEncoding P) weight))

private theorem fixedEntryProgram_run (wireScale weight : P.K) {n i : ℕ} (within : i ≤ n) :
    (fixedEntryProgram P wireScale weight).run (n,i) =
      caiFuRightDiagonalPowerEntry P wireScale weight i := by
  simp [fixedEntryProgram, caiFuRightDiagonalPowerEntry,
    caiFuRightDiagonalMarkerProgram_run within, ValueEncodingAdapters.toStatementProgram]

/-- The `i`-th sample row for right diagonal interpolation. -/
def caiFuRightDiagonalSampleRow (wireScale a b : P.K) (i : ℕ) : GuoWilliamsFinisherSlopeRow P :=
  (i, (caiFuRightDiagonalPowerEntry P wireScale a i,
    caiFuRightDiagonalPowerEntry P wireScale b i))

def sampleRowProgram (wireScale a b : P.K) :
    Program (ℕ × ℕ) (GuoWilliamsFinisherSlopeRow P) degreeAndIndexBits
      (guoWilliamsFinisherSlopeRowEncoding P) :=
  (projectSecond unaryNatBitEncoding natBitEncoding).fanout
    ((fixedEntryProgram P wireScale a).fanout (fixedEntryProgram P wireScale b))

private theorem sampleRowProgram_run (wireScale a b : P.K) {n i : ℕ} (within : i ≤ n) :
    (sampleRowProgram P wireScale a b).run (n,i) = caiFuRightDiagonalSampleRow P wireScale a b i := by
  simp [sampleRowProgram, fixedEntryProgram_run P _ _ within, caiFuRightDiagonalSampleRow]

/-- A single column supplies the degree plus one physical samples. -/
def caiFuRightDiagonalSampleBatchProgram (wireScale a b : P.K) :
    Program ℕ (GuoWilliamsFinisherSlopeBatch P)
      unaryNatBitEncoding (guoWilliamsFinisherSlopeBatchEncoding P) := by
  let count := unaryToBinary.comp unarySuccessor
  let indices := unaryRange.comp unarySuccessor
  let rows := (retainedWordRow (sampleRowProgram P wireScale a b)).comp
    ((Program.identity unaryNatBitEncoding).fanout indices)
  let empty := constant unaryNatBitEncoding
    (listBitEncoding (guoWilliamsFinisherSlopeRowEncoding P)) []
  exact count.fanout (rows.fanout (empty.fanout empty))

/-- The right diagonal sample batch program returns `n + 1`, the sample rows for `0, …, n`, and two
    empty lists. -/
theorem caiFuRightDiagonalSampleBatchProgram_run (wireScale a b : P.K) (n : ℕ) :
    (caiFuRightDiagonalSampleBatchProgram P wireScale a b).run n =
      (n + 1, (List.range (n+1)).map (caiFuRightDiagonalSampleRow P wireScale a b), [], []) := by
  simp only [caiFuRightDiagonalSampleBatchProgram, Program.fanout_run, Program.comp_run,
    Program.identity_run, unaryToBinary_run, unarySuccessor_run,
    unaryRange_run, retainedWordRow_run, constant_run]
  apply congrArg (fun rows : List (GuoWilliamsFinisherSlopeRow P) => (n+1, rows, [], []))
  apply List.map_congr_left
  intro i inside
  exact sampleRowProgram_run P wireScale a b (Nat.le_of_lt_succ (List.mem_range.mp inside))

/-- For nonzero `a` and wire scale, the ratio of the last two entries of the `i`-th right diagonal
    sample row is `(b / a) ^ (i + 1)`. -/
theorem caiFuRightDiagonalSampleRow_slope (wireScale a b : P.K)
    (aNonzero : a ≠ 0) (wireNonzero : wireScale ≠ 0) (i : ℕ) :
    (caiFuRightDiagonalSampleRow P wireScale a b i).2.2 /
      (caiFuRightDiagonalSampleRow P wireScale a b i).2.1 =
        (b / a) ^ (i+1) := by
  have common : (b * wireScale) / (a * wireScale) = b / a := by field_simp
  simp only [caiFuRightDiagonalSampleRow, caiFuRightDiagonalPowerEntry]
  rw [mul_div_mul_comm, ← div_pow, common, pow_succ]

private theorem powers_injective {y : P.K} (nonzero : y ≠ 0)
    (noPower : ∀ i : ℕ, 0 < i → y ^ i ≠ 1) :
    Function.Injective (fun k : ℕ => y ^ (k+1)) := by
  have distinct {i j : ℕ} (less : i < j) (equal : y ^ (i+1) = y ^ (j+1)) : False := by
    have exponent : (i+1) + (j-i) = j+1 := by omega
    have split : y ^ (i+1) * y ^ (j-i) = y ^ (i+1) := by
      rw [← pow_add, exponent, ← equal]
    apply noPower (j-i) (by omega)
    exact mul_left_cancel₀ (pow_ne_zero _ nonzero) (split.trans (mul_one _).symm)
  intro i j equal
  rcases lt_trichotomy i j with less | same | greater
  · exact (distinct less equal).elim
  · exact same
  · exact (distinct greater equal.symm).elim

/-- The finite-slope selector retains enough entries in
the one-column batch when the ratios have infinite multiplicative order. -/
theorem caiFuRightDiagonalSampleBatch_enough (wireScale a b : P.K)
    (aNonzero : a ≠ 0) (bNonzero : b ≠ 0) (wireNonzero : wireScale ≠ 0)
    (noPower : ∀ i : ℕ, 0 < i → (b / a) ^ i ≠ 1) (n : ℕ) :
    let batch := (caiFuRightDiagonalSampleBatchProgram P wireScale a b).run n
    batch.1 ≤ ((guoWilliamsFinisherFiniteSlopeRowsProgram P).run batch.2.1).length := by
  rw [caiFuRightDiagonalSampleBatchProgram_run]
  let rows := (List.range (n+1)).map (caiFuRightDiagonalSampleRow P wireScale a b)
  let key (row : GuoWilliamsFinisherSlopeRow P) := row.2.2 / row.2.1
  let retained := (guoWilliamsFinisherFiniteSlopeRowsProgram P).run rows
  change n+1 ≤ retained.length
  have keys : rows.map key = (List.range (n+1)).map (fun i => (b/a)^(i+1)) := by
    simp only [rows, List.map_map, Function.comp_def, key,
      caiFuRightDiagonalSampleRow_slope P wireScale a b aNonzero wireNonzero]
  have nodup : (rows.map key).Nodup := by
    rw [keys]
    exact List.Nodup.map (powers_injective P (div_ne_zero bNonzero aNonzero) noPower) List.nodup_range
  have sub : rows.map key ⊆ retained.map key := by
    intro slope member
    obtain ⟨row, occurs, value⟩ := List.mem_map.mp member
    apply (mem_guoWilliamsFinisherFiniteSlopeRows_keys P rows slope).mpr
    refine ⟨row, occurs, ?_, value⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp occurs
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero aNonzero wireNonzero)) aNonzero
  have length := nodup.length_le_of_subset sub
  simpa [rows] using length

end

end SymPlGH.Bridge
