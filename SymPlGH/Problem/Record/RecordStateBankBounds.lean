module

public import SymPlGH.Problem.Record.RecordColumnStateBank
public import SymPlGH.Encoding.FinListUniformSize

/-!
# Bit bounds for compact hierarchy state banks

A retained frame carries only original occurrence indices and
their finite labels. The field coefficients are stored once
per framed state. Its coordinate-height bound is accounted
for separately from the number and length of witness rows.
-/

@[expose] public section

namespace SymPlGH.Record

open SymPlGH

variable {d n cols : ℕ} {State : Type}

/-- The bit bound on a compact record frame with `n` entries over `d` values. -/
def compactRecordFrameBitBound (d n : ℕ) : ℕ :=
  4 * (n + 1) + 1 +
    2 * ((1 + n * d) * (2 * (n * (finBitEncodingUniformBound d + 1) + 1) + 1) + 1)

private theorem recordMarkerBits_size_le (markers : List Unit) :
    (listBitEncoding unitBitEncoding).size markers ≤ 2 * (markers.length + 1) := by
  simpa using listBitEncoding_size_le unitBitEncoding markers 0 (by simp)

/-- A record frame code with `n` markers and words of length `n` has encoded size bounded by the
    compact bound. -/
theorem recordFrameCode_size_le (code : RecordFrameCode d) (markerCount : code.1.length = n)
    (wordLength : ∀ word ∈ code.2, word.length = n) (rowCount : code.2.length ≤ 1 + n * d) :
    (recordFrameCodeBits d).size code ≤ compactRecordFrameBitBound d n := by
  have markers := recordMarkerBits_size_le code.1
  rw [markerCount] at markers
  have words := listBitEncoding_size_le (listBitEncoding (finBitEncoding d)) code.2
    (2 * (n * (finBitEncodingUniformBound d + 1) + 1)) (fun row member => by
      simpa only [wordLength row member] using finListBitEncoding_size_le_uniformBound d row)
  rw [recordFrameCodeBits, prodBitEncoding_size]
  unfold compactRecordFrameBitBound
  have markerBound : 2 * (listBitEncoding unitBitEncoding).size code.1 + 1 ≤ 4 * (n+1) + 1 := by omega
  exact Nat.add_le_add markerBound
    (words.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ rowCount) 1)))

/-- The compact record frame bound is at most quadratic in `n`. -/
theorem compactRecordFrameBitBound_le_quadratic (d n : ℕ) :
    compactRecordFrameBitBound d n ≤
      (7 + 2 * (d + 1) * (2 * finBitEncodingUniformBound d + 5)) * (n + 1)^2 := by
  let t := n + 1
  let u := finBitEncodingUniformBound d
  have nle : n ≤ t := Nat.le_succ n
  have tle : t ≤ t^2 := by
    have unit : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le n)
    simpa [pow_two] using Nat.mul_le_mul_left t unit
  have rowCount : 1 + n*d ≤ (d+1)*t := by
    calc
      1 + n*d ≤ t + t*d :=
        Nat.add_le_add (Nat.succ_le_succ (Nat.zero_le n)) (Nat.mul_le_mul_right d nle)
      _ = _ := by ring
  have rowWidth : 2*(n*(u+1)+1)+1 ≤ (2*u+5)*t := by
    calc
      2*(n*(u+1)+1)+1 = (2*(u+1))*n+3 := by ring
      _ ≤ (2*(u+1))*t + 3*t :=
        Nat.add_le_add (Nat.mul_le_mul_left _ nle) (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
      _ = _ := by ring
  have markerWidth : 4*t+3 ≤ 7*t^2 := by
    have positive : 0 < t^2 := pow_pos (Nat.succ_pos n) _
    calc
      4*t+3 ≤ 4*t^2+3*t^2 :=
        Nat.add_le_add (Nat.mul_le_mul_left 4 tle) (Nat.le_mul_of_pos_right 3 positive)
      _ = _ := by ring
  calc
    compactRecordFrameBitBound d n = (4*t+3) + 2*((1 + n*d)*(2*(n*(u+1)+1)+1)) := by
      unfold compactRecordFrameBitBound t u
      ring
    _ ≤ 7*t^2 + 2*(((d+1)*t)*((2*u+5)*t)) :=
      Nat.add_le_add markerWidth (Nat.mul_le_mul_left 2 (Nat.mul_le_mul rowCount rowWidth))
    _ = _ := by unfold t u; ring

end SymPlGH.Record
