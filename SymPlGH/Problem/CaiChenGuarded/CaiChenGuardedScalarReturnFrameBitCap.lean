module

public import SymPlGH.Problem.CaiChen.CaiChenMarginalFieldBitCap
public import SymPlGH.Statement.FieldInverseProgram
public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketAt
public import SymPlGH.Encoding.FinListUniformSize
public import SymPlGH.Problem.CaiChen.CaiChenRecursivePacketStackAppend
public import SymPlGH.Problem.CaiChen.CaiChenScalarReturnFrame

/-!
# Bit cap for one guarded scalar return frame

A return frame stores a selected normalized packet and the exact
field sum of its printed vector. The fixed presentation's sum
program pays for that extra field word.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Bound the entire return frame from a bound on the selected
packet word and the fixed field-list-sum output size. -/
theorem stackScalarReturnFrame_size_le_packetSize
    {d : ℕ} (P : Presentation d)
    (pivot : Fin d) (vector : List P.K)
    (sumConstant sumExponent packetBound : ℕ)
    (hsumOutput : ∀ values : List P.K,
      P.bitEncoding.size values.sum ≤
        sumConstant *
          ((listBitEncoding P.bitEncoding).size values + 1) ^
            sumExponent)
    (hpacket :
      (optionBitEncoding
        (prodBitEncoding (finBitEncoding d)
          (listBitEncoding P.bitEncoding))).size
            (some (pivot, vector)) ≤ packetBound) :
    (stackScalarReturnFrameEncoding P).size
      ((pivot, vector), vector.sum) ≤
        2 * packetBound +
          sumConstant * (packetBound + 1) ^
            sumExponent := by
  have hpacketShape :
      2 * (finBitEncoding d).size pivot + 2 +
        (listBitEncoding P.bitEncoding).size vector ≤
          packetBound := by
    simp only [optionBitEncoding_size_some,
      prodBitEncoding_size] at hpacket
    omega
  have hvector :
      (listBitEncoding P.bitEncoding).size vector ≤
        packetBound := by
    simp only [optionBitEncoding_size_some,
      prodBitEncoding_size] at hpacket
    omega
  have hinput :
      (listBitEncoding P.bitEncoding).size vector + 1 ≤
        packetBound + 1 := by omega
  have hsum := hsumOutput vector
  have hpow := Nat.pow_le_pow_left hinput sumExponent
  have hsumBound : P.bitEncoding.size vector.sum ≤
      sumConstant * (packetBound + 1) ^
        sumExponent :=
    hsum.trans (Nat.mul_le_mul_left sumConstant hpow)
  simp only [stackScalarReturnFrameEncoding,
    prodBitEncoding_size]
  omega

end SymPlGH.Problem.CaiChen
