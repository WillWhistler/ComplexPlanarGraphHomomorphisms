module

public import SymPlGH.Problem.Binary.BinaryMatchgateAdjacentMinors

/-!
# Parity powers for symmetric matchgate tables

The paired tensor powers in CFGW Proposition 2.10 have coefficients
supported on one weight parity. Their nonzero weight sequence is a
geometric progression after choosing a square root of its ratio.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open SymPlGH.Statement

variable {K : Type} [Field K]

/-- Weight formula for a paired-power signature. -/
theorem binaryPairedPowerSignature_table_weight
    (p q scale sign : K) (n : ℕ)
    (x : Fin n → Fin 2) :
    (binaryPairedPowerSignature p q scale sign n).table x =
      scale * q ^ binaryOneCount x * p ^ (n - binaryOneCount x) +
      sign * scale * (-q) ^ binaryOneCount x *
        p ^ (n - binaryOneCount x) := by
  rw [binaryPairedPowerSignature_eq_twoPowers]
  simp [binaryPowerSignature, Fin.sum_univ_two]

/-- A paired sum with sign `+1` has even support and geometric
coefficient sequence. -/
theorem binaryPairedPowerSignature_even_weight
    (q scale : K) (n : ℕ) (x : Fin n → Fin 2) :
    (binaryPairedPowerSignature 1 q scale 1 n).table x =
      if binaryOneCount x % 2 = 0 then
        2 * scale * (q ^ 2) ^ (binaryOneCount x / 2)
      else 0 := by
  rw [binaryPairedPowerSignature_table_weight]
  simp only [one_pow, mul_one, one_mul]
  let k := binaryOneCount x
  by_cases heven : k % 2 = 0
  · have hk : k = 2 * (k / 2) := by omega
    dsimp only [k] at heven hk
    rw [ite_eq_left heven, hk]
    simp [pow_mul]
    ring
  · have hk : k = 2 * (k / 2) + 1 := by omega
    dsimp only [k] at heven hk
    rw [ite_eq_right heven, hk]
    simp [pow_add, pow_mul]

/-- A paired difference with sign `-1` has odd support and geometric
coefficient sequence. -/
theorem binaryPairedPowerSignature_odd_weight
    (q scale : K) (n : ℕ) (x : Fin n → Fin 2) :
    (binaryPairedPowerSignature 1 q scale (-1) n).table x =
      if binaryOneCount x % 2 = 1 then
        2 * scale * q * (q ^ 2) ^ (binaryOneCount x / 2)
      else 0 := by
  rw [binaryPairedPowerSignature_table_weight]
  simp only [one_pow, mul_one]
  let k := binaryOneCount x
  by_cases hodd : k % 2 = 1
  · have hk : k = 2 * (k / 2) + 1 := by omega
    dsimp only [k] at hodd hk
    rw [ite_eq_left hodd, hk]
    simp [pow_add, pow_mul]
    have hdiv : (2 * (binaryOneCount x / 2) + 1) / 2 =
        binaryOneCount x / 2 := by omega
    rw [hdiv]
    ring
  · have hk : k = 2 * (k / 2) := by omega
    dsimp only [k] at hodd hk
    rw [ite_eq_right hodd, hk]
    simp [pow_mul]

end SymPlGH.GHStatement
