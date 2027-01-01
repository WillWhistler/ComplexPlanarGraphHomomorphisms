module

public import SymPlGH.Problem.Binary.BinaryMatchgateParityPower

/-!
# Geometric parity tables in the symmetric matchgate list

Over an algebraically closed field, a geometric parity sequence has a
square root of its two-step ratio. This identifies its table with one
of the paired-power forms, except that a zero ratio on odd support is
the ExactOne table.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open SymPlGH.Statement

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

/-- A geometric even-weight table is a paired-power signature. -/
theorem binary_evenGeometric_eq_pairedPower
    (g : Statement.Signature K 2) (c r : K)
    (htable : ∀ x : Fin g.arity → Fin 2,
      g.table x = if binaryOneCount x % 2 = 0 then
        c * r ^ (binaryOneCount x / 2) else 0) :
    ∃ q scale : K,
      g.table = (binaryPairedPowerSignature 1 q scale 1 g.arity).table := by
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq r (by omega : 0 < 2)
  refine ⟨q, c / 2, ?_⟩
  funext x
  rw [htable x, binaryPairedPowerSignature_even_weight, hq]
  split_ifs <;> ring

omit [CharZero K] [IsAlgClosed K] in
/-- A geometric odd-weight table with zero ratio has only its
weight-one coefficient. -/
theorem binary_oddGeometric_zero_eq_exactOne
    (g : Statement.Signature K 2) (c : K)
    (htable : ∀ x : Fin g.arity → Fin 2,
      g.table x = if binaryOneCount x % 2 = 1 then
        c * (0 : K) ^ ((binaryOneCount x - 1) / 2) else 0) :
    g.table = fun x => c * (binaryExactOneSignature g.arity).table x := by
  funext x
  rw [htable x, binaryExactOneSignature_table]
  by_cases hweight : binaryOneCount x = 1
  · simp [hweight]
  · have hle := binaryOneCount_le_arity x
    by_cases hodd : binaryOneCount x % 2 = 1
    · have hpositive : 0 < (binaryOneCount x - 1) / 2 := by omega
      simp [hodd, hweight, hpositive.ne']
    · simp [hodd, hweight]

/-- A geometric odd-weight table with nonzero ratio is a paired-power
difference. -/
theorem binary_oddGeometric_nonzero_eq_pairedPower
    (g : Statement.Signature K 2) (c r : K) (hr : r ≠ 0)
    (htable : ∀ x : Fin g.arity → Fin 2,
      g.table x = if binaryOneCount x % 2 = 1 then
        c * r ^ ((binaryOneCount x - 1) / 2) else 0) :
    ∃ q scale : K,
      g.table =
        (binaryPairedPowerSignature 1 q scale (-1) g.arity).table := by
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq r (by omega : 0 < 2)
  have hq0 : q ≠ 0 := by
    intro hzero
    exact hr (by simpa [hzero] using hq.symm)
  refine ⟨q, c / (2 * q), ?_⟩
  funext x
  rw [htable x, binaryPairedPowerSignature_odd_weight, hq]
  by_cases hodd : binaryOneCount x % 2 = 1
  · have hdiv : (binaryOneCount x - 1) / 2 =
        binaryOneCount x / 2 := by omega
    simp only [ite_eq_left hodd, hdiv]
    field_simp
  · simp [hodd]

end SymPlGH.GHStatement
