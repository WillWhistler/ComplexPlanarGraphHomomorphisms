module

public import SymPlGH.Problem.Binary.BinaryMatchgateGeometricForms

/-!
# Terminal parity coefficients

The final-spike alternative of a rank-one parity sequence is either
AllButOne or the all-one word. The latter is a paired-power form with
zero first unary coordinate.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open SymPlGH.Statement

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
/-- On a positive-arity Boolean word, AllButOne means Hamming weight
`n - 1`. -/
theorem binaryAllButOneSignature_weight
    (n : ℕ) (hn : 0 < n) (x : Fin n → Fin 2) :
    (binaryAllButOneSignature (K := K) n).table x =
      if binaryOneCount x = n - 1 then 1 else 0 := by
  rw [binaryAllButOneSignature_table]
  have hzero :
      (Finset.univ.filter (fun j : Fin n => x j = 0)).card =
        n - binaryOneCount x := by
    have hsets :
        (Finset.univ.filter (fun j : Fin n => x j = 0)) =
          Finset.univ.filter (fun j : Fin n => ¬ x j = 1) := by
      ext j
      have hx : x j = 0 ∨ x j = 1 := by
        have hall : ∀ b : Fin 2, b = 0 ∨ b = 1 := by
          rw [Fin.forall_fin_two]
          constructor <;> simp
        exact hall (x j)
      rcases hx with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hsets]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun j => x j = 1)
    simp only [Finset.card_fin] at hpart
    unfold binaryOneCount
    omega
  rw [hzero]
  have hk := binaryOneCount_le_arity x
  by_cases hzeroOne : n - binaryOneCount x = 1
  · have hweight : binaryOneCount x = n - 1 := by omega
    simp only [ite_eq_left hzeroOne, ite_eq_left hweight]
  · have hweight : binaryOneCount x ≠ n - 1 := by
      intro hweight
      exact hzeroOne (by omega)
    simp [hzeroOne, hweight]

/-- A table supported only at the all-one input has the paired-power
normal form, with sign determined by the arity parity. -/
theorem binary_lastWeight_eq_pairedPower
    (g : Statement.Signature K 2) (c : K)
    (htable : ∀ x : Fin g.arity → Fin 2,
      g.table x = if binaryOneCount x = g.arity then c else 0) :
    g.table =
      (binaryPairedPowerSignature
        0 1 (c / 2) ((-1 : K) ^ g.arity) g.arity).table := by
  funext x
  rw [htable x, binaryPairedPowerSignature_table_weight]
  by_cases hfull : binaryOneCount x = g.arity
  · rw [ite_eq_left hfull, hfull]
    simp only [Nat.sub_self, pow_zero, mul_one, one_pow]
    rcases neg_one_pow_eq_or K g.arity with hsign | hsign
    · simp [hsign]
    · simp [hsign]
  · rw [ite_eq_right hfull]
    have hpositive : 0 < g.arity - binaryOneCount x := by
      have := binaryOneCount_le_arity x
      omega
    simp [hpositive.ne']

omit [CharZero K] in
/-- The sign used for the all-one paired-power form is admissible in
the four-form predicate. -/
theorem binary_lastWeight_sign_admissible
    (n : ℕ) : ((-1 : K) ^ n = 1 ∨ (-1 : K) ^ n = -1) :=
  neg_one_pow_eq_or K n

end SymPlGH.GHStatement
