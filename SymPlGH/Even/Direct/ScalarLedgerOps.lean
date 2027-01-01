module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryOps
public import SymPlGH.Statement.ScalarLedgerGrowth
public import SymPlGH.Core.Rational.RationalRowDenominatorClearing
public import SymPlGH.Encoding.NaturalSizeSum

/-!
# The ledger operations of the scalar ledger

Lemma 14.37. The scalar ledger, a torsion phase with a vector of integer exponents, is multiplied
componentwise by a program (`multiplyLedgerProgram`). Weighted by the binary size of its largest exponent, a product
weighs at most one more than its heavier factor (`natSize_add_le_max`), the weight is at most the bits
(`ledgerMagnitude_size_le`), and the bits are within a fixed multiple of the weight plus one
(`scalarLedgerBits_size_le`): these are the ledger operations of the evaluator (`scalarLedgerOps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped BigOperators Classical

variable (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ)

/-- **The binary size of the largest exponent of a ledger is at most its bits.** -/
theorem ledgerMagnitude_size_le (u : ScalarLedger G k) :
    Nat.size (ledgerMagnitude u) ≤ (scalarLedgerBits G k).size u := by
  change Nat.size (ledgerMagnitude u) ≤
    (prodBitEncoding (finiteTypeBitEncoding (CommGroup.torsion G)) (integerVectorEncoding k)).size
      (u.1, u.2.toAdd)
  rw [prodBitEncoding_size]
  dsimp only
  rw [integerVector_size_eq]
  have hS : ledgerMagnitude u < 2 ^ (∑ i, (intBitEncoding.size (u.2.toAdd i) + 1)) := by
    unfold ledgerMagnitude
    rw [Finset.sup_lt_iff (pow_pos two_pos _)]
    intro i _
    have h3 := SymPlGH.Core.natAbs_size_le_intBitEncoding (u.2.toAdd i)
    rw [natBitEncoding_size_eq_natSize] at h3
    have h4 : intBitEncoding.size (u.2.toAdd i) + 1 ≤ ∑ j, (intBitEncoding.size (u.2.toAdd j) + 1) :=
      Finset.single_le_sum (f := fun j => intBitEncoding.size (u.2.toAdd j) + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    exact lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right two_pos (by omega))
  have := Nat.size_le.mpr hS
  omega

/-- **The ledger operations of the scalar ledger** (Lemma 14.37): componentwise multiplication by a program, the
binary size of the largest exponent as weight. -/
def scalarLedgerOps : LedgerOps (ScalarLedger G k) where
  bits := scalarLedgerBits G k
  mulP := multiplyLedgerProgram
  mul_run := multiplyLedgerProgram_run
  wt u := Nat.size (ledgerMagnitude u)
  wt_mul a b := (Nat.size_le_size (ledgerMagnitude_mul a b)).trans (natSize_add_le_max _ _)
  wt_le := ledgerMagnitude_size_le G k
  sizeK := 2 * (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) + 6 * k + 3
  size_le u := by
    have h := scalarLedgerBits_size_le u
    nlinarith [Nat.zero_le (Nat.size (ledgerMagnitude u)),
      Nat.zero_le (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t)]

end SymPlGH.Evaluation.Odd.Record.EvenProg
