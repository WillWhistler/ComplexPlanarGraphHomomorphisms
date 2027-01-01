module

public import SymPlGH.Problem.CaiChen.CaiChenCompletedRecordLowerSourceController
public import SymPlGH.Problem.CaiChen.CaiChenCompletedPacketRecordBitCap

/-!
# Bit cap for a checked lower physical frame

The physical source's frame word is paid directly by its original
CSP word and a row-count allowance. Its valid-source certificate
supplies the common row arity.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Increasing the allowed arity increases the explicit frame-word
allowance. -/
theorem physicalClassStateBitBudget_mono_arity
    (d rowCount n m : ℕ) (h : n ≤ m) :
    physicalClassStateBitBudget d n rowCount ≤
      physicalClassStateBitBudget d m rowCount := by
  unfold physicalClassStateBitBudget
  gcongr

private theorem natBitEncoding_size_le_self
    (value : ℕ) : natBitEncoding.size value ≤ value := by
  induction value with
  | zero =>
      rw [natBitEncoding_size_eq_natSize]
      decide
  | succ value ih =>
      have h := natBitEncoding_size_succ_le value
      omega

end SymPlGH.Problem.CaiChen
