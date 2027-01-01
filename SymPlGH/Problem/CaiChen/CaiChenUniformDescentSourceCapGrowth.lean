module

public import SymPlGH.Problem.CaiChen.CaiChenUniformDescentCappedExact
public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarCapGrowth

/-!
# Original-source growth of the homogeneous packet-stack cap

The physical list framing, variable-count bound, and direct
per-record source budget give one fixed polynomial cap for every
prefix stack of a certified homogeneous descent list.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity

/-- The bit budget of the packet-stack cap, in terms of the source size. -/
noncomputable def uniformSourcePaidPacketStackBitBudget
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (sourceBits : ℕ) : ℕ :=
  2 * (sourceBits *
    (completedPacketRecordSourceBudget P L sourceBits + 1) +
      1)

/-- The packet stack bit budget is polynomially bounded. -/
theorem uniformSourcePaidPacketStackBitBudget_poly
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    PolynomiallyBoundedBy
      (fun n : ℕ => uniformSourcePaidPacketStackBitBudget
        P L n)
      (fun n => n) := by
  have hsource : PolynomiallyBoundedBy
      (fun n : ℕ => n) (fun n => n) :=
    polynomiallyBoundedBy_refl _
  have hrecord := completedPacketRecordSourceBudget_poly P L
  unfold uniformSourcePaidPacketStackBitBudget
  exact (PolynomiallyBoundedBy.const 2).mul
    ((hsource.mul
      (hrecord.add (PolynomiallyBoundedBy.const 1))).add
        (PolynomiallyBoundedBy.const 1))

end SymPlGH.Problem.CaiChen
