module

public import SymPlGH.Statement.ScalarLedgerPrograms
public import SymPlGH.Core.Rational.RationalRowDenominatorClearing

/-!
# Binary size along the scalar recipe

Products, quotients and any fixed group endomorphism have linear
growth in exponent magnitudes. A local step with a fixed number of
inputs therefore has at most linear growth in bit length along a
topologically ordered recipe.
-/

@[expose] public section

namespace SymPlGH.UnitEquation

open SymPlGH.Complexity.Structured
open scoped Classical

noncomputable section

variable {G : Type} [CommGroup G] {k : ℕ}

local notation "T" => CommGroup.torsion G
local notation "E" => ScalarLedger G k

/-- The largest absolute value of an exponent of the ledger. -/
def ledgerMagnitude (u : E) : ℕ := Finset.univ.sup fun i => (u.2.toAdd i).natAbs

/-- Each exponent of a ledger entry is bounded by its magnitude. -/
theorem exponent_natAbs_le_ledgerMagnitude (u : E) (i : Fin k) :
    (u.2.toAdd i).natAbs ≤ ledgerMagnitude u :=
  Finset.le_sup (f := fun j => (u.2.toAdd j).natAbs) (Finset.mem_univ i)

private theorem ledgerMagnitude_eq_zero_of_exponents (u : E) (zero : u.2 = 1) : ledgerMagnitude u = 0 := by
  simp [ledgerMagnitude, zero, show (Multiplicative.toAdd (1 : Multiplicative (Fin k → ℤ))) = 0 from rfl]

/-- The ledger magnitude of one is zero. -/
@[simp] theorem ledgerMagnitude_one : ledgerMagnitude (1 : E) = 0 :=
  ledgerMagnitude_eq_zero_of_exponents 1 rfl

/-- The ledger magnitude of a product is at most the sum of the magnitudes. -/
theorem ledgerMagnitude_mul (a b : E) : ledgerMagnitude (a*b) ≤ ledgerMagnitude a + ledgerMagnitude b := by
  apply Finset.sup_le
  intro i _
  change (a.2.toAdd i + b.2.toAdd i).natAbs ≤ _
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
    (exponent_natAbs_le_ledgerMagnitude a i) (exponent_natAbs_le_ledgerMagnitude b i))

/-- The magnitude of a quotient is at most the sum of the magnitudes. -/
theorem ledgerMagnitude_div (a b : E) : ledgerMagnitude (a/b) ≤ ledgerMagnitude a + ledgerMagnitude b := by
  apply Finset.sup_le
  intro i _
  change (a.2.toAdd i - b.2.toAdd i).natAbs ≤ _
  rw [sub_eq_add_neg]
  refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add (exponent_natAbs_le_ledgerMagnitude a i) ?_)
  simpa only [Int.natAbs_neg] using exponent_natAbs_le_ledgerMagnitude b i

/-- The torsion tag has fixed size, and every signed exponent uses
at most the binary size of the largest magnitude plus its sign. -/
theorem scalarLedgerBits_size_le [Fintype (CommGroup.torsion G)] (u : E) :
    (scalarLedgerBits G k).size u ≤
      2 * (∑ t : T, (finiteTypeBitEncoding T).size t) + 1 +
        2 * (k * (Nat.size (ledgerMagnitude u) + 2) + 1) := by
  change (prodBitEncoding (finiteTypeBitEncoding T) (integerVectorEncoding k)).size
    (u.1, u.2.toAdd) ≤ _
  rw [prodBitEncoding_size]
  have phase := finiteTypeBitEncoding_size_le_uniform T u.1
  have row : (integerVectorEncoding k).size u.2.toAdd ≤ 2 * (k * (Nat.size (ledgerMagnitude u) + 2) + 1) := by
    unfold BitEncoding.size
    rw [integerVector_encode_eq_list]
    change (listBitEncoding intBitEncoding).size (List.ofFn u.2.toAdd) ≤ _
    rw [listBitEncoding_size]
    apply Nat.mul_le_mul_left
    have h := listEncodingTokenCount_le intBitEncoding (List.ofFn u.2.toAdd)
      (Nat.size (ledgerMagnitude u) + 1) (by
        intro z hz
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
        have h := SymPlGH.Core.intBitEncoding_size_le_natAbs_add_one (u.2.toAdd i)
        rw [natBitEncoding_size_eq_natSize] at h
        exact h.trans (Nat.add_le_add_right (Nat.size_le_size (exponent_natAbs_le_ledgerMagnitude u i)) 1))
    simpa only [List.length_ofFn, Nat.add_assoc] using h
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 phase) 1) row

end
end SymPlGH.UnitEquation
