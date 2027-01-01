module

public import SymPlGH.Statement.ScalarLedgerBitBounds
public import SymPlGH.Complexity.Structured.IntegerListSum

/-!
# The growth of the bits of a ledger under a product

Lemma 14.23 (the count) and Lemma 14.34. The bits of the product of two ledgers
exceed those of the first by at most the bits of every torsion tag and, for every exponent, the binary size of the
largest exponent of the second and three (`scalarLedgerBits_size_mul_le`): an exponent of the product is the sum of the
two exponents, whose binary size exceeds that of the first by at most that of the second and two.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.UnitEquation

open SymPlGH.Complexity.Structured
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "T" => CommGroup.torsion G
local notation "E" => ScalarLedger G k

/-- The token count of a list encoding is one plus the sum of the element sizes plus one each. -/
theorem listEncodingTokenCount_eq_sum {α : Type*} (enc : BitEncoding α) :
    ∀ l : List α, listEncodingTokenCount enc l = (l.map fun x => enc.size x + 1).sum + 1
  | [] => rfl
  | x :: l => by
      simp only [listEncodingTokenCount, List.map_cons, List.sum_cons, listEncodingTokenCount_eq_sum enc l]
      omega

/-- The bits of an integer vector: two per token, a token per coordinate and per bit of it, and one closing token. -/
theorem integerVector_size_eq (v : Fin k → ℤ) :
    (integerVectorEncoding k).size v = 2 * ((∑ i, (intBitEncoding.size (v i) + 1)) + 1) := by
  unfold BitEncoding.size
  rw [integerVector_encode_eq_list]
  change (listBitEncoding intBitEncoding).size (List.ofFn v) = _
  rw [listBitEncoding_size, listEncodingTokenCount_eq_sum, List.map_ofFn, List.sum_ofFn]
  rfl

/-- **The bits of a product of ledgers** exceed those of the first factor by at most the bits of the torsion tags and
`2k` times the binary size of the largest exponent of the second factor and three. -/
theorem scalarLedgerBits_size_mul_le (a b : E) :
    (scalarLedgerBits G k).size (a * b) ≤ (scalarLedgerBits G k).size a +
      2 * (∑ t : T, (finiteTypeBitEncoding T).size t) + 2 * (k * (Nat.size (ledgerMagnitude b) + 3)) := by
  change (prodBitEncoding (finiteTypeBitEncoding T) (integerVectorEncoding k)).size ((a * b).1, (a * b).2.toAdd) ≤
    (prodBitEncoding (finiteTypeBitEncoding T) (integerVectorEncoding k)).size (a.1, a.2.toAdd) + _ + _
  rw [prodBitEncoding_size, prodBitEncoding_size]
  dsimp only
  rw [integerVector_size_eq, integerVector_size_eq]
  have phase := finiteTypeBitEncoding_size_le_uniform T (a * b).1
  have hv : ∀ i, intBitEncoding.size ((a * b).2.toAdd i) ≤
      intBitEncoding.size (a.2.toAdd i) + (Nat.size (ledgerMagnitude b) + 3) := by
    intro i
    have e : (a * b).2.toAdd i = a.2.toAdd i + b.2.toAdd i := rfl
    rw [e]
    have h₁ := intBitEncoding_size_add_le (a.2.toAdd i) (b.2.toAdd i)
    have h₂ := SymPlGH.Core.intBitEncoding_size_le_natAbs_add_one (b.2.toAdd i)
    rw [natBitEncoding_size_eq_natSize] at h₂
    have h₃ := Nat.size_le_size (exponent_natAbs_le_ledgerMagnitude b i)
    omega
  have hsum : ∑ i, (intBitEncoding.size ((a * b).2.toAdd i) + 1) ≤
      ∑ i, (intBitEncoding.size (a.2.toAdd i) + 1) + k * (Nat.size (ledgerMagnitude b) + 3) := by
    calc ∑ i, (intBitEncoding.size ((a * b).2.toAdd i) + 1)
        ≤ ∑ i : Fin k, ((intBitEncoding.size (a.2.toAdd i) + 1) + (Nat.size (ledgerMagnitude b) + 3)) :=
          Finset.sum_le_sum fun i _ => by have := hv i; omega
      _ = ∑ i, (intBitEncoding.size (a.2.toAdd i) + 1) + k * (Nat.size (ledgerMagnitude b) + 3) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

end SymPlGH.UnitEquation
