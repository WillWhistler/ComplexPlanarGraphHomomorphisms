module

public import SymPlGH.Problem.Binary.BinaryRecurrenceTwo
/-!
# Binomial coefficients of symmetric Boolean signatures

The assignment with ones on a chosen subset of ports is an equivalence
between Boolean words and subsets. Consequently exactly `n.choose k`
words have Hamming weight `k`. For any symmetric signature, its
generating-polynomial coefficient is that count times the canonical
table coordinate. This upgrades the order-two recurrence factorization
from binary power sums to arbitrary symmetric Boolean signatures.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

/-- Positions carrying one in a Boolean word. -/
def binaryOneSupport {n : ℕ} (x : Fin n → Fin 2) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => x j = 1)

/-- The subset cardinality is the word's Hamming weight. -/
theorem binaryOneSupport_card {n : ℕ} (x : Fin n → Fin 2) :
    (binaryOneSupport x).card = binaryOneCount x := by
  classical
  unfold binaryOneSupport binaryOneCount
  rfl

/-- Boolean words and subsets of their port set are equivalent. -/
def binarySupportEquiv (n : ℕ) :
    (Fin n → Fin 2) ≃ Finset (Fin n) where
  toFun := binaryOneSupport
  invFun := fun s j => if j ∈ s then 1 else 0
  left_inv := by
    intro x
    funext j
    by_cases hj : x j = 1
    · simp [binaryOneSupport, hj]
    · have hz : x j = 0 := by omega
      simp [binaryOneSupport, hz]
  right_inv := by
    intro s
    ext j
    simp [binaryOneSupport]

end SymPlGH.GHStatement
