module

public import SymPlGH.Problem.Twin.TwinMomentFiniteCheck
public import SymPlGH.Statement.Defs

/-!
# Binary power sums as Holant signatures

A finite sum of tensor powers of Boolean vectors defines a symmetric
signature. Its table value at an input of Hamming weight `k` is the
weighted power sum `Σ cᵢ αᵢᵏ βᵢ⁽ⁿ⁻ᵏ⁾`. The coefficient of `X^k` in the
associated polynomial is the same sum multiplied by `n.choose k`.
Canonical Boolean inputs realize every `k ≤ n`, so equality of
signature tables implies equality of the associated polynomials.
The Waring-rank lower bound therefore applies directly to signature
tables, as needed.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open Polynomial SymPlGH.Statement
variable {K : Type} [Field K]

/-- Hamming weight of an ordered Boolean input. -/
def binaryOneCount {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun j => x j = 1)).card

/-- Input whose first `k` ports carry one. -/
def binaryCanonicalAssignment (n k : ℕ) : Fin n → Fin 2 :=
  fun j => if j.val < k then 1 else 0

/-- A rank-one tensor table depends only on Hamming weight. -/
theorem binaryTensorPower_eq
    (alpha beta : K) {n : ℕ} (x : Fin n → Fin 2) :
    (∏ j : Fin n, if x j = 1 then alpha else beta) =
      alpha ^ binaryOneCount x * beta ^ (n - binaryOneCount x) := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun j => x j = 1)
  have hother :
      (Finset.univ.filter (fun j : Fin n => ¬ x j = 1)).card =
        n - binaryOneCount x := by
    unfold binaryOneCount
    simp only [Finset.card_fin] at hpart
    omega
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  rw [hother]
  rfl

/-- The canonical assignment with `k` ones has `k` ones. -/
theorem binaryOneCount_canonical (n k : ℕ) (hk : k ≤ n) :
    binaryOneCount (binaryCanonicalAssignment n k) = k := by
  classical
  unfold binaryOneCount binaryCanonicalAssignment
  have hfilter :
      (Finset.univ.filter
        (fun j : Fin n => (if j.val < k then (1 : Fin 2) else 0) = 1)) =
      Finset.univ.filter (fun j : Fin n => j.val < k) := by
    ext j
    by_cases hj : j.val < k <;> simp [hj]
  rw [hfilter, ← Fintype.card_subtype]
  exact Fintype.card_fin_lt_of_le hk

/-- Symmetric signature defined by a finite sum of rank-one tensor powers. -/
def binaryPowerSignature {I : Type} [Fintype I]
    (alpha beta coefficient : I → K) (n : ℕ) :
    Statement.Signature K 2 where
  arity := n
  table := fun x =>
    ∑ i : I,
      coefficient i * alpha i ^ binaryOneCount x *
        beta i ^ (n - binaryOneCount x)

/-- The binary power signature takes at a word `x` the value `∑_i c_i ∏_j (α_i if x_j = 1, β_i
    otherwise)`. -/
theorem binaryPowerSignature_table_tensor
    {I : Type} [Fintype I]
    (alpha beta coefficient : I → K) (n : ℕ)
    (x : Fin n → Fin 2) :
    (binaryPowerSignature alpha beta coefficient n).table x =
      ∑ i : I, coefficient i *
        ∏ j : Fin n, if x j = 1 then alpha i else beta i := by
  classical
  unfold binaryPowerSignature
  apply Finset.sum_congr rfl
  intro i _
  rw [binaryTensorPower_eq]
  ring

/-- The power signature is symmetric. -/
theorem binaryPowerSignature_symmetric
    {I : Type} [Fintype I]
    (alpha beta coefficient : I → K) (n : ℕ)
    (x y : Fin n → Fin 2)
    (h : binaryOneCount x = binaryOneCount y) :
    (binaryPowerSignature alpha beta coefficient n).table x =
      (binaryPowerSignature alpha beta coefficient n).table y := by
  simp [binaryPowerSignature, h]

end SymPlGH.GHStatement
