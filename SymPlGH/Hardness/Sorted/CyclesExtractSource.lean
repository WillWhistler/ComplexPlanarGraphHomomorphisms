module

public import SymPlGH.Problem.Four.FourPortDefectSourceRoster
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgatePublicIdentity
public import SymPlGH.Problem.AdaptivePublicReduction
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer

/-!
# (Lemma 27.12): the Boolean source of the extraction

Lemma 27.12, with Theorem 2.6 (Cai and Fu). For a
one-bit signature `φ` on the subsets of `n` ports, the Boolean gate `B`
has unnormalized Walsh transform `φ` (`extractionGateTable`, the inverse
transform). The fixed language `{W, B}` with the Ising binary `W` of
off-diagonal ratio two is neither of product type nor affine; in the
Hadamard chart its gate is a matchgate exactly when `φ` satisfies the
matchgate identities. So if `φ` is not a matchgate, the planar Boolean
CSP of the language is adaptively hard (`extractionLanguage_turingHard`),
and a costed finite query from it to a public problem makes that problem
hard (`isTuringHard_of_extractionQuery`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.Statement SymPlGH.Problem SymPlGH.Bridge SymPlGH.Core
open SymPlGH.Reduction.Exact
open SymPlGH.SheetSelector SymPlGH.IsingProbes PlanarHom.Complexity
open SymPlGH.GHStatement (HasBinaryMatchgateIdentities)
open scoped BigOperators Classical

/-- The ports carrying a one in a Boolean word. -/
def cubeSupport {n : ℕ} (s : Cube n) : Finset (Fin n) := Finset.univ.filter fun i => s i = true

/-- The inverse Walsh transform of a function on Boolean words. -/
def inverseWalshTable {K : Type} [Field K] {n : ℕ} (F : Cube n → K) (x : Cube n) : K :=
  ((2 : K) ^ n)⁻¹ * ∑ s : Cube n, F s * booleanCharacter s x

/-- The full Hadamard transform of the inverse Walsh table of `F` is `F`. -/
theorem caiFuFullHadamard_inverseWalshTable {K : Type} [Field K] [CharZero K] {n : ℕ}
    (F : Cube n → K) (bits : Fin n → Fin 2) :
    caiFuFullHadamard (fun x => inverseWalshTable F (finTwoEquiv ∘ x)) bits =
      F (finTwoEquiv ∘ bits) := by
  rw [caiFuFullHadamard_eq_cubeCharacters]
  unfold inverseWalshTable
  let target := finTwoEquiv ∘ bits
  calc
    _ = ((2 : K) ^ n)⁻¹ * ∑ s : Cube n,
        F s * ∑ x : Cube n, booleanCharacter (K := K) s x * booleanCharacter x target := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = _ := by
      simp_rw [sum_booleanCharacter_comp, mul_ite, mul_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [mul_comm (F target), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]

/-- **The extraction gate**: the Boolean table with unnormalized Walsh
transform `φ`. -/
def extractionGateTable {K : Type} [Field K] {n : ℕ} (φ : Finset (Fin n) → K)
    (x : Fin n → Fin 2) : K :=
  inverseWalshTable (fun s => φ (cubeSupport s)) (finTwoEquiv ∘ x)

/-- The full Hadamard transform of the extraction gate table at a bit word is `φ` of the support of
    the word. -/
theorem caiFuFullHadamard_extractionGateTable {K : Type} [Field K] [CharZero K] {n : ℕ}
    (φ : Finset (Fin n) → K) (bits : Fin n → Fin 2) :
    caiFuFullHadamard (extractionGateTable φ) bits = φ (cubeSupport (finTwoEquiv ∘ bits)) :=
  caiFuFullHadamard_inverseWalshTable (fun s => φ (cubeSupport s)) bits

/-- The support of the indicator word of a set is the set. -/
theorem cubeSupport_binaryWordOfSupport {n : ℕ} (S : Finset (Fin n)) :
    cubeSupport (finTwoEquiv ∘ fun p : Fin n => if p ∈ S then (1 : Fin 2) else 0) = S := by
  ext i
  by_cases h : i ∈ S <;> simp [cubeSupport, h] <;> rfl

end SymPlGH.Hardness.Sorted.Cycles
