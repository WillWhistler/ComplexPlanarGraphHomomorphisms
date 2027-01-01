module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlue
public import SymPlGH.Paper.Section15StepsStringPassagesProofFrobOne

/-!
# Section 15.11, Lemma 15.38 (7g): the concatenations of the gluing map

The two concatenations `C` of the gluing map form a coisometry, `C C^* = 1`, and their Gram matrix is the
product of the two products over the list algebra, `C^* C = B₁₂ B₂₃` (part of (35a)).

* `listLaws`: the Frobenius law and the coproduct law of the list algebra of `k ≥ 1` numbers.
* `glueConcat_coiso`, `glueConcat_gram`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **The two laws of the list algebra of `k ≥ 1` numbers of one kind.** -/
theorem listLaws {F : CodeFamily Bool} (k : ℕ) (hk : 0 < k) :
    FrobeniusLaw F (listR k) ∧ CoUnitLaw F (listR k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  cases n with
  | zero => exact ⟨frobeniusLaw_one _, coUnitLaw_one _⟩
  | succ n =>
    exact ⟨fun x' y' x y => list_frobenius_apply F (listR (n + 2)) x' y' x y,
      fun a x y => list_coUnit_mul (F := F) (listR (n + 2)) a x y⟩

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ)
  (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "XX" => strType q (S₀ ++ [b])
local notation "YY" => strType q (b' :: S₁)
local notation "JJ" => Fin q × Fin q

theorem glueConcat_eq :
    glueConcat M k S₀ b b' S₁ = concatGen (listR k) (glueCarrierXJ M S₀ b) (Y := YY) *
      (concatGen (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) ⊗ₖ
        (1 : Matrix (ListTup M k × YY) (ListTup M k × YY) ℂ)) := rfl

/-- **The concatenations of the gluing map form a coisometry**, `C C^* = 1`. -/
theorem glueConcat_coiso : glueConcat M k S₀ b b' S₁ * (glueConcat M k S₀ b b' S₁)ᴴ = 1 := by
  have h1 := concatGen_coisometry (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ)
  have h2 := concatGen_coisometry (listR k) (glueCarrierXJ M S₀ b) (Y := YY)
  rw [glueConcat_eq, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ ⊗ₖ _), ← mul_kronecker_mul, h1, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul,
    h2]

/-- The product over the list algebra at the junction of `S 𝒥` and `S'`, carried past the first concatenation. -/
theorem balance_concat (hk : 0 < k) :
    balanceWith (listR k) (adjRight (OF) (listR k) (glueCarrierXJ M S₀ b)) (adjLeft (Y := YY) (OF) (listR k)) *
        (concatGen (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) ⊗ₖ
          (1 : Matrix (ListTup M k × YY) (ListTup M k × YY) ℂ)) =
      (concatGen (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) ⊗ₖ
          (1 : Matrix (ListTup M k × YY) (ListTup M k × YY) ℂ)) * glueB23 M k S₀ b b' S₁ := by
  have e : ∀ η, adjRight (OF) (listR k) (glueCarrierXJ M S₀ b) η *
      concatGen (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) =
      concatGen (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) *
        ((1 : Matrix (ListTup M k × XX) (ListTup M k × XX) ℂ) ⊗ₖ adjRight (OF) (listR k) (M.AL.tensor M.AL) η) := fun η =>
    (concatGen_adjRight (sort := listR k) (Pc := (shoreKindCharts M).strCarrier (S₀ ++ [b])) (M.AL.tensor M.AL) η).symm
  have hB23 : glueB23 M k S₀ b b' S₁ = ∑ p : ListTup M k × ListTup M k, coUnit ((OF).frameMul (listR k)) ((OF).frameUnit (listR k)) p •
      (((1 : Matrix (ListTup M k × XX) (ListTup M k × XX) ℂ) ⊗ₖ adjRight (OF) (listR k) (M.AL.tensor M.AL) (Pi.single p.1 1)) ⊗ₖ
        adjLeft (Y := YY) (OF) (listR k) (Pi.single p.2 1)) := by
    ext ⟨⟨u, v⟩, w⟩ ⟨⟨u', v'⟩, w'⟩
    simp only [glueB23, balanceWith, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hB23, balanceWith, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ← mul_kronecker_mul, ← mul_kronecker_mul, e, Matrix.one_mul, Matrix.mul_one]

/-- **The Gram matrix of the concatenations is the product of the two products over the list algebra**,
`C^* C = B₁₂ B₂₃`. -/
theorem glueConcat_gram (hk : 0 < k) :
    (glueConcat M k S₀ b b' S₁)ᴴ * glueConcat M k S₀ b b' S₁ = glueB12 M k S₀ b b' S₁ * glueB23 M k S₀ b b' S₁ := by
  obtain ⟨frob, coU⟩ := listLaws (F := OF) k hk
  have g1 := concatGen_adjoint_mul_of (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) frob coU
  have g2 := concatGen_adjoint_mul_of (listR k) (glueCarrierXJ M S₀ b) (Y := YY) frob coU
  rw [glueConcat_eq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (concatGen _ _)ᴴ, g2,
    balance_concat M k S₀ b b' S₁ hk, ← Matrix.mul_assoc, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, g1, Matrix.one_mul]
  rfl

end Corner

end SymPlGH.Paper.Section15Steps
