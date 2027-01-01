module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueLaws
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGlue
/-!
# Section 15.11, Lemma 15.38 (7g) on the other side: the concatenations of the gluing map

The two sides exchanged (Lemma 15.39): the two concatenations `C` of the gluing map of the mirror strings form a
coisometry, `C C^* = 1`, and their Gram matrix is the product of the two products over the list algebra of the lists
`listL k`, `C^* C = B₁₂ B₂₃` (part of (35a)).

* `listLawsColumn`: the Frobenius law and the coproduct law of the list algebra of `k ≥ 1` numbers of the left kind.
* `glueConcat_coisoColumn`, `glueConcat_gramColumn`.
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
theorem listLawsColumn {F : CodeFamily Bool} (k : ℕ) (hk : 0 < k) :
    FrobeniusLaw F (listL k) ∧ CoUnitLaw F (listL k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  cases n with
  | zero => exact ⟨frobeniusLaw_one _, coUnitLaw_one _⟩
  | succ n =>
    exact ⟨fun x' y' x y => list_frobenius_apply F (listL (n + 2)) x' y' x y,
      fun a x y => list_coUnit_mul (F := F) (listL (n + 2)) a x y⟩

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ)
  (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "XX" => strType q (S₀ ++ [b])
local notation "YY" => strType q (b' :: S₁)
local notation "JJ" => Fin q × Fin q

theorem glueConcat_eqColumn :
    glueConcatColumn M k S₀ b b' S₁ = concatGen (listL k) (glueCarrierXJColumn M S₀ b) (Y := YY) *
      (concatGen (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) ⊗ₖ
        (1 : Matrix (ListTupC M k × YY) (ListTupC M k × YY) ℂ)) := rfl

/-- **The concatenations of the gluing map form a coisometry**, `C C^* = 1`. -/
theorem glueConcat_coisoColumn : glueConcatColumn M k S₀ b b' S₁ * (glueConcatColumn M k S₀ b b' S₁)ᴴ = 1 := by
  have h1 := concatGen_coisometry (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ)
  have h2 := concatGen_coisometry (listL k) (glueCarrierXJColumn M S₀ b) (Y := YY)
  rw [glueConcat_eqColumn, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ ⊗ₖ _), ← mul_kronecker_mul, h1, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul,
    h2]

/-- The product over the list algebra at the junction of `S 𝒥` and `S'`, carried past the first concatenation. -/
theorem balance_concatColumn (hk : 0 < k) :
    balanceWith (listL k) (adjRight (OF) (listL k) (glueCarrierXJColumn M S₀ b)) (adjLeft (Y := YY) (OF) (listL k)) *
        (concatGen (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) ⊗ₖ
          (1 : Matrix (ListTupC M k × YY) (ListTupC M k × YY) ℂ)) =
      (concatGen (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) ⊗ₖ
          (1 : Matrix (ListTupC M k × YY) (ListTupC M k × YY) ℂ)) * glueB23Column M k S₀ b b' S₁ := by
  have e : ∀ η, adjRight (OF) (listL k) (glueCarrierXJColumn M S₀ b) η *
      concatGen (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) =
      concatGen (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) *
        ((1 : Matrix (ListTupC M k × XX) (ListTupC M k × XX) ℂ) ⊗ₖ adjRight (OF) (listL k) (M.AR.tensor M.AR) η) := fun η =>
    (concatGen_adjRight (sort := listL k) (Pc := (mirrorKindCharts M).strCarrier (S₀ ++ [b])) (M.AR.tensor M.AR) η).symm
  have hB23 : glueB23Column M k S₀ b b' S₁ = ∑ p : ListTupC M k × ListTupC M k, coUnit ((OF).frameMul (listL k)) ((OF).frameUnit (listL k)) p •
      (((1 : Matrix (ListTupC M k × XX) (ListTupC M k × XX) ℂ) ⊗ₖ adjRight (OF) (listL k) (M.AR.tensor M.AR) (Pi.single p.1 1)) ⊗ₖ
        adjLeft (Y := YY) (OF) (listL k) (Pi.single p.2 1)) := by
    ext ⟨⟨u, v⟩, w⟩ ⟨⟨u', v'⟩, w'⟩
    simp only [glueB23Column, balanceWith, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hB23, balanceWith, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ← mul_kronecker_mul, ← mul_kronecker_mul, e, Matrix.one_mul, Matrix.mul_one]

/-- **The Gram matrix of the concatenations is the product of the two products over the list algebra**,
`C^* C = B₁₂ B₂₃`. -/
theorem glueConcat_gramColumn (hk : 0 < k) :
    (glueConcatColumn M k S₀ b b' S₁)ᴴ * glueConcatColumn M k S₀ b b' S₁ = glueB12Column M k S₀ b b' S₁ * glueB23Column M k S₀ b b' S₁ := by
  obtain ⟨frob, coU⟩ := listLawsColumn (F := OF) k hk
  have g1 := concatGen_adjoint_mul_of (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) frob coU
  have g2 := concatGen_adjoint_mul_of (listL k) (glueCarrierXJColumn M S₀ b) (Y := YY) frob coU
  rw [glueConcat_eqColumn, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (concatGen _ _)ᴴ, g2,
    balance_concatColumn M k S₀ b b' S₁ hk, ← Matrix.mul_assoc, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, g1, Matrix.one_mul]
  rfl

end Corner

end SymPlGH.Paper.Section15Steps
