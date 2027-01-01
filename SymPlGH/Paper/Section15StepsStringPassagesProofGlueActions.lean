module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueData
public import SymPlGH.Paper.Section15StepsListStar

/-!
# Section 15.11, Lemma 15.38 (7g (i)): the gluing map intertwines the two actions of the list algebra

`Θ_{S,S'} = R_{S S'} d C P` carries the left action of `𝒩` on the first factor `𝒩 ⊗ S` of its source to
the left action on `𝒩 ⊗ S S'`, and the right action on the last factor `𝒩 ⊗ S'` to the right action on
`𝒩 ⊗ S S'`: the cuts commute with the actions at the central place, the concatenations carry them
(`concatGen_adjLeft`, `concatGen_adjRight`), and the contraction is a natural map of carriers.

* `gluing_eq_pieces`: `Θ = R_{S S'} d (C P)`.
* `gluing_adjLeft`, `gluing_adjRight`: the two intertwinings.
* `gluing_adj_adjLeft`, `gluing_adj_adjRight`: the same for `Θ^*`, through the adjoints of the actions.
* `thetaPass_blocks_comm`: a carried passage commutes with every map intertwined as above.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **A carried passage commutes with an intertwined family closed under adjoints**: if `Θ g(η) = f(η) Θ`
for every `η`, the adjoints of `f(η)` and `g(η)` are `f(η')` and `g(η')` for one `η'`, and the blocks of
`c` commute with every `g(η)`, the blocks of `κ⁻¹ (Θ ⊗ 1) c (1 ⊗ Θ^*)` commute with every `f(η)`. -/
theorem thetaPass_blocks_comm {ι : Type} (κ : ℂ) (Θ : Matrix Y X ℂ) (c : Matrix (X × D) (D × X) ℂ)
    (f : ι → Matrix Y Y ℂ) (g : ι → Matrix X X ℂ) (hfg : ∀ i, Θ * g i = f i * Θ)
    (hstar : ∀ i, ∃ j, (f i)ᴴ = f j ∧ (g i)ᴴ = g j)
    (hc : ∀ i a b, passageBlock c a b * g i = g i * passageBlock c a b) (i : ι) (a b : D) :
    passageBlock (thetaPass κ Θ c) a b * f i = f i * passageBlock (thetaPass κ Θ c) a b := by
  obtain ⟨j, hfj, hgj⟩ := hstar i
  have hf' : Θᴴ * f i = g i * Θᴴ := by
    have e := congrArg conjTranspose (hfg j)
    rw [conjTranspose_mul, conjTranspose_mul, ← hfj, ← hgj, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose] at e
    exact e.symm
  rw [passageBlock_thetaPass, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  rw [Matrix.mul_assoc, hf', ← Matrix.mul_assoc, Matrix.mul_assoc Θ, hc, ← Matrix.mul_assoc, hfg]
  simp only [Matrix.mul_assoc]

end Generic

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)
  (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "XX" => strType q (S₀ ++ [b])
local notation "YY" => strType q (b' :: S₁)
local notation "JJ" => Fin q × Fin q
local notation "TT" => strType q ((S₀ ++ [b]) ++ (b' :: S₁))
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass

theorem gluing_eq_pieces :
    gluing M k r S₀ b b' S₁ =
      returning (shoreKindCharts M) (listR k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) * glueD M k S₀ b b' S₁ *
        (glueConcat M k S₀ b b' S₁ * glueSourceCut M k r S₀ b b' S₁) := by
  simp only [gluing, glueD, glueConcat, glueSourceCut]
  erw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [returning, returnProj, Matrix.mul_assoc]

/-- The left action on the first factor of the source of `Θ`. -/
abbrev glueSrcLeft (η : ListTup M k → ℂ) :
    Matrix (((ListTup M k × XX) × (ListTup M k × JJ)) × (ListTup M k × YY))
      (((ListTup M k × XX) × (ListTup M k × JJ)) × (ListTup M k × YY)) ℂ :=
  (adjLeft (Y := XX) (OF) (listR k) η ⊗ₖ (1 : Matrix (ListTup M k × JJ) (ListTup M k × JJ) ℂ)) ⊗ₖ
    (1 : Matrix (ListTup M k × YY) (ListTup M k × YY) ℂ)

/-- The right action on the last factor of the source of `Θ`. -/
abbrev glueSrcRight (η : ListTup M k → ℂ) :
    Matrix (((ListTup M k × XX) × (ListTup M k × JJ)) × (ListTup M k × YY))
      (((ListTup M k × XX) × (ListTup M k × JJ)) × (ListTup M k × YY)) ℂ :=
  (1 : Matrix ((ListTup M k × XX) × (ListTup M k × JJ)) ((ListTup M k × XX) × (ListTup M k × JJ)) ℂ) ⊗ₖ
    adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier (b' :: S₁)) η

theorem glueSourceCut_left (η : ListTup M k → ℂ) :
    glueSourceCut M k r S₀ b b' S₁ * glueSrcLeft M k S₀ b b' S₁ η =
      glueSrcLeft M k S₀ b b' S₁ η * glueSourceCut M k r S₀ b b' S₁ := by
  have h := (returning_comm (shoreKindCharts M) (listR k) pR (S₀ ++ [b]) (pR_central M k r) η).1
  rw [glueSourceCut, glueSrcLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, h]
  simp only [Matrix.mul_one, Matrix.one_mul]

theorem glueSourceCut_right (η : ListTup M k → ℂ) :
    glueSourceCut M k r S₀ b b' S₁ * glueSrcRight M k S₀ b b' S₁ η =
      glueSrcRight M k S₀ b b' S₁ η * glueSourceCut M k r S₀ b b' S₁ := by
  have h := (returning_comm (shoreKindCharts M) (listR k) pR (b' :: S₁) (pR_central M k r) η).2
  rw [glueSourceCut, glueSrcRight, ← mul_kronecker_mul, ← mul_kronecker_mul, h]
  simp only [Matrix.mul_one, Matrix.one_mul]

theorem glueConcat_left (η : ListTup M k → ℂ) :
    glueConcat M k S₀ b b' S₁ * glueSrcLeft M k S₀ b b' S₁ η =
      adjLeft (Y := (XX × JJ) × YY) (OF) (listR k) η * glueConcat M k S₀ b b' S₁ := by
  have h1 : (concatGen (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) ⊗ₖ
        (1 : Matrix (ListTup M k × YY) (ListTup M k × YY) ℂ)) * glueSrcLeft M k S₀ b b' S₁ η =
      (adjLeft (Y := XX × JJ) (OF) (listR k) η ⊗ₖ (1 : Matrix (ListTup M k × YY) (ListTup M k × YY) ℂ)) *
        (concatGen (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) ⊗ₖ
          (1 : Matrix (ListTup M k × YY) (ListTup M k × YY) ℂ)) := by
    rw [glueSrcLeft, ← mul_kronecker_mul, ← mul_kronecker_mul,
      concatGen_adjLeft (sort := listR k) (Pc := (shoreKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) η,
      Matrix.mul_one]
  rw [glueConcat_eq, Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
    concatGen_adjLeft (sort := listR k) (Pc := glueCarrierXJ M S₀ b) (Y := YY) η, Matrix.mul_assoc]

theorem glueConcat_right (η : ListTup M k → ℂ) :
    glueConcat M k S₀ b b' S₁ * glueSrcRight M k S₀ b b' S₁ η =
      adjRight (OF) (listR k) (glueCarrier M S₀ b b' S₁) η * glueConcat M k S₀ b b' S₁ := by
  have h1 : (concatGen (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) ⊗ₖ
        (1 : Matrix (ListTup M k × YY) (ListTup M k × YY) ℂ)) * glueSrcRight M k S₀ b b' S₁ η =
      ((1 : Matrix (ListTup M k × (XX × JJ)) (ListTup M k × (XX × JJ)) ℂ) ⊗ₖ
          adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier (b' :: S₁)) η) *
        (concatGen (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) ⊗ₖ
          (1 : Matrix (ListTup M k × YY) (ListTup M k × YY) ℂ)) := by
    rw [glueSrcRight, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  rw [glueConcat_eq, Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
    concatGen_adjRight (sort := listR k) (Pc := glueCarrierXJ M S₀ b) (Y := YY)
      ((shoreKindCharts M).strCarrier (b' :: S₁)) η, Matrix.mul_assoc]

theorem glueD_left (η : ListTup M k → ℂ) :
    glueD M k S₀ b b' S₁ * adjLeft (Y := (XX × JJ) × YY) (OF) (listR k) η =
      adjLeft (Y := TT) (OF) (listR k) η * glueD M k S₀ b b' S₁ := by
  rw [glueD, adjLeft, adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one]

theorem glueD_right (η : ListTup M k → ℂ) :
    glueD M k S₀ b b' S₁ * adjRight (OF) (listR k) (glueCarrier M S₀ b b' S₁) η =
      adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier ((S₀ ++ [b]) ++ (b' :: S₁))) η *
        glueD M k S₀ b b' S₁ :=
  adjRight_carrierHom (listR k) (glueCarrier M S₀ b b' S₁)
    ((shoreKindCharts M).strCarrier ((S₀ ++ [b]) ++ (b' :: S₁))) _ (thetaContract_hom M S₀ b b' S₁) η

/-- **`Θ` carries the left action on `𝒩 ⊗ S` to the left action on `𝒩 ⊗ S S'`.** -/
theorem gluing_adjLeft (η : ListTup M k → ℂ) :
    gluing M k r S₀ b b' S₁ * glueSrcLeft M k S₀ b b' S₁ η =
      adjLeft (Y := TT) (OF) (listR k) η * gluing M k r S₀ b b' S₁ := by
  have hT := (returning_comm (shoreKindCharts M) (listR k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) (pR_central M k r) η).1
  rw [gluing_eq_pieces]
  set Rt := returning (shoreKindCharts M) (listR k) pR ((S₀ ++ [b]) ++ (b' :: S₁))
  calc Rt * glueD M k S₀ b b' S₁ * (glueConcat M k S₀ b b' S₁ * glueSourceCut M k r S₀ b b' S₁) *
        glueSrcLeft M k S₀ b b' S₁ η
      = Rt * (glueD M k S₀ b b' S₁ * (glueConcat M k S₀ b b' S₁ *
          (glueSourceCut M k r S₀ b b' S₁ * glueSrcLeft M k S₀ b b' S₁ η))) := by
        simp only [Matrix.mul_assoc]
    _ = Rt * (glueD M k S₀ b b' S₁ * ((glueConcat M k S₀ b b' S₁ * glueSrcLeft M k S₀ b b' S₁ η) *
          glueSourceCut M k r S₀ b b' S₁)) := by
        rw [glueSourceCut_left, Matrix.mul_assoc]
    _ = (Rt * adjLeft (Y := TT) (OF) (listR k) η) * glueD M k S₀ b b' S₁ *
          (glueConcat M k S₀ b b' S₁ * glueSourceCut M k r S₀ b b' S₁) := by
        rw [glueConcat_left]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (glueD M k S₀ b b' S₁) (adjLeft (Y := (XX × JJ) × YY) (OF) (listR k) η), glueD_left]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hT]; simp only [Matrix.mul_assoc]

/-- **`Θ` carries the right action on `𝒩 ⊗ S'` to the right action on `𝒩 ⊗ S S'`.** -/
theorem gluing_adjRight (η : ListTup M k → ℂ) :
    gluing M k r S₀ b b' S₁ * glueSrcRight M k S₀ b b' S₁ η =
      adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier ((S₀ ++ [b]) ++ (b' :: S₁))) η *
        gluing M k r S₀ b b' S₁ := by
  have hT := (returning_comm (shoreKindCharts M) (listR k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) (pR_central M k r) η).2
  rw [gluing_eq_pieces]
  set Rt := returning (shoreKindCharts M) (listR k) pR ((S₀ ++ [b]) ++ (b' :: S₁))
  calc Rt * glueD M k S₀ b b' S₁ * (glueConcat M k S₀ b b' S₁ * glueSourceCut M k r S₀ b b' S₁) *
        glueSrcRight M k S₀ b b' S₁ η
      = Rt * (glueD M k S₀ b b' S₁ * (glueConcat M k S₀ b b' S₁ *
          (glueSourceCut M k r S₀ b b' S₁ * glueSrcRight M k S₀ b b' S₁ η))) := by
        simp only [Matrix.mul_assoc]
    _ = Rt * (glueD M k S₀ b b' S₁ * ((glueConcat M k S₀ b b' S₁ * glueSrcRight M k S₀ b b' S₁ η) *
          glueSourceCut M k r S₀ b b' S₁)) := by
        rw [glueSourceCut_right, Matrix.mul_assoc]
    _ = (Rt * adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier ((S₀ ++ [b]) ++ (b' :: S₁))) η) *
          glueD M k S₀ b b' S₁ * (glueConcat M k S₀ b b' S₁ * glueSourceCut M k r S₀ b b' S₁) := by
        rw [glueConcat_right]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (glueD M k S₀ b b' S₁) (adjRight (OF) (listR k) (glueCarrier M S₀ b b' S₁) η),
          glueD_right]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hT]; simp only [Matrix.mul_assoc]

theorem glueSrcLeft_star (η : ListTup M k → ℂ) :
    ∃ η', (adjLeft (Y := TT) (OF) (listR k) η)ᴴ = adjLeft (Y := TT) (OF) (listR k) η' ∧
      (glueSrcLeft M k S₀ b b' S₁ η)ᴴ = glueSrcLeft M k S₀ b b' S₁ η' := by
  obtain ⟨η', h, -⟩ := adjLeft_star (Y := TT) (OF) (listR k) η
  refine ⟨η', ?_, ?_⟩
  · rw [adjLeft, adjLeft, conjTranspose_kronecker, conjTranspose_one, h]
  · rw [glueSrcLeft, glueSrcLeft, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_one, adjLeft, adjLeft, conjTranspose_kronecker, conjTranspose_one, h]

theorem glueSrcRight_star (η : ListTup M k → ℂ) :
    ∃ η', (adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier ((S₀ ++ [b]) ++ (b' :: S₁))) η)ᴴ =
        adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier ((S₀ ++ [b]) ++ (b' :: S₁))) η' ∧
      (glueSrcRight M k S₀ b b' S₁ η)ᴴ = glueSrcRight M k S₀ b b' S₁ η' := by
  obtain ⟨η', h⟩ := listRight_star (OF) (listR k) η
  refine ⟨η', ?_, ?_⟩
  · rw [adjRight_eq_conj, adjRight_eq_conj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_kronecker, conjTranspose_one, h, Matrix.mul_assoc]
  · rw [glueSrcRight, glueSrcRight, conjTranspose_kronecker, conjTranspose_one, adjRight_eq_conj,
      adjRight_eq_conj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_kronecker, conjTranspose_one, h, Matrix.mul_assoc]

end Corner

end SymPlGH.Paper.Section15Steps
