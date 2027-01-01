module

public import SymPlGH.Paper.Section15StepsStringPassagesProofConcatActions

/-!
# Section 15.11, Lemma 15.38 (7g): the pieces of the gluing map

The gluing map `Θ_{S,S'}` of Lemma 15.38 (`gluing`) is built from the two concatenations `C` of the lists
(`glueConcat`), the cuts `P` of the three factors (`glueSourceCut`), the cut `R` of the string with the two
letters of the transfer wire inside (`glueR`), the cuts `F`, `G` at the two junctions after `S` and after
`S 𝒥` (`glueF`, `glueG`), and the contraction `d` of the two letters of `𝒥` against their neighbours
(`glueD`): `Θ = d R F G C`, with

* `C C^* = 1`, `C P = R F G C`, `C^* C = B₁₂ B₂₃` (the two products over the list algebra);
* `Q_{S S'} d = d R`.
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
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass

/-- The carrier of the string `S 𝒥` (the string `S` followed by the two letters `A A`). -/
abbrev glueCarrierXJ : (OF).Carrier (XX × JJ) :=
  ((shoreKindCharts M).strCarrier (S₀ ++ [b])).tensor (M.AL.tensor M.AL)

/-- The carrier of the string `S 𝒥 S'`. -/
abbrev glueCarrier : (OF).Carrier ((XX × JJ) × YY) :=
  (glueCarrierXJ M S₀ b).tensor ((shoreKindCharts M).strCarrier (b' :: S₁))

/-- **The two concatenations of the lists**, `C : (𝒩 ⊗ S) ⊗ (𝒩 ⊗ 𝒥) ⊗ (𝒩 ⊗ S') → 𝒩 ⊗ S 𝒥 S'`. -/
def glueConcat : Matrix (ListTup M k × ((XX × JJ) × YY)) (((ListTup M k × XX) × (ListTup M k × JJ)) × (ListTup M k × YY)) ℂ :=
  listConcat M k (glueCarrierXJ M S₀ b) (Y := YY) *
    (listConcat M k ((shoreKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) ⊗ₖ (1 : Matrix (ListTup M k × YY) (ListTup M k × YY) ℂ))

/-- **The cuts of the three factors**, `P = (l(p) r(p) ⊗ l(p) r(p)) ⊗ l(p) r(p)`. -/
def glueSourceCut : Matrix (((ListTup M k × XX) × (ListTup M k × JJ)) × (ListTup M k × YY)) (((ListTup M k × XX) × (ListTup M k × JJ)) × (ListTup M k × YY)) ℂ :=
  (returning (shoreKindCharts M) (listR k) pR (S₀ ++ [b]) ⊗ₖ transferProj M k r) ⊗ₖ
    returning (shoreKindCharts M) (listR k) pR (b' :: S₁)

/-- **The cut of the string `S 𝒥 S'` returning to the place**, `R = l(p) r(p)`. -/
def glueR : Matrix (ListTup M k × ((XX × JJ) × YY)) (ListTup M k × ((XX × JJ) × YY)) ℂ :=
  returnProj (OF) (listR k) (glueCarrier M S₀ b b' S₁) pR

/-- **The cut at the junction after `S`**: the right action of `p` on `𝒩 ⊗ S`, beside `𝒥 S'`. -/
def glueF : Matrix (ListTup M k × ((XX × JJ) × YY)) (ListTup M k × ((XX × JJ) × YY)) ℂ :=
  Matrix.of fun z w => adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])) pR (z.1, z.2.1.1)
    (w.1, w.2.1.1) * (if z.2.1.2 = w.2.1.2 then 1 else 0) * (if z.2.2 = w.2.2 then 1 else 0)

/-- **The cut at the junction after `S 𝒥`**: the right action of `p` on `𝒩 ⊗ S 𝒥`, beside `S'`. -/
def glueG : Matrix (ListTup M k × ((XX × JJ) × YY)) (ListTup M k × ((XX × JJ) × YY)) ℂ :=
  Matrix.of fun z w => adjRight (OF) (listR k) (glueCarrierXJ M S₀ b) pR (z.1, z.2.1) (w.1, w.2.1) *
    (if z.2.2 = w.2.2 then 1 else 0)

/-- **The contraction of the two letters of `𝒥`** against the last letter of `S` and the first of `S'`. -/
def glueD : Matrix (ListTup M k × strType q ((S₀ ++ [b]) ++ (b' :: S₁))) (ListTup M k × ((XX × JJ) × YY)) ℂ :=
  (1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ thetaContract (q := q) S₀ b b' S₁

/-- The product over the list algebra at the junction of `S` and `𝒥`. -/
def glueB12 : Matrix (((ListTup M k × XX) × (ListTup M k × JJ)) × (ListTup M k × YY)) (((ListTup M k × XX) × (ListTup M k × JJ)) × (ListTup M k × YY)) ℂ :=
  balanceWith (listR k) (adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])))
      (adjLeft (Y := JJ) (OF) (listR k)) ⊗ₖ (1 : Matrix (ListTup M k × YY) (ListTup M k × YY) ℂ)

/-- The product over the list algebra at the junction of `𝒥` and `S'`. -/
def glueB23 : Matrix (((ListTup M k × XX) × (ListTup M k × JJ)) × (ListTup M k × YY)) (((ListTup M k × XX) × (ListTup M k × JJ)) × (ListTup M k × YY)) ℂ :=
  ((1 : Matrix (ListTup M k × XX) (ListTup M k × XX) ℂ) ⊗ₖ balanceWith (listR k) (adjRight (OF) (listR k) (M.AL.tensor M.AL))
      (adjLeft (Y := YY) (OF) (listR k))).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)

/-- **(35a) as statements.** -/
def Glue35a : Prop :=
  glueConcat M k S₀ b b' S₁ * (glueConcat M k S₀ b b' S₁)ᴴ = 1 ∧
    glueConcat M k S₀ b b' S₁ * glueSourceCut M k r S₀ b b' S₁ =
      glueR M k r S₀ b b' S₁ * glueF M k r S₀ b b' S₁ * glueG M k r S₀ b b' S₁ * glueConcat M k S₀ b b' S₁ ∧
    (glueConcat M k S₀ b b' S₁)ᴴ * glueConcat M k S₀ b b' S₁ = glueB12 M k S₀ b b' S₁ * glueB23 M k S₀ b b' S₁ ∧
    returning (shoreKindCharts M) (listR k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) * glueD M k S₀ b b' S₁ =
      glueD M k S₀ b b' S₁ * glueR M k r S₀ b b' S₁ ∧
    gluing M k r S₀ b b' S₁ =
      glueD M k S₀ b b' S₁ * glueR M k r S₀ b b' S₁ * glueF M k r S₀ b b' S₁ * glueG M k r S₀ b b' S₁ *
        glueConcat M k S₀ b b' S₁

end Corner

end SymPlGH.Paper.Section15Steps
