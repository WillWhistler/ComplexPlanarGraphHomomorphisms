module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlue
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnConcat
/-!
# Section 15.11, Lemma 15.38 (7g) on the other side: the pieces of the gluing map

The two sides exchanged (Lemma 15.39): the gluing map `Θ_{S,S'}` of the mirror strings (`gluingC`) is built from the
two concatenations `C` of the lists `listL k` (`glueConcatColumn`), the cuts `P` of the three factors
(`glueSourceCutColumn`), the cut `R` of the string with the two letters of the transfer wire `𝒥' = (A' A')^p` inside
(`glueRColumn`), the cuts `F`, `G` at the two junctions after `S` and after `S 𝒥'` (`glueFColumn`, `glueGColumn`), and
the contraction `d` of the two letters of `𝒥'` against their neighbours (`glueDColumn`): `Θ = d R F G C`, with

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
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)
  (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "XX" => strType q (S₀ ++ [b])
local notation "YY" => strType q (b' :: S₁)
local notation "JJ" => Fin q × Fin q
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass

/-- The carrier of the string `S 𝒥` (the string `S` followed by the two letters `A A`). -/
abbrev glueCarrierXJColumn : (OF).Carrier (XX × JJ) :=
  ((mirrorKindCharts M).strCarrier (S₀ ++ [b])).tensor (M.AR.tensor M.AR)

/-- The carrier of the string `S 𝒥 S'`. -/
abbrev glueCarrierColumn : (OF).Carrier ((XX × JJ) × YY) :=
  (glueCarrierXJColumn M S₀ b).tensor ((mirrorKindCharts M).strCarrier (b' :: S₁))

/-- **The two concatenations of the lists**, `C : (𝒩 ⊗ S) ⊗ (𝒩 ⊗ 𝒥) ⊗ (𝒩 ⊗ S') → 𝒩 ⊗ S 𝒥 S'`. -/
def glueConcatColumn : Matrix (ListTupC M k × ((XX × JJ) × YY)) (((ListTupC M k × XX) × (ListTupC M k × JJ)) × (ListTupC M k × YY)) ℂ :=
  listConcatC M k (glueCarrierXJColumn M S₀ b) (Y := YY) *
    (listConcatC M k ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) ⊗ₖ (1 : Matrix (ListTupC M k × YY) (ListTupC M k × YY) ℂ))

/-- **The cuts of the three factors**, `P = (l(p) r(p) ⊗ l(p) r(p)) ⊗ l(p) r(p)`. -/
def glueSourceCutColumn : Matrix (((ListTupC M k × XX) × (ListTupC M k × JJ)) × (ListTupC M k × YY)) (((ListTupC M k × XX) × (ListTupC M k × JJ)) × (ListTupC M k × YY)) ℂ :=
  (returning (mirrorKindCharts M) (listL k) pR (S₀ ++ [b]) ⊗ₖ transferProjC M k r) ⊗ₖ
    returning (mirrorKindCharts M) (listL k) pR (b' :: S₁)

/-- **The cut of the string `S 𝒥 S'` returning to the place**, `R = l(p) r(p)`. -/
def glueRColumn : Matrix (ListTupC M k × ((XX × JJ) × YY)) (ListTupC M k × ((XX × JJ) × YY)) ℂ :=
  returnProj (OF) (listL k) (glueCarrierColumn M S₀ b b' S₁) pR

/-- **The cut at the junction after `S`**: the right action of `p` on `𝒩 ⊗ S`, beside `𝒥 S'`. -/
def glueFColumn : Matrix (ListTupC M k × ((XX × JJ) × YY)) (ListTupC M k × ((XX × JJ) × YY)) ℂ :=
  Matrix.of fun z w => adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) pR (z.1, z.2.1.1)
    (w.1, w.2.1.1) * (if z.2.1.2 = w.2.1.2 then 1 else 0) * (if z.2.2 = w.2.2 then 1 else 0)

/-- **The cut at the junction after `S 𝒥`**: the right action of `p` on `𝒩 ⊗ S 𝒥`, beside `S'`. -/
def glueGColumn : Matrix (ListTupC M k × ((XX × JJ) × YY)) (ListTupC M k × ((XX × JJ) × YY)) ℂ :=
  Matrix.of fun z w => adjRight (OF) (listL k) (glueCarrierXJColumn M S₀ b) pR (z.1, z.2.1) (w.1, w.2.1) *
    (if z.2.2 = w.2.2 then 1 else 0)

/-- **The contraction of the two letters of `𝒥`** against the last letter of `S` and the first of `S'`. -/
def glueDColumn : Matrix (ListTupC M k × strType q ((S₀ ++ [b]) ++ (b' :: S₁))) (ListTupC M k × ((XX × JJ) × YY)) ℂ :=
  (1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ thetaContract (q := q) S₀ b b' S₁

/-- The product over the list algebra at the junction of `S` and `𝒥`. -/
def glueB12Column : Matrix (((ListTupC M k × XX) × (ListTupC M k × JJ)) × (ListTupC M k × YY)) (((ListTupC M k × XX) × (ListTupC M k × JJ)) × (ListTupC M k × YY)) ℂ :=
  balanceWith (listL k) (adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])))
      (adjLeft (Y := JJ) (OF) (listL k)) ⊗ₖ (1 : Matrix (ListTupC M k × YY) (ListTupC M k × YY) ℂ)

/-- The product over the list algebra at the junction of `𝒥` and `S'`. -/
def glueB23Column : Matrix (((ListTupC M k × XX) × (ListTupC M k × JJ)) × (ListTupC M k × YY)) (((ListTupC M k × XX) × (ListTupC M k × JJ)) × (ListTupC M k × YY)) ℂ :=
  ((1 : Matrix (ListTupC M k × XX) (ListTupC M k × XX) ℂ) ⊗ₖ balanceWith (listL k) (adjRight (OF) (listL k) (M.AR.tensor M.AR))
      (adjLeft (Y := YY) (OF) (listL k))).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)

/-- **(35a) as statements.** -/
def Glue35aColumn : Prop :=
  glueConcatColumn M k S₀ b b' S₁ * (glueConcatColumn M k S₀ b b' S₁)ᴴ = 1 ∧
    glueConcatColumn M k S₀ b b' S₁ * glueSourceCutColumn M k r S₀ b b' S₁ =
      glueRColumn M k r S₀ b b' S₁ * glueFColumn M k r S₀ b b' S₁ * glueGColumn M k r S₀ b b' S₁ * glueConcatColumn M k S₀ b b' S₁ ∧
    (glueConcatColumn M k S₀ b b' S₁)ᴴ * glueConcatColumn M k S₀ b b' S₁ = glueB12Column M k S₀ b b' S₁ * glueB23Column M k S₀ b b' S₁ ∧
    returning (mirrorKindCharts M) (listL k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) * glueDColumn M k S₀ b b' S₁ =
      glueDColumn M k S₀ b b' S₁ * glueRColumn M k r S₀ b b' S₁ ∧
    gluingC M k r S₀ b b' S₁ =
      glueDColumn M k S₀ b b' S₁ * glueRColumn M k r S₀ b b' S₁ * glueFColumn M k r S₀ b b' S₁ * glueGColumn M k r S₀ b b' S₁ *
        glueConcatColumn M k S₀ b b' S₁

end Corner

end SymPlGH.Paper.Section15Steps
