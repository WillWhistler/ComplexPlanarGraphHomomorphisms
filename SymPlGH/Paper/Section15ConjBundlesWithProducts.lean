module

public import SymPlGH.Paper.Section15BundlesWithProductsLaws
public import SymPlGH.Paper.Section15ConjLiftsConcrete
public import SymPlGH.Paper.Section15ConjPairsProductF0

/-!
# Lemmas 15.66 and 15.67: bundles with a product of `𝔉₀` with the conjugate passages, and `J′`

The product of the second structure of piece labels `J′` (Lemma 15.66) is a map of `𝔉₀` with the conjugate passages
`ū` adjoined (`F0MapC`); rule (L2) holds for these maps, so the construction of a bundle with a product and a unit
(Lemma 15.67) goes through with `F0MapC` in place of `F0Map`.

* `BundleWithProductC`: a bundle with a product and a unit, nonzero multiples of maps of `F0MapC`;
  `BundleWithProduct.toC`: every bundle with a product is one;
* `BundleData.lift_exists_of_smulC`: a nonzero multiple of a map of `F0MapC` has a lift (rule (L2));
* `BundleWithProduct.ofLawsC`, `BundleWithProduct.ofObjectLawsC`: from the laws of the object, the product a nonzero
  multiple of a map of `F0MapC` and the unit one of a map of `𝔉₀`;
* `conjPairsWithProduct`: **`J′` as a bundle with a product**, the member `J′` of the family of Lemma 15.67(a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

variable {M xfer roots conj keep positive d} in
/-- **A bundle with a product and a unit** (Lemma 15.67): a bundle `X̲` whose object carries a product `m` and a unit
`u`, nonzero multiples of maps of `𝔉₀` with the conjugate passages (Lemma 15.66), the product unchanged when
preceded by the passage of the object through itself, with their lifts, the identification `U` of rule (L2) for
`X ⊗ X`, and the laws of a special dagger
Frobenius algebra of the bundled product `m̲ = m^♮ U^*` and unit `u̲` on the whole bundle. -/
structure BundleWithProductC (hpc : IsPlace M bundleSort pc) where
  B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc
  U : Matrix (B.L × B.L) (B.juxt B).L ℂ
  hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U
  m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ
  hm : ∃ c : ℂ, c ≠ 0 ∧ F0MapC (B.juxt B).X B.X (c • m)
  ml : Matrix B.L (B.juxt B).L ℂ
  hml : IsLiftOf (B.juxt B).base B.base m ml
  self : m * B.X.cross B.X = m
  u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ
  hu : ∃ c : ℂ, c ≠ 0 ∧ F0MapC (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • u)
  fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ
  hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base u fl
  supp : SupportedUnitalProduct 1 (bundleProductMap M xfer roots conj keep positive d hpc B U ml)
    (bundleUnitVec M xfer roots conj keep positive d hpc B fl)
  frob : SpecialDaggerFrobeniusMatrix (bundleProductMap M xfer roots conj keep positive d hpc B U ml)
    (bundleUnitVec M xfer roots conj keep positive d hpc B fl) 1

end SymPlGH.Paper.Section15Steps

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

variable {M xfer roots conj keep positive d hpc} in
/-- **A bundle with a product of `𝔉₀` is one with a product of `𝔉₀` with the conjugate passages.** -/
def BundleWithProduct.toC (W : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj)
    (keep := keep) (positive := positive) (d := d) hpc) :
    BundleWithProductC (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc where
  B := W.B
  U := W.U
  hU := W.hU
  m := W.m
  hm := W.hm
  ml := W.ml
  hml := W.hml
  self := W.self
  u := W.u
  hu := let ⟨c, hc, h⟩ := W.hu; ⟨c, hc, F0MapC.ofF0Map h⟩
  fl := W.fl
  hfl := W.hfl
  supp := W.supp
  frob := W.frob

/-- **A nonzero multiple of a map of `𝔉₀` with the conjugate passages has a lift** (rule (L2), lifts being linear). -/
theorem BundleData.lift_exists_of_smulC
    {B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc} {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : ∃ c : ℂ, c ≠ 0 ∧ F0MapC B.X B'.X (c • f)) :
    ∃ fl, IsLiftOf B.base B'.base f fl := by
  obtain ⟨c, hc, hF⟩ := hf
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  obtain ⟨g, hg, -⟩ := (Corner.bothSides_rule_L2C M xfer roots conj keep positive d hR hC hpc B.base B'.base).1 _ hF
  obtain ⟨hb, h1, h2⟩ := hg
  refine ⟨c⁻¹ • g, fun η => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, (hb η).1]
  · rw [Matrix.smul_mul, Matrix.mul_smul, (hb η).2]
  · rw [Matrix.kronecker_smul, Matrix.smul_mul, ← h1, Matrix.smul_kronecker, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  · rw [Matrix.smul_kronecker, Matrix.mul_smul, h2, Matrix.kronecker_smul, Matrix.smul_mul, smul_smul,
      inv_mul_cancel₀ hc, one_smul]

/-- **A bundle with a product and a unit, from the laws of the object** (Lemma 15.67): the product `m`, a nonzero
multiple of a map of `𝔉₀` with the conjugate passages, and the unit `u`, a nonzero multiple of a map of `𝔉₀`, a
special dagger Frobenius algebra, with their lifts and the identification `U` of rule (L2). -/
def BundleWithProduct.ofLawsC
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} (hm : ∃ c : ℂ, c ≠ 0 ∧ F0MapC (B.juxt B).X B.X (c • m))
    {ml : Matrix B.L (B.juxt B).L ℂ} (hml : IsLiftOf (B.juxt B).base B.base m ml) (self : m * B.X.cross B.X = m)
    {u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hu : ∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • u))
    {fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ}
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base u fl)
    (laws : SpecialDaggerFrobeniusMatrix m u 1) :
    BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc where
  B := B
  U := U
  hU := hU
  m := m
  hm := hm
  ml := ml
  hml := hml
  self := self
  u := u
  hu := hu
  fl := fl
  hfl := hfl
  supp := bundleProduct_supportedUnital M xfer roots conj keep positive d hpc B hU hml hfl laws
  frob := bundleProduct_specialDaggerFrobenius M xfer roots conj keep positive d hpc B hU hml hfl laws

/-- **A bundle with a product and a unit, from the laws of the object alone** (Lemma 15.67): the lifts of `m` and `u`
and the identification `U` are those of rule (L2). -/
def BundleWithProduct.ofObjectLawsC
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc)
    {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} (hm : ∃ c : ℂ, c ≠ 0 ∧ F0MapC (B.juxt B).X B.X (c • m))
    (self : m * B.X.cross B.X = m)
    {u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hu : ∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • u))
    (laws : SpecialDaggerFrobeniusMatrix m u 1) :
    BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc :=
  BundleWithProduct.ofLawsC M xfer roots conj keep positive d hpc B
    (BundleData.juxt_productLift M xfer roots conj keep positive d B B).choose_spec hm
    (BundleData.lift_exists_of_smulC M xfer roots conj keep positive d hpc hm).choose_spec self hu
    (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc hu).choose_spec laws

/-- **The second structure of piece labels `J′` as a bundle with a product** (Lemma 15.66): the conjugate `J′ = J̄` with
the product `m′ = conj(m_J)`, a nonzero multiple of a map of `𝔉₀` with the conjugate passages, and the unit
`u′ = conj(u_J)`, a nonzero multiple of a map of `𝔉₀`. -/
def conjPairsWithProduct :
    BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc :=
  BundleWithProduct.ofObjectLawsC M xfer roots conj keep positive d hpc
    (conjPairsBundle M xfer roots conj keep positive d hpc)
    (conjPairsBundle_mul_F0C M xfer roots conj keep positive d hpc)
    (conjPairsBundle_self M xfer roots conj keep positive d hpc)
    (conjPairsBundle_unit_F0 M xfer roots conj keep positive d hpc)
    (conjPairsBundle_laws M xfer roots conj keep positive d hpc)

end SymPlGH.Paper.Section15Steps
