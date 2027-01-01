module

public import SymPlGH.Paper.Section15BundlesWithProducts
public import SymPlGH.Paper.Section15StepsLiftsProductLaws

/-!
# Section 15.11, Lemma 15.67: the bundled product and unit form a code

For a bundle `X̲` whose object `X` carries a product `m : X ⊗ X → X` and a unit `u` that are a special dagger
Frobenius algebra, the bundled product `m̲ = m^♮ U^*` and the bundled unit `u̲ = u^♮(u_∅ 𝟙)` (Lemma 15.58) are a special
dagger Frobenius algebra on the whole bundle: the relations of `m` and `u` pass to `m̲` and `u̲`
(`liftedProduct_special`, `liftedProduct_assoc`, `liftedProduct_frobenius`, `liftedProduct_leftUnit`,
`liftedProduct_rightUnit`), the triple juxtaposition `X ⊗ (X ⊗ X)` supplying the projection onto the part where the
three pairs of labels are equal, and the lift of the unit vector of the unit object a lifted vector of `u`.

* `bundleProduct_specialDaggerFrobenius`, `bundleProduct_supportedUnital`: **the bundled product and unit are a
  special dagger Frobenius algebra** (Lemma 15.67).
* `BundleData.lift_exists_of_smul`: a nonzero multiple of a map of `𝔉₀` has a lift.
* `BundleWithProduct.ofLaws`, `BundleWithProduct.ofObjectLaws`: **a bundle with a product and a unit**, from the laws
  of the object, with given lifts or with the lifts of rule (L2).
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

/-- **The bundled product and unit are a special dagger Frobenius algebra** (Lemma 15.67): for a product `m` and a
unit `u` on the object of a bundle that are a special dagger Frobenius algebra, with the lifts `m^♮` and `u^♮` and the
identification `U` of rule (L2), the bundled product `m̲ = m^♮ U^*` and the bundled unit `u̲` are one on the bundle. -/
theorem bundleProduct_specialDaggerFrobenius
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} {ml : Matrix B.L (B.juxt B).L ℂ}
    (hml : IsLiftOf (B.juxt B).base B.base m ml)
    {u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    {fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ}
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base u fl)
    (laws : SpecialDaggerFrobeniusMatrix m u 1) :
    SpecialDaggerFrobeniusMatrix (bundleProductMap M xfer roots conj keep positive d hpc B U ml)
      (bundleUnitVec M xfer roots conj keep positive d hpc B fl) 1 := by
  obtain ⟨U₃, hU₃⟩ := BundleData.juxt_productLift M xfer roots conj keep positive d B (B.juxt B)
  have hv := liftedVector_of_lift hfl (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  have hw : (Matrix.of fun x (_ : Unit) =>
      (u *ᵥ ((unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ fun _ => 1)) x) = u := by
    ext x ⟨⟩
    haveI : Unique (stringWire d []) := inferInstanceAs (Unique Unit)
    simp only [unitBundle, unitRange, conjTranspose_one, Matrix.one_mulVec, Matrix.of_apply, Matrix.mulVec,
      dotProduct, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
    exact (Finset.sum_congr rfl fun i _ => by
      split_ifs with hi
      · rw [mul_one]
      · exact absurd (Finset.mem_univ i) hi).trans (Fintype.sum_unique (ι := stringWire d []) fun i => u x i)
  rw [← hw] at laws
  exact ⟨liftedProduct_leftUnit hU hml hpc hv laws.leftUnit, liftedProduct_rightUnit hU hml hpc hv laws.rightUnit,
    liftedProduct_assoc hU hml hpc hU₃ laws.assoc, liftedProduct_special hU hml hpc laws.special,
    liftedProduct_frobenius hU hml hpc laws.frobenius⟩

/-- **The bundled product and unit are a unital associative algebra on the whole bundle** (Lemma 15.67). -/
theorem bundleProduct_supportedUnital
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} {ml : Matrix B.L (B.juxt B).L ℂ}
    (hml : IsLiftOf (B.juxt B).base B.base m ml)
    {u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    {fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ}
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base u fl)
    (laws : SpecialDaggerFrobeniusMatrix m u 1) :
    SupportedUnitalProduct 1 (bundleProductMap M xfer roots conj keep positive d hpc B U ml)
      (bundleUnitVec M xfer roots conj keep positive d hpc B fl) := by
  have h := bundleProduct_specialDaggerFrobenius M xfer roots conj keep positive d hpc B hU hml hfl laws
  exact ⟨Matrix.one_mul _, by rw [Matrix.one_kronecker_one, Matrix.mul_one],
    by rw [Matrix.one_kronecker_one, Matrix.mul_one], Matrix.one_mul _, h.leftUnit, h.rightUnit, h.assoc⟩

/-- **A nonzero multiple of a map of `𝔉₀` has a lift** (rule (L2), lifts being linear). -/
theorem BundleData.lift_exists_of_smul
    {B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc} {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : ∃ c : ℂ, c ≠ 0 ∧ F0Map B.X B'.X (c • f)) :
    ∃ fl, IsLiftOf B.base B'.base f fl := by
  obtain ⟨c, hc, hF⟩ := hf
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  obtain ⟨g, hg, -⟩ := (Corner.bothSides_rule_L2 M xfer roots conj keep positive d hR hC hpc B.base B'.base).1 _ hF
  obtain ⟨hb, h1, h2⟩ := hg
  refine ⟨c⁻¹ • g, fun η => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, (hb η).1]
  · rw [Matrix.smul_mul, Matrix.mul_smul, (hb η).2]
  · rw [Matrix.kronecker_smul, Matrix.smul_mul, ← h1, Matrix.smul_kronecker, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  · rw [Matrix.smul_kronecker, Matrix.mul_smul, h2, Matrix.kronecker_smul, Matrix.smul_mul, smul_smul,
      inv_mul_cancel₀ hc, one_smul]

/-- **A bundle with a product and a unit, from the laws of the object** (Lemma 15.67): the product `m` and the unit
`u`, nonzero multiples of maps of `𝔉₀`, a special dagger Frobenius algebra, with their lifts and the identification
`U` of rule (L2). -/
def BundleWithProduct.ofLaws
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} (hm : ∃ c : ℂ, c ≠ 0 ∧ F0Map (B.juxt B).X B.X (c • m))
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
  hm := let ⟨c, hc, h⟩ := hm; ⟨c, hc, F0MapC.ofF0Map h⟩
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
def BundleWithProduct.ofObjectLaws
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc)
    {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} (hm : ∃ c : ℂ, c ≠ 0 ∧ F0Map (B.juxt B).X B.X (c • m))
    (self : m * B.X.cross B.X = m)
    {u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hu : ∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • u))
    (laws : SpecialDaggerFrobeniusMatrix m u 1) :
    BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc :=
  BundleWithProduct.ofLaws M xfer roots conj keep positive d hpc B
    (BundleData.juxt_productLift M xfer roots conj keep positive d B B).choose_spec hm
    (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc hm).choose_spec self hu
    (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc hu).choose_spec laws

end SymPlGH.Paper.Section15Steps
