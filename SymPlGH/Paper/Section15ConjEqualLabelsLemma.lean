module

public import SymPlGH.Paper.Section15StepsBundlesEqualLabelsLemma
public import SymPlGH.Paper.Section15ConjBundlesNatural
public import SymPlGH.Paper.Section15ConjBundlesProductsRealisable

/-!
# Lemma 15.58 ((11c) Equal labels, and products) for the maps of `𝔉₀` with the conjugate passages

The statements of Lemma 15.58 that concern a product or a unit of `𝔉₀` hold for nonzero multiples of maps of `F0MapC`
(the conjugate passages `ū` adjoined, Lemma 15.66): the proofs use of such a map only that its lift is realisable, that
it has the lifts of rule (L2) and that it commutes with the passages of the objects of grade zero.

* `bundlePass_productMapC`, `bundleCodePass_productMapC`: (15.abstractpass) for a bundled product;
* `bundleProduct_unit_homC`: the map `α ↦ α · u̲` is a homomorphism;
* `bundleTau_natural_smulC`, `bundleUnit_passes_smulC`, `bundleUnitVec_codePassC`: the passages for nonzero multiples
  of maps of `F0MapC`;
* `Corner.equalLabels_lemmaC`: **Lemma 15.58** with `F0MapC`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15 (tupCarrier)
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

section Hom

variable {F : CodeFamily Bool} (hM : MixedLiteral F) {L : Type} [Fintype L] [DecidableEq L]

end Hom

/-- **(15.abstractpass) for a bundled map out of `X ⊗ Y` and the legs**: `R̲_{X',T} (m̲ ⊗ 1) = (1 ⊗ m̲)(R̲_{X,T} ⊗ 1)(1 ⊗ R̲_{Y,T})`,
`m̲ = m^♮ U^*`. -/
theorem bundlePass_productMapC (lxfer : LocalToFine D period M.X hl hr)
    (B B' B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {U : Matrix (B.L × B'.L) (B.juxt B').L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U)
    {f : Matrix B₁.X.Xo (B.juxt B').X.Xo ℂ} (hf : F0MapC (B.juxt B').X B₁.X f) (fl : Matrix B₁.L (B.juxt B').L ℂ)
    (hfl : IsLiftOf (B.juxt B').base B₁.base f fl) (T : List Bool) :
    bundlePassB M xfer roots conj keep positive d B₁ T * ((fl * Uᴴ) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ (fl * Uᴴ)) *
        successivePass (bundlePassB M xfer roots conj keep positive d B T)
          (bundlePassB M xfer roots conj keep positive d B' T) := by
  have hBL := bundles_lemmaC M xfer roots conj keep positive d hpc lxfer
  have hM := shoreFamily_mixedLiteral (M := M)
  exact productMap_pass hU.1 (bundlePassB_juxt M xfer roots conj keep positive d B B' hU T)
    (bundlePass_unitary hM (B.juxt B').base T).2
    (successivePass_adj_mul (bundlePass_unitary hM B.base T).1 (bundlePass_unitary hM B'.base T).1)
    _ fl ((hBL.1 (B.juxt B')).1.2.2.2.2 B₁.X B₁.base f fl hf hfl T)

/-- **The map `a = u^♮ : 𝒪 → X̲` is a homomorphism for the entrywise product of `𝒪` and for `m̲`** (Lemma 15.58): for a
product `m : X ⊗ X → X` with unit `u` (the unit laws `m (u ⊗ 1) = 1 = m (1 ⊗ u)` through the juxtapositions with the unit
object), `m̲ (a(α) ⊗ a(β)) = a(α β)`, `m̲ = m^♮ U^*`, `a = f̲ u_∅`. -/
theorem bundleProduct_unit_homC (lxfer : LocalToFine D period M.X hl hr)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} (hm : ∃ c : ℂ, c ≠ 0 ∧ F0MapC (B.juxt B).X B.X (c • m))
    (ml : Matrix B.L (B.juxt B).L ℂ) (hml : IsLiftOf (B.juxt B).base B.base m ml)
    {u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hu : ∃ c : ℂ, c ≠ 0 ∧ F0MapC (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • u))
    (fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ)
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base u fl)
    (hleft : m * (u ⊗ₖ (1 : Matrix B.X.Xo B.X.Xo ℂ)) =
      Matrix.of fun (x : B.X.Xo) (p : (unitBundle M xfer roots conj keep positive d hpc).X.Xo × B.X.Xo) =>
        if p.2 = x then (1 : ℂ) else 0)
    (hright : m * ((1 : Matrix B.X.Xo B.X.Xo ℂ) ⊗ₖ u) =
      Matrix.of fun (x : B.X.Xo) (p : B.X.Xo × (unitBundle M xfer roots conj keep positive d hpc).X.Xo) =>
        if p.1 = x then (1 : ℂ) else 0)
    (α β : (shoreFamily M).Tup bundleSort → ℂ) :
    (ml * Uᴴ) *ᵥ (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.1 *
        ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ β) p.2) =
      (fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun g => α g * β g := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hu0 := (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  have hul := liftedVector_of_lift hfl hu0
  set v0 := (unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ fun _ => (1 : ℂ) with hv0
  set v := u *ᵥ v0 with hv
  have : Subsingleton (unitBundle M xfer roots conj keep positive d hpc).X.Xo :=
    inferInstanceAs (Subsingleton Unit)
  have hv0' : v0 = fun _ => 1 := unitRange_incl_ones M xfer roots conj keep positive d hpc
  have hf1 : m *ᵥ (fun p : B.X.Xo × B.X.Xo => v p.1 * v p.2) = v := by
    have e : (fun p : B.X.Xo × B.X.Xo => v p.1 * v p.2) =
        (u ⊗ₖ (1 : Matrix B.X.Xo B.X.Xo ℂ)) *ᵥ fun p => v0 p.1 * v p.2 := by
      rw [kron_mulVec_prod, Matrix.one_mulVec]
    rw [e, Matrix.mulVec_mulVec, hleft, hv0']
    funext x
    have e0 : (unitBundle M xfer roots conj keep positive d hpc).X.Xo := ()
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, one_mul, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_eq_single e0 (fun b _ hb => absurd (Subsingleton.elim b e0) hb) (by simp)]
  have hj1 : (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ)ᴴ *ᵥ (fun p : B.X.Xo × B.X.Xo => v p.1 * v p.2) =
      fun p => v p.1 * v p.2 := by
    rw [conjTranspose_one, Matrix.one_mulVec]
  have h2 := liftedProduct_unit_vec hpc B.base (B.juxt B).base 1 U m ml hU hml v _ hf1 hj1 _ hul
  have hπ : ml * Uᴴ * bundleEqualBal M xfer roots conj keep positive d B B = ml * Uᴴ := by
    exact mul_adj_mul_range ml U _ hU.1 hU.2.1
  refine unitMap_hom_of_unitPair hM B.base.Λ.bim.isRightActionOf B.base.Λ.bim.isLeftActionOf (ml * Uᴴ) _ hπ
    hul.1 ?_ α β
  unfold unitPair at h2
  rw [← Matrix.mul_assoc] at h2
  exact h2

section Tau

variable {hpc}

end Tau

/-- **The lift of a nonzero multiple of a map of `𝔉₀` commutes with the passages of a coarse label wire**:
`τ_b(X₁) (1 ⊗ f̲) = (f̲ ⊗ 1) τ_b(X)` when `c f` is a map of `𝔉₀` for some `c ≠ 0`. -/
theorem bundleTau_natural_smulC {B B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc} {f : Matrix B₁.X.Xo B.X.Xo ℂ}
    (hf : ∃ c : ℂ, c ≠ 0 ∧ F0MapC B.X B₁.X (c • f)) (fl : Matrix B₁.L B.L ℂ) (hfl : IsLiftOf B.base B₁.base f fl)
    (b : Bool) :
    bundleTau M xfer roots conj keep positive d hpc B₁.X B₁.i b *
        ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ fl) =
      (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) *
        bundleTau M xfer roots conj keep positive d hpc B.X B.i b := by
  obtain ⟨c, hc, hcf⟩ := hf
  have k := bundleTau_naturalC M xfer roots conj keep positive d hpc B.X B₁.X B.i B.hi B.hii B₁.i B₁.hi B₁.hii hcf
    (c • fl) (hfl.smul' M c) b
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul] at k
  exact smul_right_injective _ hc k

/-- **(15.abstractpass) for the bundled product and the passage of the bundle through a coarse label wire**:
for `c_b = τ_b^*`, `c_b (m̲ ⊗ 1) = (1 ⊗ m̲)(c_b ⊗ 1)(1 ⊗ c_b)`, `m̲ = m^♮ U^*`. -/
theorem bundleCodePass_productMapC
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} (hm : ∃ c : ℂ, c ≠ 0 ∧ F0MapC (B.juxt B).X B.X (c • m))
    (ml : Matrix B.L (B.juxt B).L ℂ) (hml : IsLiftOf (B.juxt B).base B.base m ml) (b : Bool) :
    bundleCodePass M xfer roots conj keep positive d hpc B b *
        ((ml * Uᴴ) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ (ml * Uᴴ)) *
        successivePass (bundleCodePass M xfer roots conj keep positive d hpc B b)
          (bundleCodePass M xfer roots conj keep positive d hpc B b) := by
  have hτ := fun (Bx : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) =>
    longer_tau_unitary M xfer roots conj keep positive d bundleSort ![b]
      ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc Bx.X
      (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort ![b] hpc Bx.X) Bx.i Bx.hi Bx.hii
  have hn := bundleTau_natural_smulC M xfer roots conj keep positive d hpc hm ml hml b
  set τB := bundleTau M xfer roots conj keep positive d hpc B.X B.i b with hτB
  set τJ := bundleTau M xfer roots conj keep positive d hpc (B.juxt B).X (B.juxt B).i b with hτJ
  have hB : τB * τBᴴ = 1 ∧ τBᴴ * τB = 1 := hτ B
  have hJ : τJ * τJᴴ = 1 ∧ τJᴴ * τJ = 1 := hτ (B.juxt B)
  have hm' : τBᴴ * (ml ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ ml) * τJᴴ := by
    calc τBᴴ * (ml ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ))
        = τBᴴ * ((ml ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) * τJ * τJᴴ) := by
          rw [Matrix.mul_assoc _ τJ, hJ.1, Matrix.mul_one]
      _ = τBᴴ * τB * ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ ml) * τJᴴ := by
          rw [← hn]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hB.2, Matrix.one_mul]
  have hj : CommutesPass τJ (successiveCarrierPassage τB τB) U :=
    bundleLongTau_juxt M xfer roots conj keep positive d B B hU (Pt := 0) ![b]
  have hS := successiveCarrierPassage_unitary τB τB hB.2 hB.1 hB.2 hB.1
  have hZ : ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ U) * τJᴴ =
      successivePass τBᴴ τBᴴ * (U ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) := by
    rw [successivePass_eq_cable, ← successiveCarrierPassage_adjoint]
    exact commutesPass_adj_of_unitary _ _ U hj hJ.1 hS.1
  have hP : τJᴴ * τJᴴᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hJ.2
  have hPp := successivePass_adj_mul (cX := τBᴴ) (cY := τBᴴ) (by rw [Matrix.conjTranspose_conjTranspose]; exact hB.1)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact hB.1)
  exact productMap_pass hU.1 hZ hP hPp _ ml hm'

/-- **The bundled unit passes a coarse label wire** (15.abstractpass): for `c_b = τ_b^*`, `c_b (u̲ ⊗ y) = y ⊗ u̲`,
`u̲ = a(𝟙)`, `a = f̲ u_∅`. -/
theorem bundleUnitVec_codePassC (lxfer : LocalToFine D period M.X hl hr)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hu : ∃ c : ℂ, c ≠ 0 ∧ F0MapC (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • u))
    (fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ)
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base u fl) (b : Bool)
    (y : (shoreFamily M).Tup ![b] → ℂ) :
    bundleCodePass M xfer roots conj keep positive d hpc B b *ᵥ
        (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) p.1 * y p.2) =
      fun p => y p.1 * ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) p.2 := by
  set u0 := unitBundleLift M xfer roots conj keep positive d hpc with hu0
  set τB := bundleTau M xfer roots conj keep positive d hpc B.X B.i b with hτB
  have hB : τB * τBᴴ = 1 ∧ τBᴴ * τB = 1 :=
    longer_tau_unitary M xfer roots conj keep positive d bundleSort ![b]
      ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc B.X
      (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort ![b] hpc B.X) B.i B.hi B.hii
  have hn := bundleTau_natural_smulC M xfer roots conj keep positive d hpc hu fl hfl b
  have h0 : bundleTau M xfer roots conj keep positive d hpc (unitBundle M xfer roots conj keep positive d hpc).X
      (unitBundle M xfer roots conj keep positive d hpc).i b *
      ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ u0) =
      (u0 ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) *
        (shoreFamily M).framePassage (tupCarrier (shoreFamily M) bundleSort) ![b] := by
    have hτ := bundleTau_eq_framePassage M xfer roots conj keep positive d
      (unitBundle M xfer roots conj keep positive d hpc) (Pt := 0) ![b]
    exact (congrArg (fun Zm => Zm * ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ u0))
      hτ).trans (framePassage_natural_of_hom (unitLift_hom M xfer roots conj keep positive d hpc lxfer) ![b]).symm
  have ha : τB * ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ (fl * u0)) =
      ((fl * u0) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) *
        (shoreFamily M).framePassage (tupCarrier (shoreFamily M) bundleSort) ![b] := by
    rw [show ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ (fl * u0)) =
        ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ fl) *
          ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ u0) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, hn, Matrix.mul_assoc, h0, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hv : τB *ᵥ (fun p => y p.1 * ((fl * u0) *ᵥ fun _ => (1 : ℂ)) p.2) =
      fun p => ((fl * u0) *ᵥ fun _ => (1 : ℂ)) p.1 * y p.2 := by
    have e1 : (fun p : (shoreFamily M).Tup ![b] × B.L => y p.1 * ((fl * u0) *ᵥ fun _ => (1 : ℂ)) p.2) =
        ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ (fl * u0)) *ᵥ
          fun p => y p.1 * (fun _ => (1 : ℂ)) p.2 := by
      have k := kron_mulVec_prod (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) (fl * u0) y
        (fun _ => (1 : ℂ))
      rw [Matrix.one_mulVec] at k
      exact k.symm
    have e2 := framePassage_tupCarrier_ones_vec (shoreFamily M) bundleSort ![b] y
    rw [e1, Matrix.mulVec_mulVec, ha, ← Matrix.mulVec_mulVec]
    rw [show (fun p : (shoreFamily M).Tup ![b] × (shoreFamily M).Tup bundleSort => y p.1 * (fun _ => (1 : ℂ)) p.2) =
      fun p => y p.1 * 1 from rfl, e2, show (fun p : (shoreFamily M).Tup bundleSort × (shoreFamily M).Tup ![b] =>
        1 * y p.2) = fun p => (fun _ => (1 : ℂ)) p.1 * y p.2 from rfl]
    have k := kron_mulVec_prod (fl * u0) (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)
      (fun _ => (1 : ℂ)) y
    rw [Matrix.one_mulVec] at k
    exact k
  show τBᴴ *ᵥ _ = _
  rw [← hv, Matrix.mulVec_mulVec, hB.2, Matrix.one_mulVec]

/-- **The bundled unit passes the legs and the bundles, for a nonzero multiple of a map of `𝔉₀`** (Lemma 15.58):
the statements of `bundleUnit_passesC` when `c u` is a map of `𝔉₀` for some `c ≠ 0`. -/
theorem bundleUnit_passes_smulC (lxfer : LocalToFine D period M.X hl hr)
    (B Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {f : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hf : ∃ c : ℂ, c ≠ 0 ∧ F0MapC (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • f))
    (fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ)
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base f fl) :
    (∀ (T : List Bool) (α : (shoreFamily M).Tup bundleSort → ℂ) (t : strType q T → ℂ),
      bundlePassB M xfer roots conj keep positive d B T *ᵥ
          (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.1 * t p.2) =
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ (fl * unitBundleLift M xfer roots conj keep positive d hpc)) *ᵥ
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort *ᵥ fun p => α p.1 * t p.2)) ∧
    (∀ (T : List Bool) (t : strType q T → ℂ),
      bundlePassB M xfer roots conj keep positive d B T *ᵥ
          (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) p.1 * t p.2) =
        fun p => t p.1 * ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) p.2) ∧
    ∀ y : Z.L → ℂ,
      bundleCross M xfer roots conj keep positive d B Z *ᵥ
          (fun q => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) q.1 * y q.2) =
        fun q => y q.1 * ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) q.2 := by
  obtain ⟨c, hc, hcf⟩ := hf
  obtain ⟨k1, k2, k3⟩ := bundleUnit_passesC M xfer roots conj keep positive d hpc lxfer B Z hcf (c • fl) (hfl.smul' M c)
  refine ⟨fun T α t => ?_, fun T t => ?_, fun y => ?_⟩
  · have k := k1 T α t
    simp only [Matrix.smul_mul, Matrix.smul_mulVec, pairVec_smul_left, Matrix.mulVec_smul,
      Matrix.kronecker_smul] at k
    exact smul_right_injective _ hc k
  · have k := k2 T t
    simp only [Matrix.smul_mul, Matrix.smul_mulVec, pairVec_smul_left, pairVec_smul_right,
      Matrix.mulVec_smul] at k
    exact smul_right_injective _ hc k
  · have k := k3 y
    simp only [Matrix.smul_mul, Matrix.smul_mulVec, pairVec_smul_left, pairVec_smul_right,
      Matrix.mulVec_smul] at k
    exact smul_right_injective _ hc k

section Actions

variable {F : CodeFamily Bool} {L L₂ : Type} [Fintype L] [DecidableEq L] [Fintype L₂] [DecidableEq L₂]

end Actions

namespace Corner

/-- **Lemma 15.58 ((11c) Equal labels, and products).** For bundles `X̲`, `Y̲` (the lifts over `𝒪` of objects of grade
zero at the place of `𝒪`):
(i) the part of `X̲ ⊗ Y̲` on which the two pairs of labels are equal, cut by `Δ` in the product of the two lifts over
`𝒪 ⊗ 𝒪'`, is the product `X^♮ ⊗_𝒪 Y^♮` of the two lifts at one place, the range of `π_=`;
(ii) there `R̲_{X,Y}` is the passage `c_{X,Y}` of the two lifts at one place, `R̲_{X,Y} π_= = π'_= R̲_{X,Y} = c_{X,Y}`;
(iii) at one place `c_{X,Y}` is the lift of the passage of `X` through `Y` of Step 9;
(iv) for a product `m : X ⊗ X → X` in `𝔉₀` (a nonzero multiple of a map composed of the named maps) with lift `m^♮`,
the bundled product `m̲ = m^♮ U^*` (`U U^* = π_=`) is realisable, read through the realisations (for every `c` with
`c m` composed of the named maps, `c m̲` is realisable; at `c = 1` this is `m̲` itself); it has the passage equations
(15.abstractpass) `c (m̲ ⊗ 1) = (1 ⊗ m̲)(c ⊗ 1)(1 ⊗ c)` for every passage `c` of the bundle through another bundle,
through a string of legs and through a coarse label wire (`c_b = τ_b^*`); and `m̲ R̲_{X,X} = m̲` when `m` is unchanged
by the passage of `X` through itself;
(v) for a unit `u` in `𝔉₀` from the unit object with lift `f̲`, `a = f̲ u_∅ : 𝒪 → X̲` and the unit `u̲ = a(𝟙)` are
realisable (for every `c` with `c u` composed of the named maps, the same with `c f̲`); `a` commutes with the passages of
the legs, `R̲_{X,T} (a(α) ⊗ t) = (1 ⊗ a)(c_T (α ⊗ t))`, and `u̲` passes the legs, the bundles and the coarse label wires,
`c (u̲ ⊗ y) = y ⊗ u̲`;
(vi) for a product `m` with the unit `u` (the unit laws `m (u ⊗ 1) = 1 = m (1 ⊗ u)` through the juxtapositions with the
unit object), `α ↦ α · u̲ = a(α)` is a homomorphism for the entrywise product of `𝒪` and for `m̲`,
`m̲ (a(α) ⊗ a(β)) = a(α β)`, carrying the unit `𝟙` to the unit `u̲`, and the two actions of `α` on the bundle are the
multiplications by `α · u̲` from the left and from the right, `m̲ (a(α) ⊗ x) = α · x` and `m̲ (x ⊗ a(α)) = x · α`. -/
theorem equalLabels_lemmaC (lxfer : LocalToFine D period M.X hl hr) :
    (∀ B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
        (d := d) hpc,
      (bundlePairIso M xfer roots conj keep positive d B B')ᴴ * bundleEqualCut M xfer roots conj keep positive d B B' *
          bundlePairIso M xfer roots conj keep positive d B B' =
        balanceWith bundleSort B.base.Λ.bim.r B'.base.Λ.bim.l) ∧
    (∀ B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
        (d := d) hpc,
      bundleCross M xfer roots conj keep positive d B B' * bundleEqualBal M xfer roots conj keep positive d B B' =
          bundleOneCross M xfer roots conj keep positive d B B' ∧
        bundleEqualBal M xfer roots conj keep positive d B' B * bundleCross M xfer roots conj keep positive d B B' =
          bundleOneCross M xfer roots conj keep positive d B B') ∧
    (∀ (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
        (d := d) hpc) (U : Matrix (B.L × B'.L) (B.juxt B').L ℂ) (V : Matrix (B'.L × B.L) (B'.juxt B).L ℂ),
      IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U →
      IsProductLift B'.base B.base (B'.juxt B).base (1 : Matrix (B'.X.Xo × B.X.Xo) (B'.X.Xo × B.X.Xo) ℂ) V →
      IsLiftOf (B.juxt B').base (B'.juxt B).base
        ((1 : Matrix (B'.X.Xo × B.X.Xo) (B'.X.Xo × B.X.Xo) ℂ)ᴴ * B.X.cross B'.X *
          (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ))
        (Vᴴ * bundleOneCross M xfer roots conj keep positive d B B' * U)) ∧
    (∀ (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
        (d := d) hpc) (U : Matrix (B.L × B.L) (B.juxt B).L ℂ),
      IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U →
      ∀ {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ}, (∃ c : ℂ, c ≠ 0 ∧ F0MapC (B.juxt B).X B.X (c • m)) →
      ∀ ml : Matrix B.L (B.juxt B).L ℂ, IsLiftOf (B.juxt B).base B.base m ml →
        (∀ c : ℂ, F0MapC (B.juxt B).X B.X (c • m) →
          ((((shoreKindCharts M).listChart bundleSort).tensor
              ((shoreKindCharts M).legString (realPow (wordLen B.X.word)))).tensor
            (((shoreKindCharts M).listChart bundleSort).tensor
              ((shoreKindCharts M).legString (realPow (wordLen B.X.word))))).Realisable
            (((shoreKindCharts M).listChart bundleSort).tensor
              ((shoreKindCharts M).legString (realPow (wordLen B.X.word))))
            (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii * ((c • ml) * Uᴴ) *
              (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii ⊗ₖ
                bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii)ᴴ)) ∧
        U * Uᴴ = bundleEqualBal M xfer roots conj keep positive d B B ∧
        (∀ Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
            (positive := positive) (d := d) hpc,
          bundleCross M xfer roots conj keep positive d B Z * ((ml * Uᴴ) ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) =
            ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ (ml * Uᴴ)) *
              successivePass (bundleCross M xfer roots conj keep positive d B Z)
                (bundleCross M xfer roots conj keep positive d B Z)) ∧
        (∀ T : List Bool,
          bundlePassB M xfer roots conj keep positive d B T *
              ((ml * Uᴴ) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
            ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ (ml * Uᴴ)) *
              successivePass (bundlePassB M xfer roots conj keep positive d B T)
                (bundlePassB M xfer roots conj keep positive d B T)) ∧
        (∀ b : Bool,
          bundleCodePass M xfer roots conj keep positive d hpc B b *
              ((ml * Uᴴ) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) =
            ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ (ml * Uᴴ)) *
              successivePass (bundleCodePass M xfer roots conj keep positive d hpc B b)
                (bundleCodePass M xfer roots conj keep positive d hpc B b)) ∧
        (m * B.X.cross B.X = m → (ml * Uᴴ) * bundleCross M xfer roots conj keep positive d B B = ml * Uᴴ)) ∧
    (∀ (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
        (d := d) hpc) {f : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ},
      (∃ c : ℂ, c ≠ 0 ∧ F0MapC (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • f)) →
      ∀ fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ,
        IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base f fl →
        (∀ c : ℂ, F0MapC (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • f) →
          (shoreKindCharts M).Realisable bundleSort [] (realPow (wordLen B.X.word))
            (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii *
              ((c • fl) * unitBundleLift M xfer roots conj keep positive d hpc) * (realUnitPow M bundleSort pc 0)ᴴ) ∧
          (emptyWord (R := FramedCyclicPresentation.localPalette D period)).Realisable
            (((shoreKindCharts M).listChart bundleSort).tensor
              ((shoreKindCharts M).legString (realPow (wordLen B.X.word))))
            (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii *
              Matrix.of fun x (_ : Unit) => (((c • fl) * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
                fun _ => (1 : ℂ)) x)) ∧
        (∀ (T : List Bool) (α : (shoreFamily M).Tup bundleSort → ℂ) (t : strType q T → ℂ),
          bundlePassB M xfer roots conj keep positive d B T *ᵥ
              (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.1 * t p.2) =
            ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ (fl * unitBundleLift M xfer roots conj keep positive d hpc)) *ᵥ
              ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort *ᵥ fun p => α p.1 * t p.2)) ∧
        (∀ (T : List Bool) (t : strType q T → ℂ),
          bundlePassB M xfer roots conj keep positive d B T *ᵥ
              (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) p.1 * t p.2) =
            fun p => t p.1 * ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) p.2) ∧
        (∀ (Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
            (positive := positive) (d := d) hpc) (y : Z.L → ℂ),
          bundleCross M xfer roots conj keep positive d B Z *ᵥ
              (fun q => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) q.1 * y q.2) =
            fun q => y q.1 * ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) q.2) ∧
        ∀ (b : Bool) (y : (shoreFamily M).Tup ![b] → ℂ),
          bundleCodePass M xfer roots conj keep positive d hpc B b *ᵥ
              (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) p.1 * y p.2) =
            fun p => y p.1 * ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) p.2) ∧
    (∀ (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
        (d := d) hpc) (U : Matrix (B.L × B.L) (B.juxt B).L ℂ),
      IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U →
      ∀ {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ}, (∃ c : ℂ, c ≠ 0 ∧ F0MapC (B.juxt B).X B.X (c • m)) →
      ∀ ml : Matrix B.L (B.juxt B).L ℂ, IsLiftOf (B.juxt B).base B.base m ml →
      ∀ {u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ},
        (∃ c : ℂ, c ≠ 0 ∧ F0MapC (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • u)) →
      ∀ fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ,
        IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base u fl →
        m * (u ⊗ₖ (1 : Matrix B.X.Xo B.X.Xo ℂ)) =
          (Matrix.of fun (x : B.X.Xo) (p : (unitBundle M xfer roots conj keep positive d hpc).X.Xo × B.X.Xo) =>
            if p.2 = x then (1 : ℂ) else 0) →
        m * ((1 : Matrix B.X.Xo B.X.Xo ℂ) ⊗ₖ u) =
          (Matrix.of fun (x : B.X.Xo) (p : B.X.Xo × (unitBundle M xfer roots conj keep positive d hpc).X.Xo) =>
            if p.1 = x then (1 : ℂ) else 0) →
        (∀ α β : (shoreFamily M).Tup bundleSort → ℂ,
          (ml * Uᴴ) *ᵥ (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.1 *
              ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ β) p.2) =
            (fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun g => α g * β g) ∧
        ∀ (α : (shoreFamily M).Tup bundleSort → ℂ) (x : B.L → ℂ),
          (ml * Uᴴ) *ᵥ (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.1 * x p.2) =
              B.base.Λ.bim.l α *ᵥ x ∧
            (ml * Uᴴ) *ᵥ (fun p => x p.1 * ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.2) =
              B.base.Λ.bim.r α *ᵥ x) := by
  refine ⟨fun B B' => bundle_equalLabels_cut M xfer roots conj keep positive d B B',
    fun B B' => bundleCross_equalLabels M xfer roots conj keep positive d B B' lxfer,
    fun B B' U V hU hV => bundle_oneCross_isLift M xfer roots conj keep positive d hpc lxfer B B' hU hV,
    fun B U hU m hm ml hml => ⟨fun c hcm => ?_, hU.2.1, fun Z => ?_, fun T => ?_,
      fun b => bundleCodePass_productMapC M xfer roots conj keep positive d hpc B hU hm ml hml b,
      fun hsym => bundleProduct_symm M xfer roots conj keep positive d hpc lxfer B hU ml hml hsym⟩,
    fun B f hf fl hfl => ?_,
    fun B U hU m hm ml hml u hu fl hfl hleft hright =>
      ⟨fun α β => bundleProduct_unit_homC M xfer roots conj keep positive d hpc lxfer B hU hm ml hml hu fl hfl hleft hright
        α β, fun α x => bundleProduct_unit_actions M xfer roots conj keep positive d hpc B hU ml hml fl hfl hleft hright
        α x⟩⟩
  · exact bundleProduct_realisableC M xfer roots conj keep positive d hpc B hU hcm (c • ml) (hml.smul' M c)
  · obtain ⟨c, hc, hcm⟩ := hm
    have k := bundleCross_productMapC M xfer roots conj keep positive d B B B Z lxfer hU hcm (c • ml) (hml.smul' M c)
    simp only [Matrix.smul_mul, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul] at k
    exact smul_right_injective _ hc k
  · obtain ⟨c, hc, hcm⟩ := hm
    have k := bundlePass_productMapC M xfer roots conj keep positive d hpc lxfer B B B hU hcm (c • ml)
      (hml.smul' M c) T
    simp only [Matrix.smul_mul, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul] at k
    exact smul_right_injective _ hc k
  · obtain ⟨h1, h2, -⟩ := bundleUnit_passes_smulC M xfer roots conj keep positive d hpc lxfer B B hf fl hfl
    exact ⟨fun c hcf => ⟨bundleUnit_realisableC M xfer roots conj keep positive d hpc lxfer B hcf (c • fl)
        (hfl.smul' M c), bundleUnitVec_realisableC M xfer roots conj keep positive d hpc lxfer B hcf (c • fl)
        (hfl.smul' M c)⟩, h1, h2,
      fun Z y => (bundleUnit_passes_smulC M xfer roots conj keep positive d hpc lxfer B Z hf fl hfl).2.2 y,
      fun b y => bundleUnitVec_codePassC M xfer roots conj keep positive d hpc lxfer B hf fl hfl b y⟩

end Corner

end SymPlGH.Paper.Section15Steps
