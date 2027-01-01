module

public import SymPlGH.Paper.Section15BundlesProductsRealisable
public import SymPlGH.Paper.Section15ConjLiftedMapsRealisable

/-!
# Lemmas 15.58 and 15.66: bundled products and units with the conjugate passages are realisable

For a product `m : X ⊗ X → X` or a unit `u` of `F0MapC` (the maps of `𝔉₀` with the conjugate passages, Lemma 15.66)
with their lifts, the bundled product `m̲ = m^♮ U^*` and the bundled unit are realisable, as for the maps of `𝔉₀`:
the proofs use of the map only that its lift, read through the realisations, is realisable.

* `bundleProduct_realisableC`: **the bundled product is realisable**.
* `bundleUnit_realisableC`, `bundleUnitVec_realisableC`: **the map `a` and the bundled unit `u̲` are realisable**.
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

include xfer roots conj keep positive in
/-- **The bundled product is realisable** (Lemma 15.67): for a product `m` of `𝔉₀` with the conjugate passages on an object of grade zero, with
its lift `m^♮` and the identification `U` of the lift of `X ⊗ X` with the product of the lifts, the bundled product
`m̲ = m^♮ U^*` read through the realisations, `ρ_X m̲ (ρ_X ⊗ ρ_X)^*`, is realisable. -/
theorem bundleProduct_realisableC
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} (hm : F0MapC (B.juxt B).X B.X m) (ml : Matrix B.L (B.juxt B).L ℂ)
    (hml : IsLiftOf (B.juxt B).base B.base m ml) :
    ((((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString (realPow (wordLen B.X.word)))).tensor (((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString (realPow (wordLen B.X.word))))).Realisable
      (((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString (realPow (wordLen B.X.word))))
      (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii * (ml * Uᴴ) *
        (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii ⊗ₖ
          bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii)ᴴ) := by
  have hjux := bundleReal_juxt M xfer roots conj keep positive d B B hU
  have hgram := bundleReal_juxt_gram M xfer roots conj keep positive d B B hU
  have hE := rangeProj_place_realisable M xfer roots conj keep d positive bundleSort hpc B.X B.base
  have hL := liftedMap_realised_realisableC M xfer roots conj keep d positive bundleSort hpc (B.juxt B).X B.X
    (B.juxt B).base B.base hm ml hml
  have hε := strConcatTo_realisable M conj keep bundleSort
    (concatsRealisable_kinds M xfer roots conj keep bundleSort positive) _ _ _
    (realPow_juxt_word M xfer roots conj keep positive d B B)
  have tot := ((hE.tensor hE).comp hε).comp hL
  refine tot.of_eq ?_
  have hbX := 
    (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B.X B.i B.hi B.hii).1
  have hν0 : ((placeScale pair B.X.word : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbX.1.ne'
  exact (realised_product_eq hjux hgram hU.1 rfl hν0).symm


include xfer roots conj keep positive in
/-- **The bundled unit is realisable** (Lemma 15.58): for a map `u` of `𝔉₀` with the conjugate passages from the unit object, with its lift `f̲`,
the map `a = f̲ u_∅ : 𝒪 → X̲` read through the realisation, `ρ_X a` on `𝒪 = 𝒪 ⊗ ∅`, is realisable. -/
theorem bundleUnit_realisableC (lxfer : LocalToFine D period M.X hl hr)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc)
    {u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hu : F0MapC (unitBundle M xfer roots conj keep positive d hpc).X B.X u)
    (fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ)
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base u fl) :
    (shoreKindCharts M).Realisable bundleSort [] (realPow (wordLen B.X.word))
      (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii *
        (fl * unitBundleLift M xfer roots conj keep positive d hpc) * (realUnitPow M bundleSort pc 0)ᴴ) := by
  have hB0 := ((bundles_lemma M xfer roots conj keep positive d hpc lxfer).1
    (unitBundle M xfer roots conj keep positive d hpc)).1.1
  obtain ⟨hreal, -⟩ := hB0
  have hν : placeScale pair (unitBundle M xfer roots conj keep positive d hpc).X.word = 1 := by
    show placeScale pair [] = 1
    simp [placeScale, stringNu]
  have hgram := hreal.2.1
  rw [hν, Complex.ofReal_one, one_smul] at hgram
  set ρ0 := bundleReal M xfer roots conj keep positive d hpc (unitBundle M xfer roots conj keep positive d hpc).X
    (unitBundle M xfer roots conj keep positive d hpc).i (unitBundle M xfer roots conj keep positive d hpc).hi
    (unitBundle M xfer roots conj keep positive d hpc).hii with hρ0
  set R0 := realUnitPow M bundleSort pc (wordLen (unitBundle M xfer roots conj keep positive d hpc).X.word) with hR0
  have hρu : ρ0 * unitBundleLift M xfer roots conj keep positive d hpc = R0 :=
    unitBundleReal_mul_lift M xfer roots conj keep positive d hpc lxfer
  have hg0 : ρ0ᴴ * ρ0 = 1 := hgram
  have hL := liftedMap_realised_realisableC M xfer roots conj keep d positive bundleSort hpc
    (unitBundle M xfer roots conj keep positive d hpc).X B.X (unitBundle M xfer roots conj keep positive d hpc).base
    B.base hu fl hfl
  have h1 : R0 * R0ᴴ = 1 := by
    ext ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩
    change ∑ η, (if a = η then (1 : ℂ) else 0) * star (if b = η then (1 : ℂ) else 0) = (1 : Matrix _ _ ℂ) (a, ()) (b, ())
    simp [Matrix.one_apply]
  have hu' : unitBundleLift M xfer roots conj keep positive d hpc = (1 : ℂ) • (ρ0ᴴ * R0) := by
    rw [one_smul, ← hρu, ← Matrix.mul_assoc, hg0, Matrix.one_mul]
  refine hL.of_eq ((realised_unit_eq h1 one_ne_zero hu'
    (ρB := bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii) (fl := fl)).trans ?_)
  rw [inv_one, one_smul]
  rfl


include xfer roots conj keep positive in
/-- **The bundled unit `u̲ = a(𝟙)` is a realisable vector** (Lemma 15.58): read through the realisation, `ρ_X u̲` is a
realisable state of `𝒪 ⊗ T_X`. -/
theorem bundleUnitVec_realisableC (lxfer : LocalToFine D period M.X hl hr)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc)
    {u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hu : F0MapC (unitBundle M xfer roots conj keep positive d hpc).X B.X u)
    (fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ)
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base u fl) :
    (emptyWord (R := FramedCyclicPresentation.localPalette D period)).Realisable
      (((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString (realPow (wordLen B.X.word))))
      (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii *
        Matrix.of fun x (_ : Unit) => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
          fun _ => (1 : ℂ)) x) := by
  have h0 := (kindList_unit_realisable M xfer roots bundleSort).comp
    ((listChart_wire (M := M) xfer positive bundleSort).unitRight C conj keep)
  have h := h0.comp (bundleUnit_realisableC M xfer roots conj keep positive d hpc lxfer B hu fl hfl)
  refine h.of_eq ?_
  set R : Matrix ((shoreFamily M).Tup bundleSort × Unit) ((shoreFamily M).Tup bundleSort) ℂ :=
    realUnitPow M bundleSort pc 0 with hR
  have hm : Rᴴ * (coordRelabel (Equiv.prodPUnit ((shoreFamily M).Tup bundleSort)) *
      Matrix.of fun z (_ : Unit) => (shoreFamily M).frameUnit bundleSort z) = Matrix.of fun _ (_ : Unit) => (1 : ℂ) := by
    have hRv : ∀ a η, R a η = if a.1 = η then (1 : ℂ) else 0 := fun _ _ => rfl
    ext z ⟨⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hRv, coordRelabel_apply, Matrix.of_apply,
      CodeFamily.frameUnit, Fintype.sum_prod_type, apply_ite star, star_one, star_zero]
    simp only [ite_mul, one_mul, zero_mul, Fintype.sum_unique]
    rw [Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have key : ∀ {Z L G : Type} [Fintype L] [Fintype G] [DecidableEq G] (ρ : Matrix Z L ℂ) (a : Matrix L G ℂ)
      (Rh : Matrix G (G × Unit) ℂ) (c : Matrix (G × Unit) Unit ℂ), Rh * c = (Matrix.of fun _ (_ : Unit) => (1 : ℂ)) →
      ρ * a * Rh * c = ρ * Matrix.of fun x (_ : Unit) => (a *ᵥ fun _ => (1 : ℂ)) x := by
    intro Z L G _ _ _ ρ a Rh c h
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h]
    congr 1
  exact key _ _ _ _ hm

end SymPlGH.Paper.Section15Steps
