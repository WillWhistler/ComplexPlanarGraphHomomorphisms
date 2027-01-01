module

public import SymPlGH.Paper.Section15DualLegRightAct

/-!
# Lemma 15.17(a), `J′`: the right action of the list algebra on a bundle is natural for the coarse codes

The right action of `𝒪` on the lift `X^♮` of a bundle is the right action on the leg `M` of `X ⊗ H ⊗ M`, compressed to
the lift by `i` (`bundle_bimR_eq`); the passage of the coarse codes through the bundle is that through
`H ⊗ (X ⊗ M)` compressed by `J = (ι ⊗ 1) i`. The right action of `𝒪` on `M` is a map of carriers
(`rightActMap_hom`), so is its compression: **the right action on the bundle, as a map `X^♮ ⊗ 𝒪 → X^♮`, is a map of
carriers** (`bundleRightMap_hom`).

* `carrierCompress_hom`: the isometry of a compressed carrier is a map of carriers;
* `bundleRightMap`, `bundleRightMap_hom`.

Paper: Lemma 15.17(a); Lemmas 15.56, 15.57; Lemma 15.68.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Compress

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {W L : Type} [Fintype W] [DecidableEq W]
  [Fintype L] [DecidableEq L]

/-- **The isometry of a compressed carrier is a map of carriers**, from the compressed carrier to the carrier. -/
theorem carrierCompress_hom (Cw : F.Carrier W) (B : Matrix W L ℂ) (iso : Bᴴ * B = 1) (keep : KeepsRange Cw B) :
    CodeFamily.Carrier.Hom (carrierCompress Cw B iso keep) Cw B := fun s a b => by
  rw [carrierCompress_block, ← Matrix.mul_assoc, ← Matrix.mul_assoc, keep s a b]

end Compress

section Swap

variable {Hh Sw Mm : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Sw] [DecidableEq Sw] [Fintype Mm] [DecidableEq Mm]

/-- The exchange of `H` and the string carries a map of the last factor to itself. -/
theorem besideSwap_conj (R : Matrix Mm Mm ℂ) :
    (besideSwap (Hh := Hh) (Sw := Sw) (Mm := Mm))ᴴ * ((1 : Matrix Hh Hh ℂ) ⊗ₖ ((1 : Matrix Sw Sw ℂ) ⊗ₖ R)) *
        besideSwap (Hh := Hh) (Sw := Sw) (Mm := Mm) =
      (1 : Matrix Sw Sw ℂ) ⊗ₖ ((1 : Matrix Hh Hh ℂ) ⊗ₖ R) := by
  ext ⟨w, h, m⟩ ⟨w', h', m'⟩
  simp only [besideSwap, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq, star_ite, star_one, star_zero, ite_and, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  by_cases h1 : w = w' <;> by_cases h2 : h = h' <;> simp [h1, h2, eq_comm]

end Swap

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Gh" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]
local notation "Gm" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [true]

/-- **The right action of the bundle is the right action on the leg `M`, compressed by `i`.** -/
theorem bundle_bimR_eq (η : G → ℂ) :
    B.base.Λ.bim.r η = B.iᴴ * ((1 : Matrix B.X.Xo B.X.Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ
      adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) η)) * B.i := rfl

/-- **The right action on a bundle as a map** `X^♮ ⊗ 𝒪 → X^♮`: `l ⊗ e_g ↦ r(e_g) l`. -/
def bundleRightMap : Matrix B.L (B.L × G) ℂ :=
  Matrix.of fun l' p => B.base.Λ.bim.r (Pi.single p.2 1) l' p.1

/-- The right action on `M`, beside `H` and the string of the object, as a map `(H ⊗ (W ⊗ M)) ⊗ 𝒪 → H ⊗ (W ⊗ M)`. -/
def ambRightMap : Matrix (Gh × (stringWire d B.X.word × Gm)) ((Gh × (stringWire d B.X.word × Gm)) × G) ℂ :=
  ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix (stringWire d B.X.word) (stringWire d B.X.word) ℂ) ⊗ₖ
      rightActMap (F := shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]))) *
    (((1 : Matrix Gh Gh ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat (stringWire d B.X.word) Gm G)ᴴ) *
      (CodeFamily.Carrier.assocMat Gh (stringWire d B.X.word × Gm) G)ᴴ)

theorem ambRightMap_apply (a a' : Gh × (stringWire d B.X.word × Gm)) (g : G) :
    ambRightMap M xfer roots conj keep positive d B a (a', g) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix (stringWire d B.X.word) (stringWire d B.X.word) ℂ) ⊗ₖ
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) (Pi.single g 1))) a a' := by
  obtain ⟨h, w, m⟩ := a
  obtain ⟨h', w', m'⟩ := a'
  simp only [ambRightMap, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.Carrier.assocMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_ite, star_one, star_zero,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, rightActMap]

/-- **The right action on `H ⊗ (W ⊗ M)` is a map of carriers.** -/
theorem ambRightMap_hom :
    CodeFamily.Carrier.Hom ((coarseAmb M d bundleSort B.X.word).tensor (SymPlGH.Paper.Section15.tupCarrier
      (shoreFamily M) bundleSort)) (coarseAmb M d bundleSort B.X.word) (ambRightMap M xfer roots conj keep positive d B) := by
  have h1 := (CodeFamily.Carrier.Hom.assoc (legHCarrier M bundleSort) ((wordCarrier M d B.X.word).tensor
    (legMCarrier M bundleSort)) (SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort)).adjoint
  have h2 := (CodeFamily.Carrier.Hom.id (legHCarrier M bundleSort)).kron
    (CodeFamily.Carrier.Hom.assoc (wordCarrier M d B.X.word) (legMCarrier M bundleSort)
      (SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort)).adjoint
  have h3 := (CodeFamily.Carrier.Hom.id (legHCarrier M bundleSort)).kron
    ((CodeFamily.Carrier.Hom.id (wordCarrier M d B.X.word)).kron
      (rightActMap_hom (F := shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true])))
  exact (h1.comp h2).comp h3

/-- **The right action on the bundle is the right action on `H ⊗ (W ⊗ M)` compressed by `J`.** -/
theorem bundleRightMap_eq :
    bundleRightMap M xfer roots conj keep positive d B =
      (coarseEmbed M d bundleSort B.X.word B.X.incl B.i)ᴴ * ambRightMap M xfer roots conj keep positive d B *
        (coarseEmbed M d bundleSort B.X.word B.X.incl B.i ⊗ₖ (1 : Matrix G G ℂ)) := by
  have hR : ∀ g : G, (coarseEmbed M d bundleSort B.X.word B.X.incl B.i)ᴴ *
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix (stringWire d B.X.word) (stringWire d B.X.word) ℂ) ⊗ₖ
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) (Pi.single g 1))) *
      coarseEmbed M d bundleSort B.X.word B.X.incl B.i = B.base.Λ.bim.r (Pi.single g 1) := by
    intro g
    rw [bundle_bimR_eq]
    unfold coarseEmbed
    have e1 := besideSwap_conj (Hh := Gh) (Sw := stringWire d B.X.word) (Mm := Gm)
      (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) (Pi.single g 1))
    calc _ = B.iᴴ * (B.X.incl ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ))ᴴ *
          ((besideSwap (Hh := Gh) (Sw := stringWire d B.X.word) (Mm := Gm))ᴴ *
            ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix (stringWire d B.X.word) (stringWire d B.X.word) ℂ) ⊗ₖ
              adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) (Pi.single g 1))) *
            besideSwap (Hh := Gh) (Sw := stringWire d B.X.word) (Mm := Gm)) *
          ((B.X.incl ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ)) * B.i) := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = B.iᴴ * ((B.X.inclᴴ ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ)) *
            ((1 : Matrix (stringWire d B.X.word) (stringWire d B.X.word) ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ
              adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) (Pi.single g 1))) *
            (B.X.incl ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ))) * B.i := by
          rw [e1, conjTranspose_kronecker, conjTranspose_one]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, B.X.iso,
            Matrix.mul_one]
  ext l' ⟨l, g⟩
  rw [bundleRightMap, Matrix.of_apply, ← hR g]
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ambRightMap_apply]

/-- **The right action of `𝒪` on a bundle is a map of carriers** `X^♮ ⊗ 𝒪 → X^♮` for the coarse codes. -/
theorem bundleRightMap_hom :
    CodeFamily.Carrier.Hom ((bundleCodeCarrier M xfer roots conj keep positive d B).tensor
        (SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort))
      (bundleCodeCarrier M xfer roots conj keep positive d B) (bundleRightMap M xfer roots conj keep positive d B) := by
  rw [bundleRightMap_eq]
  have hJ : CodeFamily.Carrier.Hom (bundleCodeCarrier M xfer roots conj keep positive d B)
      (coarseAmb M d bundleSort B.X.word) (coarseEmbed M d bundleSort B.X.word B.X.incl B.i) := by
    unfold bundleCodeCarrier liftCarrier bundleCarrierOf bundleCarrier
    exact carrierCompress_hom _ _ _ _
  exact (hJ.kron (CodeFamily.Carrier.Hom.id _)).comp ((ambRightMap_hom M xfer roots conj keep positive d B).comp
    hJ.adjoint)

end SymPlGH.Paper.Section15Steps
