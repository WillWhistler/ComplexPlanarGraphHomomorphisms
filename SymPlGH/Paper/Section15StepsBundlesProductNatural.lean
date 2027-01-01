module

public import SymPlGH.Paper.Section15StepsBundlesProductCross
public import SymPlGH.Paper.Section15StepsBundlesLemma

/-!
# Section 15.11, Lemma 15.58: the passages of the bundles and a map out of `X ⊗ Y`

For a map `m` of `𝔉₀` from the object `X ⊗ Y` to an object `X'` of grade zero, with lift `m^♮`, the passages of the
bundles commute with `m^♮` (Lemma 15.57 (iii), at the bundle of `X ⊗ Y`). With the passage of the bundle of `X ⊗ Y`
made factor by factor, the bundled map `m̲ = m^♮ U^*` (zero off `π_= = U U^*`) satisfies the passage equation of
(15.abstractpass): `R̲_{X',Z} (m̲ ⊗ 1) = (1 ⊗ m̲)(R̲_{X,Z} ⊗ 1)(1 ⊗ R̲_{Y,Z})`.

* `bundleCross_natural_juxt`: **`R̲_{X',Z} (m^♮ ⊗ 1) = (1 ⊗ m^♮) R̲_{X⊗Y,Z}`**;
* `bundleCross_productMap`: **the passage equation of `m̲ = m^♮ U^*`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B B' B₁ Bz : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

/-- **Lemma 15.58, naturality for a map out of `X ⊗ Y`** (Lemma 15.57 (iii) at the bundle of `X ⊗ Y`): for a map `m`
of `𝔉₀` from `X ⊗ Y` to `X'` with lift `m^♮`, `R̲_{X',Z} (m^♮ ⊗ 1) = (1 ⊗ m^♮) R̲_{X⊗Y,Z}`. -/
theorem bundleCross_natural_juxt (lxfer : LocalToFine D period M.X hl hr) {f : Matrix B₁.X.Xo (B.juxt B').X.Xo ℂ}
    (hf : F0Map (B.juxt B').X B₁.X f) (fl : Matrix B₁.L (B.juxt B').L ℂ)
    (hfl : IsLiftOf (B.juxt B').base B₁.base f fl) :
    bundleCross M xfer roots conj keep positive d B₁ Bz * (fl ⊗ₖ (1 : Matrix Bz.L Bz.L ℂ)) =
      ((1 : Matrix Bz.L Bz.L ℂ) ⊗ₖ fl) * bundleCross M xfer roots conj keep positive d (B.juxt B') Bz :=
  (bundles_lemma M xfer roots conj keep positive d hpc lxfer).2.2.1 (B.juxt B') Bz B₁ hf fl hfl

/-- **Lemma 15.58, (15.abstractpass) for a bundled map out of `X ⊗ Y`**: for a map `m` of `𝔉₀` from `X ⊗ Y` to `X'` with
lift `m^♮` and the identification `U` of rule (L2), the bundled map `m̲ = m^♮ U^*` satisfies
`R̲_{X',Z} (m̲ ⊗ 1) = (1 ⊗ m̲)(R̲_{X,Z} ⊗ 1)(1 ⊗ R̲_{Y,Z})`, on all of `X̲ ⊗ Y̲ ⊗ Z̲`. -/
theorem bundleCross_productMap (lxfer : LocalToFine D period M.X hl hr) {U : Matrix (B.L × B'.L) (B.juxt B').L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U)
    {f : Matrix B₁.X.Xo (B.juxt B').X.Xo ℂ} (hf : F0Map (B.juxt B').X B₁.X f) (fl : Matrix B₁.L (B.juxt B').L ℂ)
    (hfl : IsLiftOf (B.juxt B').base B₁.base f fl) :
    bundleCross M xfer roots conj keep positive d B₁ Bz * ((fl * Uᴴ) ⊗ₖ (1 : Matrix Bz.L Bz.L ℂ)) =
      ((1 : Matrix Bz.L Bz.L ℂ) ⊗ₖ (fl * Uᴴ)) *
        successivePass (bundleCross M xfer roots conj keep positive d B Bz)
          (bundleCross M xfer roots conj keep positive d B' Bz) :=
  productMap_pass hU.1 (bundleCross_juxt M xfer roots conj keep positive d B B' Bz lxfer hU)
    (Corner.bundleCross_unitary M xfer roots conj keep positive d (B.juxt B') Bz lxfer).2
    (successivePass_adj_mul (Corner.bundleCross_unitary M xfer roots conj keep positive d B Bz lxfer).1
      (Corner.bundleCross_unitary M xfer roots conj keep positive d B' Bz lxfer).1)
    _ fl (bundleCross_natural_juxt M xfer roots conj keep positive d B B' B₁ Bz lxfer hf fl hfl)

end SymPlGH.Paper.Section15Steps
