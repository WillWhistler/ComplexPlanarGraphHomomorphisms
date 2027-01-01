module

public import SymPlGH.Paper.Section15StepsBundlesPairYB
public import SymPlGH.Paper.Section15StepsBundlesPairFirstPass

/-!
# Section 15.11, Lemma 15.57: the Yang–Baxter relation of two bundles with a string

The lift `X^♮₁` of a bundle at the first numbers of `𝒜 = 𝒪 ⊗ 𝒪'` passes a string as the bundle does
(`bundleFirst_pass_ones`); so beside the lift `Y^♮₂` of a second bundle its passage is carried by the identifications
`K₂ = (1 ⊗ freeRA_{X^♮₁})(J_{Y,X} ⊗ 1)` and `K₃` (the units inserted) to `1 ⊗ R̲_{X,T}` (F2,
`bundle_pass_first_triple`). With it every identification of the proof of Lemma 15.57 carries its factor, and the
Yang–Baxter relation (15.liftyb) of the two lifts at `𝒜` is that of the two bundles (`bundle_yb`).

* `bundleFirst_pass_free`: `bundleFirst_pass_ones` in the form of the passages through the free modules;
* `bundle_pass_first_triple`: F2, `(1 ⊗ R_{X^♮₁,T}) K₂ = K₃ (1 ⊗ R̲_{X,T})`;
* `pairTripleIso_pass`, `pairStrIso_pass`, `pairTripleIsoRight_pass`, `pairTripleIso_spec`: F3, G1, G2 and the
  isometry `K₃`;
* `bundle_yb`: **Lemma 15.57, the Yang–Baxter relation of two bundles with a string**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **The lift at the first numbers passes a string as the bundle does**, read on the free modules
(`bundleFirst_pass_ones`). -/
theorem bundleFirst_pass_free (T : List Bool) :
    (freeLA bundleSort4 (strType q T) ((shoreKindCharts M).strCarrier T) B.first.Λ.bim.l)ᴴ * B.first.R T *
        freeRA bundleSort4 (strType q T) B.first.Λ.bim.r *
        (pairOnesIns bundleSort B.L ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ) :
          Matrix (B.first.Λ.L × strType q T) (B.L × strType q T) ℂ) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ pairOnesIns bundleSort B.L :
          Matrix (strType q T × B.first.Λ.L) (strType q T × B.base.Λ.L) ℂ) * bundlePass B.base T :=
  bundleFirst_pass_ones M xfer roots conj keep positive d B T

/-- **F2, the passage of `X^♮₁` through the string beside `Y^♮₂`, read on the bundles**:
`(1 ⊗ R_{X^♮₁,T}) K₂ = K₃ (1 ⊗ R̲_{X,T})`, `K₂ = (1 ⊗ freeRA_{X^♮₁})(J_{Y,X} ⊗ 1)`, `K₃` the units inserted. -/
theorem bundle_pass_first_triple (T : List Bool) :
    ((1 : Matrix B'.second.Λ.L B'.second.Λ.L ℂ) ⊗ₖ B.first.R T).submatrix
        (Equiv.prodAssoc B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T) B.first.Λ.L)
        (Equiv.prodAssoc B'.second.Λ.L B.first.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)) *
      (pairStrIsoSwap M xfer roots conj keep positive d B B' T).submatrix
        (Equiv.prodAssoc B'.second.Λ.L B.first.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)) id =
    (pairTripleIso M xfer roots conj keep positive d B B' T).submatrix
        (Equiv.prodAssoc B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T) B.first.Λ.L) id *
      ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ bundlePassB M xfer roots conj keep positive d B T) := by
  have h := tripleIso_pass_right (rA := B'.second.Λ.bim.r) (P := (shoreKindCharts M).strCarrier T)
    B.first.Λ.bim.isRightActionOf (fun η η' => (B.first.Λ.bim.comm η' η).symm) (B.first.R T)
    (B.first.isPass T).1 (B.first.isPass T).2.2.1 (pairOnesIns bundleSort B'.L : Matrix B'.second.Λ.L B'.L ℂ)
    (pairOnesIns bundleSort B.L : Matrix B.first.Λ.L B.L ℂ) _
    (bundleFirst_key_of T (bundleFirst_pass_free M xfer roots conj keep positive d B T))
  have h' : ((1 : Matrix B'.second.Λ.L B'.second.Λ.L ℂ) ⊗ₖ B.first.R T) *
      pairStrIsoSwap M xfer roots conj keep positive d B B' T =
      pairTripleIso M xfer roots conj keep positive d B B' T *
        ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ bundlePassB M xfer roots conj keep positive d B T) := by
    unfold pairStrIsoSwap pairIsoSwapL pairTripleIso
    rw [bundlePairIso_swap_eq_balance]
    exact h
  rw [Matrix.submatrix_mul_equiv, h']
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, id]

variable {M xfer roots conj keep positive d} {B B'}

/-- **F3**: `(R_{Y^♮₂,T} ⊗ 1) K₃ = K₄ (R̲_{Y,T} ⊗ 1)`. -/
theorem pairTripleIso_pass (T : List Bool) :
    (B'.second.R T ⊗ₖ (1 : Matrix B.first.Λ.L B.first.Λ.L ℂ)).submatrix
        (Equiv.prodAssoc ((shoreFamily M).Tup bundleSort4 × strType q T) B'.second.Λ.L B.first.Λ.L).symm id *
      (pairTripleIso M xfer roots conj keep positive d B B' T).submatrix
        (Equiv.prodAssoc B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T) B.first.Λ.L) id =
    pairStrIsoLeft M xfer roots conj keep positive d B B' T *
      ((bundlePass B'.base T : Matrix (strType q T × B'.L) (B'.L × strType q T) ℂ) ⊗ₖ
        (1 : Matrix B.L B.L ℂ)).submatrix (Equiv.prodAssoc (strType q T) B'.L B.L).symm
          (Equiv.prodAssoc B'.L (strType q T) B.L).symm :=
  pairTripleIso_pass_of T (bundleFirst_pass_free M xfer roots conj keep positive d B' T)

/-- **`K₃` is an isometry onto the product over `𝒜` of `Y^♮₂`, `𝒜 ⊗ T` and `X^♮₁`.** -/
theorem pairTripleIso_spec (T : List Bool) :
    (pairTripleIso M xfer roots conj keep positive d B B' T)ᴴ * pairTripleIso M xfer roots conj keep positive d B B' T = 1 ∧
      pairTripleIso M xfer roots conj keep positive d B B' T * (pairTripleIso M xfer roots conj keep positive d B B' T)ᴴ =
        tripleBal bundleSort4 B'.second.Λ.bim.r ((shoreKindCharts M).strCarrier T) B.first.Λ.bim.l :=
  pairTripleIso_spec_of T (bundleFirst_pass_free M xfer roots conj keep positive d B' T)

/-- **G1**: `(1 ⊗ R_{Y^♮₂,T}) K₁ = K₅ (1 ⊗ R̲_{Y,T})`. -/
theorem pairStrIso_pass (T : List Bool) :
    ((1 : Matrix B.first.Λ.L B.first.Λ.L ℂ) ⊗ₖ B'.second.R T) * pairStrIso M xfer roots conj keep positive d B B' T =
      pairTripleIsoRight B B' T *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ bundlePass B'.base T :
          Matrix (B.L × (strType q T × B'.L)) (B.L × (B'.L × strType q T)) ℂ) :=
  pairStrIso_pass_of T (bundleFirst_pass_free M xfer roots conj keep positive d B' T)

/-- **G2**: `(R_{X^♮₁,T} ⊗ 1) K₅ = K₆ (R̲_{X,T} ⊗ 1)`. -/
theorem pairTripleIsoRight_pass (T : List Bool) :
    (B.first.R T ⊗ₖ (1 : Matrix B'.second.Λ.L B'.second.Λ.L ℂ)).submatrix
        (Equiv.prodAssoc ((shoreFamily M).Tup bundleSort4 × strType q T) B.first.Λ.L B'.second.Λ.L).symm
        (Equiv.prodAssoc B.first.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T) B'.second.Λ.L).symm *
      pairTripleIsoRight B B' T =
    strIsoLeft bundleSort4 ((shoreKindCharts M).strCarrier T) B.first.Λ.bim.l
        (pairIsoL M xfer roots conj keep positive d B B') *
      ((bundlePass B.base T : Matrix (strType q T × B.L) (B.L × strType q T) ℂ) ⊗ₖ
        (1 : Matrix B'.L B'.L ℂ)).submatrix (Equiv.prodAssoc (strType q T) B.L B'.L).symm
          (Equiv.prodAssoc B.L (strType q T) B'.L).symm :=
  pairTripleIsoRight_pass_of T (bundleFirst_pass_free M xfer roots conj keep positive d B T)

variable (M xfer roots conj keep positive d) (B B')

/-- **Lemma 15.57, the Yang–Baxter relation of two bundles with a string**: for two bundles `X̲`, `Y̲` and every string
`T` of legs,
`(R̲_{Y,T} ⊗ 1)(1 ⊗ R̲_{X,T})(R̲_{X,Y} ⊗ 1) = (1 ⊗ R̲_{X,Y})(R̲_{X,T} ⊗ 1)(1 ⊗ R̲_{Y,T})`. -/
theorem bundle_yb (lxfer : LocalToFine D period M.X hl hr) (T : List Bool) :
    (bundlePassB M xfer roots conj keep positive d B' T ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
        (Equiv.prodAssoc (strType q T) B'.L B.L).symm (Equiv.prodAssoc B'.L (strType q T) B.L).symm *
      ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ bundlePassB M xfer roots conj keep positive d B T) *
      ((bundleCrossB M xfer roots conj keep positive d B B') ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)).submatrix
        (Equiv.prodAssoc B'.L B.L (strType q T)).symm (Equiv.prodAssoc B.L B'.L (strType q T)).symm =
    ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ bundleCrossB M xfer roots conj keep positive d B B') *
      (bundlePassB M xfer roots conj keep positive d B T ⊗ₖ (1 : Matrix B'.L B'.L ℂ)).submatrix
        (Equiv.prodAssoc (strType q T) B.L B'.L).symm (Equiv.prodAssoc B.L (strType q T) B'.L).symm *
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ bundlePassB M xfer roots conj keep positive d B' T) :=
  bundle_yb_lifts M xfer roots conj keep positive d B B' lxfer T (pairStrIso_dom T)
    (bundle_pass_first_triple M xfer roots conj keep positive d B B' T) (pairTripleIso_pass T)
    (pairTripleIsoRight B B' T) (pairStrIso_pass T) (pairTripleIsoRight_pass T) (pairStrIsoLeft_spec T).1

end SymPlGH.Paper.Section15Steps
