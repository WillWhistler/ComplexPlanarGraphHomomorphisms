module

public import SymPlGH.Paper.Section15StepsBundlesPairCross
public import SymPlGH.Paper.Section15StepsBundlesFreeCross

/-!
# Section 15.11, Lemma 15.57: the identifications of the products of two lifts with a string, read on the bundles

For two bundles `X̲`, `Y̲` (`BundleData` `B`, `B'`), with their lifts `X^♮₁` at the first numbers and `Y^♮₂` at the
second numbers of `𝒜 = 𝒪 ⊗ 𝒪'`, and a string `T` of legs, the product `X^♮₁ ⊗_𝒜 Y^♮₂ ⊗_𝒜 (𝒜 ⊗ T)` is `X̲ ⊗ Y̲ ⊗ T`:
first `Y^♮₂ ⊗_𝒜 (𝒜 ⊗ T) = Y^♮₂ ⊗ T` (`freeRA`), then `X^♮₁ ⊗_𝒜 Y^♮₂ = X̲ ⊗ Y̲` (`J_{X,Y}`). These identifications carry
the Yang–Baxter relation (15.liftyb) of the two lifts with the string to that of the two bundles.

* `pairIsoL`, `pairIsoSwapL`: `J_{X,Y}`, `J_{Y,X}` into the spaces of the lifts;
* `pairStrIso B B' T`: `X̲ ⊗ (Y̲ ⊗ T) → X^♮₁ ⊗ (Y^♮₂ ⊗ (𝒜 ⊗ T))`, `K = (1 ⊗ freeRA) (J_{X,Y} ⊗ 1)`;
* `pairStrIsoSwap B B' T`: `Y̲ ⊗ (X̲ ⊗ T) → Y^♮₂ ⊗ (X^♮₁ ⊗ (𝒜 ⊗ T))`, through `J_{Y,X}`, the string balanced against
  `X^♮₁` (after the two lifts have passed each other);
* `pairStrIso_cross`: `(c ⊗ 1) K = K' (J_{Y,X}^* c J_{X,Y} ⊗ 1)`.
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

/-- `J_{X,Y}`, read into the spaces of the two lifts `X^♮₁ ⊗ Y^♮₂`. -/
noncomputable abbrev pairIsoL : Matrix (B.first.Λ.L × B'.second.Λ.L) (B.L × B'.L) ℂ :=
  bundlePairIso M xfer roots conj keep positive d B B'

/-- `J_{Y,X}`, read into the spaces of the two lifts `Y^♮₂ ⊗ X^♮₁` (after they have passed each other). -/
noncomputable abbrev pairIsoSwapL : Matrix (B'.second.Λ.L × B.first.Λ.L) (B'.L × B.L) ℂ :=
  bundlePairIso M xfer roots conj keep positive d B' B

/-- **`K : X̲ ⊗ (Y̲ ⊗ T) → X^♮₁ ⊗ (Y^♮₂ ⊗ (𝒜 ⊗ T))`**: `x ⊗ y ⊗ t ↦ (1 ⊗ freeRA)(J_{X,Y}(x ⊗ y) ⊗ t)`, an isometry onto
`X^♮₁ ⊗_𝒜 Y^♮₂ ⊗_𝒜 (𝒜 ⊗ T)`. -/
noncomputable def pairStrIso (T : List Bool) :
    Matrix (B.first.Λ.L × (B'.second.Λ.L × ((shoreFamily M).Tup bundleSort4 × strType q T)))
      (B.L × (B'.L × strType q T)) ℂ :=
  ((1 : Matrix B.first.Λ.L B.first.Λ.L ℂ) ⊗ₖ freeRA bundleSort4 (strType q T) B'.second.Λ.bim.r) *
    ((pairIsoL M xfer roots conj keep positive d B B' ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)

/-- **`K' : Y̲ ⊗ (X̲ ⊗ T) → Y^♮₂ ⊗ (X^♮₁ ⊗ (𝒜 ⊗ T))`**, the identification after the two lifts have passed each other:
`y ⊗ x ⊗ t ↦ (1 ⊗ freeRA)(J_{Y,X}(y ⊗ x) ⊗ t)`, the string balanced against the right action of `X^♮₁`. -/
noncomputable def pairStrIsoSwap (T : List Bool) :
    Matrix (B'.second.Λ.L × (B.first.Λ.L × ((shoreFamily M).Tup bundleSort4 × strType q T)))
      (B'.L × (B.L × strType q T)) ℂ :=
  ((1 : Matrix B'.second.Λ.L B'.second.Λ.L ℂ) ⊗ₖ freeRA bundleSort4 (strType q T) B.first.Λ.bim.r) *
    ((pairIsoSwapL M xfer roots conj keep positive d B B' ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)

/-- **The first factor of the Yang–Baxter relation, read on the bundles**: a passage `c` of `X^♮₁` through `Y^♮₂`
that carries the right action of `Y^♮₂` to that of `X^♮₁`, with range in the range of `J_{Y,X}`, is carried by `K` and
`K'` to `J_{Y,X}^* c J_{X,Y}` beside the string. -/
theorem pairStrIso_cross (T : List Bool) (c : Matrix (B'.second.Λ.L × B.first.Λ.L) (B.first.Λ.L × B'.second.Λ.L) ℂ)
    (hc : ∀ η, c * ((1 : Matrix B.first.Λ.L B.first.Λ.L ℂ) ⊗ₖ B'.second.Λ.bim.r η) =
      ((1 : Matrix B'.second.Λ.L B'.second.Λ.L ℂ) ⊗ₖ B.first.Λ.bim.r η) * c)
    (hJ' : pairIsoSwapL M xfer roots conj keep positive d B B' *
        (pairIsoSwapL M xfer roots conj keep positive d B B')ᴴ * c = c) :
    (c ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort4 × strType q T)
        ((shoreFamily M).Tup bundleSort4 × strType q T) ℂ)).submatrix id
        (Equiv.prodAssoc B.first.Λ.L B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)).symm *
        pairStrIso M xfer roots conj keep positive d B B' T =
      (pairStrIsoSwap M xfer roots conj keep positive d B B' T).submatrix
          (Equiv.prodAssoc B'.second.Λ.L B.first.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)) id *
        (((pairIsoSwapL M xfer roots conj keep positive d B B')ᴴ * c * pairIsoL M xfer roots conj keep positive d B B') ⊗ₖ
          (1 : Matrix (strType q T) (strType q T) ℂ)).submatrix (Equiv.prodAssoc B'.L B.L (strType q T)).symm
          (Equiv.prodAssoc B.L B'.L (strType q T)).symm :=
  cross_freeRA bundleSort4 c hc _ _ hJ'

end SymPlGH.Paper.Section15Steps
