module

public import SymPlGH.Paper.Section15StepsBundlesPairPassages
public import SymPlGH.Paper.Section15StepsBundlesPairTriple
public import SymPlGH.Paper.Section15StepsLiftsYBConcrete

/-!
# Section 15.11, Lemma 15.57: the passage of one bundle through another, beside a string

The last factor of the Yang–Baxter relation (15.liftyb) of two lifts with a string, `1 ⊗ c`, read on the bundles:
with the string free on the left (`strIsoLeft`, `K = (freeLA ⊗ 1)(1 ⊗ J)`), `1 ⊗ c_{X,Y}` is `1 ⊗ R̲_{X,Y}`.

* `compress_natural_pair`: a passage natural for a map, read through identifications natural for it;
* `three_factor_transport`: a three-factor identity carried by identifications, the last an isometry;
* `bundlePassB`, `bundleCrossL`, `bundleCrossB`: `c_{X,Y}` and `R̲_{X,Y}` in the spaces of the lifts and of the bundles;
* `bundleCrossL_hyps`: the hypotheses on `c` of the two cross lemmas (Lemma 15.47);
* `bundle_yb_lifts`: the same with the passage of the lifts discharged by Lemma 15.47 and (15.liftyb);
* `bundleCrossB_natural`: `R̲_{X₁,Y} (f̲ ⊗ 1) = (1 ⊗ f̲) R̲_{X,Y}`, given the naturality of the identifications;
* `bundle_yb_of`: the Yang–Baxter relation of two bundles with a string, from (15.liftyb) through the identifications;
* `strIsoLeft_cross`: `(1 ⊗ c)(freeLA_{X^♮₁} ⊗ 1)(1 ⊗ J_{X,Y}) = (freeLA_{Y^♮₂} ⊗ 1)(1 ⊗ J_{Y,X})(1 ⊗ J_{Y,X}^* c J_{X,Y})`.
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

section Transport

variable {Din D1 D2 D3 Ein Eout Lin L1 L2 L3 L5 L6 Lout Z5 Z6 : Type}
  [Fintype Din] [Fintype D1] [Fintype D2] [Fintype D3] [Fintype Z5] [Fintype Z6]
  [Fintype Lin] [Fintype L1] [Fintype L2] [Fintype L3] [Fintype L5] [Fintype L6] [Fintype Lout]
  [DecidableEq Lout]

/-- **A three-factor identity carried by identifications**: if `K₁` lies in the domain `dom`, each factor `Eᵢ`, `Fᵢ`
is carried by the identifications to a factor `eᵢ`, `fᵢ`, and the last identification `K₄` is an isometry, then
`E₃ E₂ E₁ dom = F₃ F₂ F₁ dom` gives `e₃ e₂ e₁ = f₃ f₂ f₁`. -/
theorem three_factor_transport (dom : Matrix Din Din ℂ) (K1 : Matrix Din Lin ℂ) (hdom : dom * K1 = K1)
    (E1 : Matrix D1 Din ℂ) (E2 : Matrix D2 D1 ℂ) (E3 : Matrix D3 D2 ℂ)
    (G1 : Matrix Z5 Din ℂ) (G2 : Matrix Z6 Z5 ℂ) (G3 : Matrix D3 Z6 ℂ)
    (K2 : Matrix D1 L1 ℂ) (K3 : Matrix D2 L2 ℂ) (K4 : Matrix D3 Lout ℂ) (K5 : Matrix Z5 L5 ℂ) (K6 : Matrix Z6 L6 ℂ)
    (e1 : Matrix L1 Lin ℂ) (e2 : Matrix L2 L1 ℂ) (e3 : Matrix Lout L2 ℂ)
    (g1 : Matrix L5 Lin ℂ) (g2 : Matrix L6 L5 ℂ) (g3 : Matrix Lout L6 ℂ)
    (h1 : E1 * K1 = K2 * e1) (h2 : E2 * K2 = K3 * e2) (h3 : E3 * K3 = K4 * e3)
    (k1 : G1 * K1 = K5 * g1) (k2 : G2 * K5 = K6 * g2) (k3 : G3 * K6 = K4 * g3) (hK4 : K4ᴴ * K4 = 1)
    (hyb : E3 * E2 * E1 * dom = G3 * G2 * G1 * dom) :
    e3 * e2 * e1 = g3 * g2 * g1 := by
  have hl : K4 * (e3 * e2 * e1) = E3 * E2 * E1 * dom * K1 := by
    rw [Matrix.mul_assoc _ dom, hdom]
    simp only [Matrix.mul_assoc]
    rw [h1, ← Matrix.mul_assoc E2, h2]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E3 K3, h3]
    simp only [Matrix.mul_assoc]
  have hr : K4 * (g3 * g2 * g1) = G3 * G2 * G1 * dom * K1 := by
    rw [Matrix.mul_assoc _ dom, hdom]
    simp only [Matrix.mul_assoc]
    rw [k1, ← Matrix.mul_assoc G2, k2]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G3 K6, k3]
    simp only [Matrix.mul_assoc]
  have := congrArg (fun Z => K4ᴴ * Z) (hl.trans (hyb ▸ hr.symm))
  simpa only [← Matrix.mul_assoc, hK4, Matrix.one_mul] using this

/-- **A passage natural for a map, read through identifications natural for it**: if `J`, `J'` carry `f̲` to the lift
`F` of `f`, `c` is natural for `F`, and the range of `J'` contains that of `c`, then `J'_n^* c' J_n` is natural
for `f̲`. -/
theorem compress_natural_pair {A A' Bc Lx Lx' Ly : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype Bc] [DecidableEq Bc] [Fintype Lx] [DecidableEq Lx] [Fintype Lx'] [DecidableEq Lx'] [Fintype Ly]
    [DecidableEq Ly]
    (c : Matrix (Bc × A) (A × Bc) ℂ) (c' : Matrix (Bc × A') (A' × Bc) ℂ)
    (J : Matrix (A × Bc) (Lx × Ly) ℂ) (Jn : Matrix (A' × Bc) (Lx' × Ly) ℂ)
    (J' : Matrix (Bc × A) (Ly × Lx) ℂ) (J'n : Matrix (Bc × A') (Ly × Lx') ℂ)
    (Fm : Matrix A' A ℂ) (fl : Matrix Lx' Lx ℂ)
    (hJ : Jn * (fl ⊗ₖ (1 : Matrix Ly Ly ℂ)) = (Fm ⊗ₖ (1 : Matrix Bc Bc ℂ)) * J)
    (hJ' : ((1 : Matrix Bc Bc ℂ) ⊗ₖ Fm) * J' = J'n * ((1 : Matrix Ly Ly ℂ) ⊗ₖ fl))
    (hc : c' * (Fm ⊗ₖ (1 : Matrix Bc Bc ℂ)) = ((1 : Matrix Bc Bc ℂ) ⊗ₖ Fm) * c)
    (hr : J' * J'ᴴ * c = c) (hn : J'nᴴ * J'n = 1) :
    (J'nᴴ * c' * Jn) * (fl ⊗ₖ (1 : Matrix Ly Ly ℂ)) = ((1 : Matrix Ly Ly ℂ) ⊗ₖ fl) * (J'ᴴ * c * J) := by
  calc (J'nᴴ * c' * Jn) * (fl ⊗ₖ (1 : Matrix Ly Ly ℂ)) = J'nᴴ * (c' * (Fm ⊗ₖ (1 : Matrix Bc Bc ℂ))) * J := by
        rw [Matrix.mul_assoc, hJ]; simp only [Matrix.mul_assoc]
    _ = J'nᴴ * (((1 : Matrix Bc Bc ℂ) ⊗ₖ Fm) * (J' * J'ᴴ * c)) * J := by rw [hc, hr]
    _ = J'nᴴ * (((1 : Matrix Bc Bc ℂ) ⊗ₖ Fm) * J') * (J'ᴴ * c * J) := by simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Ly Ly ℂ) ⊗ₖ fl) * (J'ᴴ * c * J) := by
        rw [hJ']
        simp only [← Matrix.mul_assoc]
        rw [hn, Matrix.one_mul]

end Transport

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

/-- **The last factor of the Yang–Baxter relation, read on the bundles**: a passage `c` of `X^♮₁` through `Y^♮₂` that
carries the left action of `X^♮₁` to that of `Y^♮₂`, with range in the range of `J_{Y,X}`, is carried by the
identifications with the string free on the left to `J_{Y,X}^* c J_{X,Y}`. -/
theorem strIsoLeft_cross (T : List Bool) (c : Matrix (B'.second.Λ.L × B.first.Λ.L) (B.first.Λ.L × B'.second.Λ.L) ℂ)
    (hc : ∀ η, c * (B.first.Λ.bim.l η ⊗ₖ (1 : Matrix B'.second.Λ.L B'.second.Λ.L ℂ)) =
      (B'.second.Λ.bim.l η ⊗ₖ (1 : Matrix B.first.Λ.L B.first.Λ.L ℂ)) * c)
    (hJ' : pairIsoSwapL M xfer roots conj keep positive d B B' *
        (pairIsoSwapL M xfer roots conj keep positive d B B')ᴴ * c = c) :
    ((1 : Matrix ((shoreFamily M).Tup bundleSort4 × strType q T) ((shoreFamily M).Tup bundleSort4 × strType q T) ℂ) ⊗ₖ
        c) * strIsoLeft bundleSort4 ((shoreKindCharts M).strCarrier T) B.first.Λ.bim.l
          (pairIsoL M xfer roots conj keep positive d B B') =
      strIsoLeft bundleSort4 ((shoreKindCharts M).strCarrier T) B'.second.Λ.bim.l
          (pairIsoSwapL M xfer roots conj keep positive d B B') *
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ ((pairIsoSwapL M xfer roots conj keep positive d B B')ᴴ * c *
          pairIsoL M xfer roots conj keep positive d B B')) := by
  unfold strIsoLeft
  exact cross_freeLA bundleSort4 _ c hc _ _ hJ'

/-- **The passage `R̲_{X,T}` of the bundle through a string**, in the space of the bundle. -/
noncomputable abbrev bundlePassB (B₀ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc) (T : List Bool) : Matrix (strType q T × B₀.L) (B₀.L × strType q T) ℂ :=
  bundlePass B₀.base T

/-- **The passage of the lift of `X` at the first numbers through that of `Y` at the second**, in the spaces of the
lifts (`bundleLiftCross`). -/
noncomputable abbrev bundleCrossL : Matrix (B'.second.Λ.L × B.first.Λ.L) (B.first.Λ.L × B'.second.Λ.L) ℂ :=
  liftCross B.first B'.second (wordLen B'.X.word)
    (realOf (placeReadout M d bundleSort4 (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc)
      (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort4 (pairPlace₂ M hpc))) B'.second)
    (placeScale pair B'.X.word)

/-- **`R̲_{X,Y} = J_{Y,X}^* c_{X,Y} J_{X,Y}`**, in the spaces of the bundles. -/
noncomputable abbrev bundleCrossB : Matrix (B'.L × B.L) (B.L × B'.L) ℂ :=
  (pairIsoSwapL M xfer roots conj keep positive d B B')ᴴ * bundleCrossL M xfer roots conj keep positive d B B' * pairIsoL M xfer roots conj keep positive d B B'

/-- **Lemma 15.57, the Yang–Baxter relation of two bundles with a string, read from that of the two lifts**
(15.liftyb at `𝒪 ⊗ 𝒪'`): the identifications `K₁ = pairStrIso`, `K₂ = pairStrIsoSwap`, `K₃ = pairTripleIso`,
`K₄ = pairStrIsoLeft`, `K₅` and `K₆ = strIsoLeft` of the string with the two lifts carry the factors of the two
sides; the first factor `c ⊗ 1` and the last `1 ⊗ c` are carried by `pairStrIso_cross` and `strIsoLeft_cross`. Then
`(R̲_{Y,T} ⊗ 1)(1 ⊗ R̲_{X,T})(R̲_{X,Y} ⊗ 1) = (1 ⊗ R̲_{X,Y})(R̲_{X,T} ⊗ 1)(1 ⊗ R̲_{Y,T})`. -/
theorem bundle_yb_of (T : List Bool)
    (hcR : ∀ η, bundleCrossL M xfer roots conj keep positive d B B' * ((1 : Matrix B.first.Λ.L B.first.Λ.L ℂ) ⊗ₖ B'.second.Λ.bim.r η) =
      ((1 : Matrix B'.second.Λ.L B'.second.Λ.L ℂ) ⊗ₖ B.first.Λ.bim.r η) * bundleCrossL M xfer roots conj keep positive d B B')
    (hc_l : ∀ η, bundleCrossL M xfer roots conj keep positive d B B' * (B.first.Λ.bim.l η ⊗ₖ (1 : Matrix B'.second.Λ.L B'.second.Λ.L ℂ)) =
      (B'.second.Λ.bim.l η ⊗ₖ (1 : Matrix B.first.Λ.L B.first.Λ.L ℂ)) * bundleCrossL M xfer roots conj keep positive d B B')
    (hJ' : pairIsoSwapL M xfer roots conj keep positive d B B' * (pairIsoSwapL M xfer roots conj keep positive d B B')ᴴ * bundleCrossL M xfer roots conj keep positive d B B' = bundleCrossL M xfer roots conj keep positive d B B')
    (hyb : (B'.second.R T ⊗ₖ (1 : Matrix B.first.Λ.L B.first.Λ.L ℂ)).submatrix (Equiv.prodAssoc ((shoreFamily M).Tup bundleSort4 × strType q T) B'.second.Λ.L B.first.Λ.L).symm id *
          ((1 : Matrix B'.second.Λ.L B'.second.Λ.L ℂ) ⊗ₖ B.first.R T).submatrix (Equiv.prodAssoc B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T) B.first.Λ.L) (Equiv.prodAssoc B'.second.Λ.L B.first.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)) *
          (bundleCrossL M xfer roots conj keep positive d B B' ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort4 × strType q T) ((shoreFamily M).Tup bundleSort4 × strType q T) ℂ)).submatrix id (Equiv.prodAssoc B.first.Λ.L B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)).symm *
          ((balanceWith bundleSort4 B.first.Λ.bim.r B'.second.Λ.bim.l ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort4 × strType q T) ((shoreFamily M).Tup bundleSort4 × strType q T) ℂ)).submatrix
              (Equiv.prodAssoc B.first.Λ.L B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)).symm (Equiv.prodAssoc B.first.Λ.L B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)).symm *
            ((1 : Matrix B.first.Λ.L B.first.Λ.L ℂ) ⊗ₖ balanceWith bundleSort4 B'.second.Λ.bim.r (adjLeft (Y := strType q T)
              (shoreFamily M) bundleSort4))) =
        ((1 : Matrix ((shoreFamily M).Tup bundleSort4 × strType q T) ((shoreFamily M).Tup bundleSort4 × strType q T) ℂ) ⊗ₖ bundleCrossL M xfer roots conj keep positive d B B') *
          (B.first.R T ⊗ₖ (1 : Matrix B'.second.Λ.L B'.second.Λ.L ℂ)).submatrix (Equiv.prodAssoc ((shoreFamily M).Tup bundleSort4 × strType q T) B.first.Λ.L B'.second.Λ.L).symm (Equiv.prodAssoc B.first.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T) B'.second.Λ.L).symm *
          ((1 : Matrix B.first.Λ.L B.first.Λ.L ℂ) ⊗ₖ B'.second.R T) *
          ((balanceWith bundleSort4 B.first.Λ.bim.r B'.second.Λ.bim.l ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort4 × strType q T) ((shoreFamily M).Tup bundleSort4 × strType q T) ℂ)).submatrix
              (Equiv.prodAssoc B.first.Λ.L B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)).symm (Equiv.prodAssoc B.first.Λ.L B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)).symm *
            ((1 : Matrix B.first.Λ.L B.first.Λ.L ℂ) ⊗ₖ balanceWith bundleSort4 B'.second.Λ.bim.r (adjLeft (Y := strType q T)
              (shoreFamily M) bundleSort4))))
    (hdom : ((balanceWith bundleSort4 B.first.Λ.bim.r B'.second.Λ.bim.l ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort4 × strType q T) ((shoreFamily M).Tup bundleSort4 × strType q T) ℂ)).submatrix
              (Equiv.prodAssoc B.first.Λ.L B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)).symm (Equiv.prodAssoc B.first.Λ.L B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)).symm *
            ((1 : Matrix B.first.Λ.L B.first.Λ.L ℂ) ⊗ₖ balanceWith bundleSort4 B'.second.Λ.bim.r (adjLeft (Y := strType q T)
              (shoreFamily M) bundleSort4))) * pairStrIso M xfer roots conj keep positive d B B' T =
        pairStrIso M xfer roots conj keep positive d B B' T)
    (hF2 : ((1 : Matrix B'.second.Λ.L B'.second.Λ.L ℂ) ⊗ₖ B.first.R T).submatrix (Equiv.prodAssoc B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T) B.first.Λ.L) (Equiv.prodAssoc B'.second.Λ.L B.first.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)) *
        (pairStrIsoSwap M xfer roots conj keep positive d B B' T).submatrix (Equiv.prodAssoc B'.second.Λ.L B.first.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)) id =
      (pairTripleIso M xfer roots conj keep positive d B B' T).submatrix (Equiv.prodAssoc B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T) B.first.Λ.L) id *
        ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ bundlePassB M xfer roots conj keep positive d B T))
    (hF3 : (B'.second.R T ⊗ₖ (1 : Matrix B.first.Λ.L B.first.Λ.L ℂ)).submatrix (Equiv.prodAssoc ((shoreFamily M).Tup bundleSort4 × strType q T) B'.second.Λ.L B.first.Λ.L).symm id *
        (pairTripleIso M xfer roots conj keep positive d B B' T).submatrix (Equiv.prodAssoc B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T) B.first.Λ.L) id =
      pairStrIsoLeft M xfer roots conj keep positive d B B' T *
        (bundlePassB M xfer roots conj keep positive d B' T ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix (Equiv.prodAssoc (strType q T) B'.L B.L).symm
          (Equiv.prodAssoc B'.L (strType q T) B.L).symm)
    (K5 : Matrix (B.first.Λ.L × (((shoreFamily M).Tup bundleSort4 × strType q T) × B'.second.Λ.L)) (B.L × (strType q T × B'.L)) ℂ)
    (hG1 : ((1 : Matrix B.first.Λ.L B.first.Λ.L ℂ) ⊗ₖ B'.second.R T) * pairStrIso M xfer roots conj keep positive d B B' T =
      K5 * ((1 : Matrix B.L B.L ℂ) ⊗ₖ bundlePassB M xfer roots conj keep positive d B' T))
    (hG2 : (B.first.R T ⊗ₖ (1 : Matrix B'.second.Λ.L B'.second.Λ.L ℂ)).submatrix (Equiv.prodAssoc ((shoreFamily M).Tup bundleSort4 × strType q T) B.first.Λ.L B'.second.Λ.L).symm (Equiv.prodAssoc B.first.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T) B'.second.Λ.L).symm *
        K5 = strIsoLeft bundleSort4 ((shoreKindCharts M).strCarrier T) B.first.Λ.bim.l (pairIsoL M xfer roots conj keep positive d B B') *
        (bundlePassB M xfer roots conj keep positive d B T ⊗ₖ (1 : Matrix B'.L B'.L ℂ)).submatrix (Equiv.prodAssoc (strType q T) B.L B'.L).symm
          (Equiv.prodAssoc B.L (strType q T) B'.L).symm)
    (hK4 : (pairStrIsoLeft M xfer roots conj keep positive d B B' T)ᴴ * pairStrIsoLeft M xfer roots conj keep positive d B B' T = 1) :
    (bundlePassB M xfer roots conj keep positive d B' T ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix (Equiv.prodAssoc (strType q T) B'.L B.L).symm
        (Equiv.prodAssoc B'.L (strType q T) B.L).symm *
      ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ bundlePassB M xfer roots conj keep positive d B T) *
      ((bundleCrossB M xfer roots conj keep positive d B B') ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)).submatrix (Equiv.prodAssoc B'.L B.L (strType q T)).symm
        (Equiv.prodAssoc B.L B'.L (strType q T)).symm =
    ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ bundleCrossB M xfer roots conj keep positive d B B') *
      (bundlePassB M xfer roots conj keep positive d B T ⊗ₖ (1 : Matrix B'.L B'.L ℂ)).submatrix (Equiv.prodAssoc (strType q T) B.L B'.L).symm
        (Equiv.prodAssoc B.L (strType q T) B'.L).symm *
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ bundlePassB M xfer roots conj keep positive d B' T) :=
  three_factor_transport _ _ hdom _ _ _ _ _ _ _ _ _ K5 _ _ _ _ _ _ _
    (pairStrIso_cross M xfer roots conj keep positive d B B' T _ hcR hJ') hF2 hF3 hG1 hG2
    (strIsoLeft_cross M xfer roots conj keep positive d B B' T _ hc_l hJ') hK4 hyb

/-- **The passage of the lift of `X` at the first numbers through that of `Y` at the second carries the actions and
lies in the range of `J_{Y,X}`** (Lemma 15.47 at `𝒪 ⊗ 𝒪'`): the hypotheses of `pairStrIso_cross` and
`strIsoLeft_cross`. -/
theorem bundleCrossL_hyps (lxfer : LocalToFine D period M.X hl hr) :
    (∀ η, bundleCrossL M xfer roots conj keep positive d B B' * ((1 : Matrix B.first.Λ.L B.first.Λ.L ℂ) ⊗ₖ B'.second.Λ.bim.r η) =
      ((1 : Matrix B'.second.Λ.L B'.second.Λ.L ℂ) ⊗ₖ B.first.Λ.bim.r η) * bundleCrossL M xfer roots conj keep positive d B B') ∧
    (∀ η, bundleCrossL M xfer roots conj keep positive d B B' * (B.first.Λ.bim.l η ⊗ₖ (1 : Matrix B'.second.Λ.L B'.second.Λ.L ℂ)) =
      (B'.second.Λ.bim.l η ⊗ₖ (1 : Matrix B.first.Λ.L B.first.Λ.L ℂ)) * bundleCrossL M xfer roots conj keep positive d B B') ∧
    pairIsoSwapL M xfer roots conj keep positive d B B' * (pairIsoSwapL M xfer roots conj keep positive d B B')ᴴ * bundleCrossL M xfer roots conj keep positive d B B' = bundleCrossL M xfer roots conj keep positive d B B' := by
  have hL4 := rule_L4_shore lxfer xfer roots conj keep positive (pairPlace₁ M hpc) B.first
  obtain ⟨h1, h2, h3, -⟩ := liftCross_laws B.first B'.second hL4 _ _ _
    (Corner.pair_placeRealisation M xfer roots conj keep positive d (pairPlace₂ M hpc) B'.second)
  obtain ⟨hJ, hJJ⟩ := bundlePairIso_spec M xfer roots conj keep positive d B B'
  obtain ⟨-, hKK⟩ := bundlePairIso_spec M xfer roots conj keep positive d B' B
  refine ⟨fun η => (h3 η).2, fun η => (h3 η).1, ?_⟩
  have e : pairIsoSwapL M xfer roots conj keep positive d B B' * (pairIsoSwapL M xfer roots conj keep positive d B B')ᴴ = bundleCrossL M xfer roots conj keep positive d B B' * (bundleCrossL M xfer roots conj keep positive d B B')ᴴ := by
    rw [show bundleCrossL M xfer roots conj keep positive d B B' * (bundleCrossL M xfer roots conj keep positive d B B')ᴴ = balanceWith bundleSort4 B'.second.Λ.bim.r B.first.Λ.bim.l from h2,
      bundle_balance_swap M xfer roots conj keep positive d B B']
    exact hKK
  rw [e, Matrix.mul_assoc]
  have h1' : (bundleCrossL M xfer roots conj keep positive d B B')ᴴ * bundleCrossL M xfer roots conj keep positive d B B' = pairIsoL M xfer roots conj keep positive d B B' *
      (pairIsoL M xfer roots conj keep positive d B B')ᴴ := by
    rw [show (bundleCrossL M xfer roots conj keep positive d B B')ᴴ * bundleCrossL M xfer roots conj keep positive d B B' = balanceWith bundleSort4 B.first.Λ.bim.r B'.second.Λ.bim.l from h1]
    exact hJJ.symm
  rw [h1']
  exact partialIso_mul_source _ _ hJ h1'

/-- **Lemma 15.57, the Yang–Baxter relation of two bundles with a string** (15.liftyb at `𝒪 ⊗ 𝒪'`, read on the
bundles through the identifications `K₁`, …, `K₆`): the passages of the lifts are carried factor by factor to those of
the bundles. -/
theorem bundle_yb_lifts (lxfer : LocalToFine D period M.X hl hr) (T : List Bool)
    (hdom : ((balanceWith bundleSort4 B.first.Λ.bim.r B'.second.Λ.bim.l ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort4 × strType q T) ((shoreFamily M).Tup bundleSort4 × strType q T) ℂ)).submatrix
              (Equiv.prodAssoc B.first.Λ.L B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)).symm (Equiv.prodAssoc B.first.Λ.L B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)).symm *
            ((1 : Matrix B.first.Λ.L B.first.Λ.L ℂ) ⊗ₖ balanceWith bundleSort4 B'.second.Λ.bim.r (adjLeft (Y := strType q T)
              (shoreFamily M) bundleSort4))) * pairStrIso M xfer roots conj keep positive d B B' T =
        pairStrIso M xfer roots conj keep positive d B B' T)
    (hF2 : ((1 : Matrix B'.second.Λ.L B'.second.Λ.L ℂ) ⊗ₖ B.first.R T).submatrix (Equiv.prodAssoc B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T) B.first.Λ.L) (Equiv.prodAssoc B'.second.Λ.L B.first.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)) *
        (pairStrIsoSwap M xfer roots conj keep positive d B B' T).submatrix (Equiv.prodAssoc B'.second.Λ.L B.first.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T)) id =
      (pairTripleIso M xfer roots conj keep positive d B B' T).submatrix (Equiv.prodAssoc B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T) B.first.Λ.L) id *
        ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ bundlePassB M xfer roots conj keep positive d B T))
    (hF3 : (B'.second.R T ⊗ₖ (1 : Matrix B.first.Λ.L B.first.Λ.L ℂ)).submatrix (Equiv.prodAssoc ((shoreFamily M).Tup bundleSort4 × strType q T) B'.second.Λ.L B.first.Λ.L).symm id *
        (pairTripleIso M xfer roots conj keep positive d B B' T).submatrix (Equiv.prodAssoc B'.second.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T) B.first.Λ.L) id =
      pairStrIsoLeft M xfer roots conj keep positive d B B' T *
        (bundlePassB M xfer roots conj keep positive d B' T ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix (Equiv.prodAssoc (strType q T) B'.L B.L).symm
          (Equiv.prodAssoc B'.L (strType q T) B.L).symm)
    (K5 : Matrix (B.first.Λ.L × (((shoreFamily M).Tup bundleSort4 × strType q T) × B'.second.Λ.L)) (B.L × (strType q T × B'.L)) ℂ)
    (hG1 : ((1 : Matrix B.first.Λ.L B.first.Λ.L ℂ) ⊗ₖ B'.second.R T) * pairStrIso M xfer roots conj keep positive d B B' T =
      K5 * ((1 : Matrix B.L B.L ℂ) ⊗ₖ bundlePassB M xfer roots conj keep positive d B' T))
    (hG2 : (B.first.R T ⊗ₖ (1 : Matrix B'.second.Λ.L B'.second.Λ.L ℂ)).submatrix (Equiv.prodAssoc ((shoreFamily M).Tup bundleSort4 × strType q T) B.first.Λ.L B'.second.Λ.L).symm (Equiv.prodAssoc B.first.Λ.L ((shoreFamily M).Tup bundleSort4 × strType q T) B'.second.Λ.L).symm *
        K5 = strIsoLeft bundleSort4 ((shoreKindCharts M).strCarrier T) B.first.Λ.bim.l (pairIsoL M xfer roots conj keep positive d B B') *
        (bundlePassB M xfer roots conj keep positive d B T ⊗ₖ (1 : Matrix B'.L B'.L ℂ)).submatrix (Equiv.prodAssoc (strType q T) B.L B'.L).symm
          (Equiv.prodAssoc B.L (strType q T) B'.L).symm)
    (hK4 : (pairStrIsoLeft M xfer roots conj keep positive d B B' T)ᴴ * pairStrIsoLeft M xfer roots conj keep positive d B B' T = 1) :
    (bundlePassB M xfer roots conj keep positive d B' T ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix (Equiv.prodAssoc (strType q T) B'.L B.L).symm
        (Equiv.prodAssoc B'.L (strType q T) B.L).symm *
      ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ bundlePassB M xfer roots conj keep positive d B T) *
      ((bundleCrossB M xfer roots conj keep positive d B B') ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)).submatrix (Equiv.prodAssoc B'.L B.L (strType q T)).symm
        (Equiv.prodAssoc B.L B'.L (strType q T)).symm =
    ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ bundleCrossB M xfer roots conj keep positive d B B') *
      (bundlePassB M xfer roots conj keep positive d B T ⊗ₖ (1 : Matrix B'.L B'.L ℂ)).submatrix (Equiv.prodAssoc (strType q T) B.L B'.L).symm
        (Equiv.prodAssoc B.L (strType q T) B'.L).symm *
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ bundlePassB M xfer roots conj keep positive d B' T)  := by
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  obtain ⟨hcR, hc_l, hJ'⟩ := bundleCrossL_hyps M xfer roots conj keep positive d B B' lxfer
  have hex := Corner.bothSides_lifts_exist M xfer roots conj keep positive d hR hC (pairPlace₂ M hpc)
  obtain ⟨Yw⟩ := hex.2 B'.X.word
  obtain ⟨il, hil⟩ := isLiftOf_incl_exists xfer conj keep (pairPlace₂ M hpc) B'.second Yw
  have hrd := Corner.bothSides_stringReadout M xfer roots conj keep positive d (pairPlace₂ M hpc) hex.2
  have hrng := Corner.bothSides_realisation_range M xfer roots conj keep positive d (pairPlace₂ M hpc) hR hC
    B'.second Yw il (pairPlace₂ M hpc) hrd hil
  have hyb := Corner.bothSides_liftYB M xfer roots conj keep positive d hR hC lxfer (pairPlace₁ M hpc)
    (pairPlace₂ M hpc) B.first B'.second hrng.2.1 T
  exact bundle_yb_of M xfer roots conj keep positive d B B' T hcR hc_l hJ' hyb hdom hF2 hF3 K5 hG1 hG2 hK4

/-- **Lemma 15.57, the passage of one bundle through another is natural for the lifted maps of `𝔉₀`** in the first
argument: for a map `f : X → X₁` of `𝔉₀`, with its lift `f̲` on the bundles and its lift `F` at the first numbers of
`𝒪 ⊗ 𝒪'`, if `J_{X,Y}` and `J_{Y,X}` carry `f̲` to `F`, then `R̲_{X₁,Y} (f̲ ⊗ 1) = (1 ⊗ f̲) R̲_{X,Y}`. -/
theorem bundleCrossB_natural (lxfer : LocalToFine D period M.X hl hr)
    (B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {f : Matrix B₁.X.Xo B.X.Xo ℂ} (hf : F0Map B.X B₁.X f)
    (fl : Matrix B₁.L B.L ℂ) (Fm : Matrix B₁.first.Λ.L B.first.Λ.L ℂ) (hF : IsLiftOf B.first B₁.first f Fm)
    (hJ : pairIsoL M xfer roots conj keep positive d B₁ B' * (fl ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) =
      (Fm ⊗ₖ (1 : Matrix B'.second.Λ.L B'.second.Λ.L ℂ)) * pairIsoL M xfer roots conj keep positive d B B')
    (hJ' : ((1 : Matrix B'.second.Λ.L B'.second.Λ.L ℂ) ⊗ₖ Fm) * pairIsoSwapL M xfer roots conj keep positive d B B' =
      pairIsoSwapL M xfer roots conj keep positive d B₁ B' * ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ fl)) :
    bundleCrossB M xfer roots conj keep positive d B₁ B' * (fl ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) =
      ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ fl) * bundleCrossB M xfer roots conj keep positive d B B' := by
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  obtain ⟨-, -, hr⟩ := bundleCrossL_hyps M xfer roots conj keep positive d B B' lxfer
  obtain ⟨hn, -⟩ := bundlePairIso_spec M xfer roots conj keep positive d B' B₁
  have hex := Corner.bothSides_lifts_exist M xfer roots conj keep positive d hR hC (pairPlace₂ M hpc)
  obtain ⟨Yw⟩ := hex.2 B'.X.word
  obtain ⟨il, hil⟩ := isLiftOf_incl_exists xfer conj keep (pairPlace₂ M hpc) B'.second Yw
  have hrd := Corner.bothSides_stringReadout M xfer roots conj keep positive d (pairPlace₂ M hpc) hex.2
  have hrng := Corner.bothSides_realisation_range M xfer roots conj keep positive d (pairPlace₂ M hpc) hR hC
    B'.second Yw il (pairPlace₂ M hpc) hrd hil
  have hnat := (Corner.bothSides_liftNatural_yb M xfer roots conj keep positive d hR hC lxfer (pairPlace₁ M hpc)
    (pairPlace₂ M hpc) B.first B₁.first B'.second).1 hrng.2.1 f Fm
    ((F0Map.reindex_iff _).2 hf) hF
  exact compress_natural_pair _ _ _ _ _ _ Fm fl hJ hJ' hnat hr hn

end SymPlGH.Paper.Section15Steps
