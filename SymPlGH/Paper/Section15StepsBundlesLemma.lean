module

public import SymPlGH.Paper.Section15StepsBundlesPairNatural
public import SymPlGH.Paper.Section15StepsBundlesCodeYB
public import SymPlGH.Paper.Section15StepsBundlesCoarseNatural
public import SymPlGH.Paper.Section15StepsBundlesCoarseCrossYBAssembly
public import SymPlGH.Paper.Section15StepsBundlesPairRealised
public import SymPlGH.Paper.Section15StepsBundlesThreeYB

/-!
# Section 15.11, Lemma 15.57 ((11b) The bundle)

The bundle `X̲` of an object `X` of grade zero is its lift over `𝒪 = 𝒞_L ⊗ 𝒞_R` at the place of `𝒪`, on the range of
an isometry onto the projection of the lift (`BundleData`). Lemma 15.57 states that the bundle is a wire; that it passes
every string of legs by a realisable unitary `R̲_{X,T}`, made letter by letter; that the coarse label wires pass it; that
two bundles pass each other by a realisable unitary `R̲_{X,Y}` with `R̲_{Y,X} R̲_{X,Y} = 1`; and that, with the lifts
`f̲` of the maps of `𝔉₀`, the bundles and the coarse label wires are a symmetric calculus of ordinary wires (the
definition of Section 13, signed coordinates) whose closed diagrams are numbers and every wire of which passes every
leg, with the Yang–Baxter relation. The symmetric calculus is stated by its generating data: the wires are the bundles
and the coarse label wires; the passages are `R̲_{X,Y}`, `R̲_{X,T}`, the passages `τ_b` of the coarse label wires
through the bundles, and those of the coarse label wires through the legs and through one another (carriers of the
coarse codes); each is unitary, with `P^* = P^{-1} = P_{X'X}`; each commutes with the maps `f̲`; they satisfy the
Yang–Baxter relation; and the maps of the empty string are the numbers.

* `bundles_lemma`: **Lemma 15.57**.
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

/-- **The passage of a string of legs through a bundle**, `R̲_{T,X}`. -/
noncomputable abbrev bundleLegPass (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) hpc) (T : List Bool) : Matrix (B.L × strType q T) (strType q T × B.L) ℂ :=
  (bundlePassB M xfer roots conj keep positive d B T)ᴴ

/-- **The passage of a bundle through the coarse label wire of the kind `b`.** -/
noncomputable abbrev bundleCodePass (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) hpc) (b : Bool) :
    Matrix ((shoreFamily M).Tup ![b] × B.L) (B.L × (shoreFamily M).Tup ![b]) ℂ :=
  (bundleTau M xfer roots conj keep positive d hpc B.X B.i b)ᴴ

/-- **Lemma 15.57 ((11b) The bundle).** For the objects `X` of grade zero, with their bundles `X̲` (the lifts over
`𝒪 = 𝒞_L ⊗ 𝒞_R` at the place of `𝒪`):
(i) each bundle is a wire passing every string of legs by a realisable unitary `R̲_{X,T}`, made letter by letter and
commuting with the lifts `f̲` of the maps of `𝔉₀`; the coarse label wires pass it by realisable unitaries `τ_b`
satisfying the conditions (13.passage), the passages of a carrier of the coarse codes, and the left actions of the
coarse label wires are natural for them;
(ii) two bundles pass each other by a realisable unitary `R̲_{X,Y}` with `R̲_{Y,X} R̲_{X,Y} = 1`;
(iii) the passages `R̲_{X,Y}` and `τ_b` commute with the maps `f̲` (in both arguments);
(iv) the Yang–Baxter relation holds for two bundles and a string of legs, and for a coarse label wire, a bundle and a
string of legs;
(v) the coarse label wires pass every string of legs by unitaries (the carrier of the legs);
(vi) the passages are inverse to the reverse passages, which are their adjoints: `R̲_{Y,X} = R̲_{X,Y}^*`, the legs
pass a bundle by `R̲_{T,X} = R̲_{X,T}^* = R̲_{X,T}^{-1}`, a bundle passes the coarse label wires by `τ_b^* = τ_b^{-1}`;
(vii) the Yang–Baxter relations of two coarse label wires with a bundle, with a string of legs, and of three coarse
label wires; the passage of a coarse label wire through a string of legs is the passage of the carrier of the legs;
the Yang–Baxter relations of two bundles and a coarse label wire, and of three bundles;
(viii) the maps of the empty string are the numbers. -/
theorem bundles_lemma (lxfer : LocalToFine D period M.X hl hr) :
    (∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) hpc,
        Corner.bundle_strings_statement M xfer roots conj keep positive d hpc
            (bundleLift M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii) ∧
          (∀ b : Bool,
            (bundleTau M xfer roots conj keep positive d hpc B.X B.i b * (bundleTau M xfer roots conj keep positive d hpc B.X B.i b)ᴴ = 1 ∧
              (bundleTau M xfer roots conj keep positive d hpc B.X B.i b)ᴴ * bundleTau M xfer roots conj keep positive d hpc B.X B.i b = 1) ∧
            (MatrixPassNatural unitCarrierPassage (bundleTau M xfer roots conj keep positive d hpc B.X B.i b)
                (furtherUnitCol ((shoreFamily M).Tup ![b])) ∧
              MatrixPassNatural (successiveCablePassage (bundleTau M xfer roots conj keep positive d hpc B.X B.i b)
                  (bundleTau M xfer roots conj keep positive d hpc B.X B.i b))
                (bundleTau M xfer roots conj keep positive d hpc B.X B.i b) ((shoreFamily M).frameMul ![b])) ∧
            (((shoreKindCharts M).listChart ![b]).tensor (((shoreKindCharts M).listChart bundleSort).tensor
                ((shoreKindCharts M).legString (realPow (wordLen B.X.word))))).Realisable
              ((((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString (realPow (wordLen B.X.word)))).tensor
                ((shoreKindCharts M).listChart ![b]))
              (((bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii) ⊗ₖ
                  (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) *
                bundleTau M xfer roots conj keep positive d hpc B.X B.i b *
                ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ
                  (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii)ᴴ)) ∧
            bundleTau M xfer roots conj keep positive d hpc B.X B.i b =
              ((bundleCarrierOf M xfer roots conj keep positive d (n := 0) bundleSort hpc B.X
                  ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) B.i B.hi B.hii).pass b).submatrix
                (Prod.map id (oneTupEquiv b)) (Prod.map (oneTupEquiv b) id)) ∧
          Carrier.Hom (((shoreFamily M).lineCarrier false).tensor
              (bundleCarrierOf M xfer roots conj keep positive d (n := 0) bundleSort hpc B.X
                ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) B.i B.hi B.hii))
            (bundleCarrierOf M xfer roots conj keep positive d (n := 0) bundleSort hpc B.X
              ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) B.i B.hi B.hii)
            (labelAct (coarseActL (bundleLift M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii).Λ.bim)) ∧
          Carrier.Hom (((shoreFamily M).lineCarrier true).tensor
              (bundleCarrierOf M xfer roots conj keep positive d (n := 0) bundleSort hpc B.X
                ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) B.i B.hi B.hii))
            (bundleCarrierOf M xfer roots conj keep positive d (n := 0) bundleSort hpc B.X
              ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) B.i B.hi B.hii)
            (labelAct (coarseActR (bundleLift M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii).Λ.bim))) ∧
    (∀ B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) hpc,
      ((bundleCross M xfer roots conj keep positive d B B')ᴴ * bundleCross M xfer roots conj keep positive d B B' = 1 ∧
        bundleCross M xfer roots conj keep positive d B B' * (bundleCross M xfer roots conj keep positive d B B')ᴴ = 1) ∧
      bundleCross M xfer roots conj keep positive d B' B * bundleCross M xfer roots conj keep positive d B B' = 1 ∧
      (WordChart.tensor (WordChart.tensor (KindCharts.listChart (shoreKindCharts M) bundleSort) (KindCharts.legString (shoreKindCharts M) (realPow (wordLen B.X.word))))
          (WordChart.tensor (KindCharts.listChart (shoreKindCharts M) bundleSort) (KindCharts.legString (shoreKindCharts M) (realPow (wordLen B'.X.word))))).Realisable
        (WordChart.tensor (WordChart.tensor (KindCharts.listChart (shoreKindCharts M) bundleSort) (KindCharts.legString (shoreKindCharts M) (realPow (wordLen B'.X.word))))
          (WordChart.tensor (KindCharts.listChart (shoreKindCharts M) bundleSort) (KindCharts.legString (shoreKindCharts M) (realPow (wordLen B.X.word)))))
        ((((placeScale pair B.X.word * placeScale pair B'.X.word : ℝ) : ℂ)⁻¹) •
          ((bundleReal M xfer roots conj keep positive d hpc B'.X B'.i B'.hi B'.hii ⊗ₖ
              bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii) *
            bundleCross M xfer roots conj keep positive d B B' *
            (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii ⊗ₖ
              bundleReal M xfer roots conj keep positive d hpc B'.X B'.i B'.hi B'.hii)ᴴ))) ∧
    (∀ (B B' B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) hpc) {f : Matrix B₁.X.Xo B.X.Xo ℂ}, F0Map B.X B₁.X f → ∀ fl : Matrix B₁.L B.L ℂ,
      IsLiftOf B.base B₁.base f fl →
      bundleCrossB M xfer roots conj keep positive d B₁ B' * (fl ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) =
        ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ fl) * bundleCrossB M xfer roots conj keep positive d B B') ∧
    (∀ (B B' B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) hpc) {g : Matrix B₁.X.Xo B'.X.Xo ℂ}, F0Map B'.X B₁.X g → ∀ gl : Matrix B₁.L B'.L ℂ,
      IsLiftOf B'.base B₁.base g gl →
      bundleCrossB M xfer roots conj keep positive d B B₁ * ((1 : Matrix B.L B.L ℂ) ⊗ₖ gl) =
        (gl ⊗ₖ (1 : Matrix B.L B.L ℂ)) * bundleCrossB M xfer roots conj keep positive d B B') ∧
    (∀ (B B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) hpc) {f : Matrix B₁.X.Xo B.X.Xo ℂ}, F0Map B.X B₁.X f → ∀ fl : Matrix B₁.L B.L ℂ,
      IsLiftOf (bundleLift M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii)
        (bundleLift M xfer roots conj keep positive d hpc B₁.X B₁.i B₁.hi B₁.hii) f fl → ∀ b : Bool,
      bundleTau M xfer roots conj keep positive d hpc B₁.X B₁.i b *
          ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ fl) =
        (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) *
          bundleTau M xfer roots conj keep positive d hpc B.X B.i b) ∧
    (∀ (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) hpc) (T : List Bool),
          (bundlePassB M xfer roots conj keep positive d B' T ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
              (Equiv.prodAssoc (strType q T) B'.L B.L).symm (Equiv.prodAssoc B'.L (strType q T) B.L).symm *
            ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ bundlePassB M xfer roots conj keep positive d B T) *
            ((bundleCrossB M xfer roots conj keep positive d B B') ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)).submatrix
              (Equiv.prodAssoc B'.L B.L (strType q T)).symm (Equiv.prodAssoc B.L B'.L (strType q T)).symm =
          ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ bundleCrossB M xfer roots conj keep positive d B B') *
            (bundlePassB M xfer roots conj keep positive d B T ⊗ₖ (1 : Matrix B'.L B'.L ℂ)).submatrix
              (Equiv.prodAssoc (strType q T) B.L B'.L).symm (Equiv.prodAssoc B.L (strType q T) B'.L).symm *
            ((1 : Matrix B.L B.L ℂ) ⊗ₖ bundlePassB M xfer roots conj keep positive d B' T)) ∧
    (∀ (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) hpc) (b : Bool) (T : List Bool),
          (((show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) ⊗ₖ
                (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) *
              ((1 : Matrix B.L B.L ℂ) ⊗ₖ (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) ![b]).submatrix
                (Equiv.prodAssoc B.L (strType q T) ((shoreFamily M).Tup ![b]))
                (Equiv.prodAssoc B.L ((shoreFamily M).Tup ![b]) (strType q T)) *
              (bundleTau M xfer roots conj keep positive d hpc B.X B.i b ⊗ₖ
                (1 : Matrix (strType q T) (strType q T) ℂ))).submatrix
              (Equiv.prodAssoc (strType q T) B.L ((shoreFamily M).Tup ![b])).symm
              (Equiv.prodAssoc ((shoreFamily M).Tup ![b]) B.L (strType q T)).symm =
            ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ bundleTau M xfer roots conj keep positive d hpc B.X B.i b) *
              ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) ![b] ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
                (Equiv.prodAssoc (strType q T) ((shoreFamily M).Tup ![b]) B.L).symm
                (Equiv.prodAssoc ((shoreFamily M).Tup ![b]) (strType q T) B.L).symm *
              ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ
                (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T))) ∧
    (∀ (b : Bool) (T : List Bool),
      (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) ![b] *
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) ![b])ᴴ = 1 ∧
        ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) ![b])ᴴ *
          (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) ![b] = 1) ∧
    (∀ B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) hpc,
      bundleCross M xfer roots conj keep positive d B' B = (bundleCross M xfer roots conj keep positive d B B')ᴴ) ∧
    (∀ (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) hpc) (T : List Bool),
      bundleLegPass M xfer roots conj keep positive d hpc B T * bundlePassB M xfer roots conj keep positive d B T = 1 ∧
        bundlePassB M xfer roots conj keep positive d B T * bundleLegPass M xfer roots conj keep positive d hpc B T = 1 ∧
        bundleLegPass M xfer roots conj keep positive d hpc B T = (bundlePassB M xfer roots conj keep positive d B T)ᴴ) ∧
    (∀ (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) hpc) (b : Bool),
      bundleCodePass M xfer roots conj keep positive d hpc B b * bundleTau M xfer roots conj keep positive d hpc B.X B.i b = 1 ∧
        bundleTau M xfer roots conj keep positive d hpc B.X B.i b * bundleCodePass M xfer roots conj keep positive d hpc B b = 1 ∧
        bundleCodePass M xfer roots conj keep positive d hpc B b = (bundleTau M xfer roots conj keep positive d hpc B.X B.i b)ᴴ) ∧
    (∀ (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) hpc) (b b' : Bool),
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ (shoreFamily M).cross b b') *
          firstTwoProbeMatrix ((shoreFamily M).X b') ((bundleCarrierOf M xfer roots conj keep positive d (n := 0) bundleSort hpc B.X
          ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) B.i B.hi B.hii).pass b) *
          ((1 : Matrix ((shoreFamily M).X b) ((shoreFamily M).X b) ℂ) ⊗ₖ (bundleCarrierOf M xfer roots conj keep positive d (n := 0) bundleSort hpc B.X
          ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) B.i B.hi B.hii).pass b') =
        firstTwoProbeMatrix ((shoreFamily M).X b) ((bundleCarrierOf M xfer roots conj keep positive d (n := 0) bundleSort hpc B.X
          ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) B.i B.hi B.hii).pass b') *
          ((1 : Matrix ((shoreFamily M).X b') ((shoreFamily M).X b') ℂ) ⊗ₖ (bundleCarrierOf M xfer roots conj keep positive d (n := 0) bundleSort hpc B.X
          ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) B.i B.hi B.hii).pass b) *
          firstTwoProbeMatrix B.L ((shoreFamily M).cross b b')) ∧
    (∀ (T : List Bool) (b b' : Bool),
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ (shoreFamily M).cross b b') *
          firstTwoProbeMatrix ((shoreFamily M).X b') (((shoreKindCharts M).strCarrier T).pass b) *
          ((1 : Matrix ((shoreFamily M).X b) ((shoreFamily M).X b) ℂ) ⊗ₖ ((shoreKindCharts M).strCarrier T).pass b') =
        firstTwoProbeMatrix ((shoreFamily M).X b) (((shoreKindCharts M).strCarrier T).pass b') *
          ((1 : Matrix ((shoreFamily M).X b') ((shoreFamily M).X b') ℂ) ⊗ₖ ((shoreKindCharts M).strCarrier T).pass b) *
          firstTwoProbeMatrix (strType q T) ((shoreFamily M).cross b b')) ∧
    (∀ b b' b'' : Bool,
      ((1 : Matrix ((shoreFamily M).X b'') ((shoreFamily M).X b'') ℂ) ⊗ₖ (shoreFamily M).cross b b') *
          firstTwoProbeMatrix ((shoreFamily M).X b') ((shoreFamily M).cross b b'') *
          ((1 : Matrix ((shoreFamily M).X b) ((shoreFamily M).X b) ℂ) ⊗ₖ (shoreFamily M).cross b' b'') =
        firstTwoProbeMatrix ((shoreFamily M).X b) ((shoreFamily M).cross b' b'') *
          ((1 : Matrix ((shoreFamily M).X b') ((shoreFamily M).X b') ℂ) ⊗ₖ (shoreFamily M).cross b b'') *
          firstTwoProbeMatrix ((shoreFamily M).X b'') ((shoreFamily M).cross b b')) ∧
    (∀ (b : Bool) (T : List Bool),
      (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) ![b] =
        (((shoreKindCharts M).strCarrier T).pass b).submatrix (Prod.map id (oneTupEquiv b))
          (Prod.map (oneTupEquiv b) id)) ∧
    (∀ (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) hpc) (b : Bool),
      ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ bundleTau M xfer roots conj keep positive d hpc B.X B.i b).submatrix
          (Equiv.prodAssoc B'.L B.L ((shoreFamily M).Tup ![b])) id *
        (bundleTau M xfer roots conj keep positive d hpc B'.X B'.i b ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
          (Equiv.prodAssoc B'.L ((shoreFamily M).Tup ![b]) B.L).symm
          (Equiv.prodAssoc ((shoreFamily M).Tup ![b]) B'.L B.L).symm *
        ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ
          bundleCross M xfer roots conj keep positive d B B') =
      (bundleCross M xfer roots conj keep positive d B B' ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ bundleTau M xfer roots conj keep positive d hpc B'.X B'.i b).submatrix
          (Equiv.prodAssoc B.L B'.L ((shoreFamily M).Tup ![b])) id *
        (bundleTau M xfer roots conj keep positive d hpc B.X B.i b ⊗ₖ (1 : Matrix B'.L B'.L ℂ)).submatrix
          (Equiv.prodAssoc B.L ((shoreFamily M).Tup ![b]) B'.L).symm
          (Equiv.prodAssoc ((shoreFamily M).Tup ![b]) B.L B'.L).symm) ∧
    (∀ B B' B'' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) hpc,
      (bundleCross M xfer roots conj keep positive d B' B'' ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
          (Equiv.prodAssoc B''.L B'.L B.L).symm (Equiv.prodAssoc B'.L B''.L B.L).symm *
        ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ bundleCross M xfer roots conj keep positive d B B'') *
        (bundleCross M xfer roots conj keep positive d B B' ⊗ₖ (1 : Matrix B''.L B''.L ℂ)).submatrix
          (Equiv.prodAssoc B'.L B.L B''.L).symm (Equiv.prodAssoc B.L B'.L B''.L).symm =
      ((1 : Matrix B''.L B''.L ℂ) ⊗ₖ bundleCross M xfer roots conj keep positive d B B') *
        (bundleCross M xfer roots conj keep positive d B B'' ⊗ₖ (1 : Matrix B'.L B'.L ℂ)).submatrix
          (Equiv.prodAssoc B''.L B.L B'.L).symm (Equiv.prodAssoc B.L B''.L B'.L).symm *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ bundleCross M xfer roots conj keep positive d B' B'')) ∧
    (∀ z : Matrix Unit Unit ℂ, z = z () () • (1 : Matrix Unit Unit ℂ)) :=
  ⟨fun B => bundle_wire_coarse M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii,
    fun B B' => ⟨Corner.bundleCross_unitary M xfer roots conj keep positive d B B' lxfer,
      Corner.bundleCross_inverse M xfer roots conj keep positive d B B' lxfer,
      (Corner.bundleCross_realisable M xfer roots conj keep positive d B B' lxfer).2⟩,
    fun B B' B₁ _ hf fl hfl => bundleCross_natural M xfer roots conj keep positive d B B' B₁ lxfer hf fl hfl,
    fun B B' B₁ _ hg gl hgl => bundleCross_natural_right M xfer roots conj keep positive d B B' B₁ lxfer hg gl hgl,
    fun B B₁ _ hf fl hfl b => bundleTau_natural M xfer roots conj keep positive d hpc B.X B₁.X B.i B.hi B.hii
      B₁.i B₁.hi B₁.hii hf fl hfl b,
    fun B B' T => bundle_yb M xfer roots conj keep positive d B B' lxfer T,
    fun B b T => bundleCode_yb M xfer roots conj keep positive d B b T,
    fun b T => CodeFamily.cablePass_unitary (fun i => ((shoreKindCharts M).strCarrier T).pass (![b] i))
      (fun i => ((shoreKindCharts M).strCarrier T).magic _),
    fun B B' => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := (⟨Corner.bundleCross_unitary M xfer roots conj keep positive d B B' lxfer,
        Corner.bundleCross_inverse M xfer roots conj keep positive d B B' lxfer⟩ :
        ((bundleCross M xfer roots conj keep positive d B B')ᴴ * bundleCross M xfer roots conj keep positive d B B' = 1 ∧
          bundleCross M xfer roots conj keep positive d B B' * (bundleCross M xfer roots conj keep positive d B B')ᴴ = 1) ∧
        bundleCross M xfer roots conj keep positive d B' B * bundleCross M xfer roots conj keep positive d B B' = 1)
      calc bundleCross M xfer roots conj keep positive d B' B
          = bundleCross M xfer roots conj keep positive d B' B *
              (bundleCross M xfer roots conj keep positive d B B' * (bundleCross M xfer roots conj keep positive d B B')ᴴ) := by
            rw [h2, Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc, h3, Matrix.one_mul],
    fun B T => by
      have h := (bundle_wire_coarse M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii).1.2.1 T
      exact ⟨h.1, h.2, rfl⟩,
    fun B b => by
      have h := ((bundle_wire_coarse M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii).2.1 b).1
      exact ⟨h.2, h.1, rfl⟩,
    fun B b b' => (probeHalfBraid_iff_matrices _ _ _).1 ((bundleCarrierOf M xfer roots conj keep positive d (n := 0) bundleSort hpc B.X
          ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) B.i B.hi B.hii).braid b b'),
    fun T b b' => (probeHalfBraid_iff_matrices _ _ _).1 (((shoreKindCharts M).strCarrier T).braid b b'),
    fun b b' b'' => (probeHalfBraid_iff_matrices _ _ _).1 ((shoreFamily M).braid b b' b''),
    fun b T => framePassage_one (F := shoreFamily M) _ b,
    fun B B' b => bundleCross_code_yb M xfer roots conj keep positive d B B' lxfer b,
    fun B B' B'' => bundle_yb_three M xfer roots conj keep positive d B B' B'' lxfer,
    fun z => by ext ⟨⟩ ⟨⟩; simp⟩

end SymPlGH.Paper.Section15Steps
