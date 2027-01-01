module

public import SymPlGH.Paper.Section15EqualLabelsPrintedUnit

/-!
# Lemma 15.58 ((11c) Equal labels, and products), with clause (vi) as printed

`Corner.equalLabels_lemma_printed`: the clauses of `Corner.equalLabels_lemma`, with clause (vi) in full: the map
`α ↦ α · u̲` commutes with all the passages of the bundle, through the strings of legs, through the bundles and through
the coarse label wires.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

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

namespace Corner

/-- **Lemma 15.58 ((11c) Equal labels, and products), as printed.** Clauses (i) to (v) of `equalLabels_lemma`, and
clause (vi) in full: for a product `m` with the unit `u`, `α ↦ α · u̲ = a(α)`, `a = f̲ u_∅`, is a homomorphism for the
entrywise product of `𝒪` and for `m̲`, carrying `𝟙` to `u̲`; the two actions of `α` on the bundle are the
multiplications by `α · u̲` from the left and from the right; and `a` commutes with the passages, through the strings of
legs (`R̲_{X,T} (a(α) ⊗ t) = (1 ⊗ a)(c_T (α ⊗ t))`), through the bundles (`R̲_{X,Z} (a(α) ⊗ y) = (1 ⊗ a)(τ_Z (α ⊗ y))`,
`τ_Z` the passage of the coarse numbers through `Z̲`) and through the coarse label wires
(`c_b (a(α) ⊗ y) = (1 ⊗ a)(c_{𝒪,b} (α ⊗ y))`, `c_{𝒪,b}` the passage of the coarse numbers through `𝒞_b`). -/
theorem equalLabels_lemma_printed (lxfer : LocalToFine D period M.X hl hr) :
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
      ∀ {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ}, (∃ c : ℂ, c ≠ 0 ∧ F0Map (B.juxt B).X B.X (c • m)) →
      ∀ ml : Matrix B.L (B.juxt B).L ℂ, IsLiftOf (B.juxt B).base B.base m ml →
        (∀ c : ℂ, F0Map (B.juxt B).X B.X (c • m) →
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
      (∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • f)) →
      ∀ fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ,
        IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base f fl →
        (∀ c : ℂ, F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • f) →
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
      ∀ {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ}, (∃ c : ℂ, c ≠ 0 ∧ F0Map (B.juxt B).X B.X (c • m)) →
      ∀ ml : Matrix B.L (B.juxt B).L ℂ, IsLiftOf (B.juxt B).base B.base m ml →
      ∀ {u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ},
        (∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • u)) →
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
        (∀ (α : (shoreFamily M).Tup bundleSort → ℂ) (x : B.L → ℂ),
          (ml * Uᴴ) *ᵥ (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.1 * x p.2) =
              B.base.Λ.bim.l α *ᵥ x ∧
            (ml * Uᴴ) *ᵥ (fun p => x p.1 * ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.2) =
              B.base.Λ.bim.r α *ᵥ x) ∧
        -- `α ↦ α · u̲` commutes with the passages: through the strings of legs,
        (∀ (T : List Bool) (α : (shoreFamily M).Tup bundleSort → ℂ) (t : strType q T → ℂ),
          bundlePassB M xfer roots conj keep positive d B T *ᵥ (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.1 * t p.2) =
            ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ (fl * unitBundleLift M xfer roots conj keep positive d hpc)) *ᵥ
              ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort *ᵥ fun p => α p.1 * t p.2)) ∧
        -- through the bundles,
        (∀ (Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
            (positive := positive) (d := d) hpc) (α : (shoreFamily M).Tup bundleSort → ℂ) (y : Z.L → ℂ),
          bundleCross M xfer roots conj keep positive d B Z *ᵥ (fun q => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) q.1 * y q.2) =
            ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ (fl * unitBundleLift M xfer roots conj keep positive d hpc)) *ᵥ
              (bundleTauPair M xfer roots conj keep positive d Z *ᵥ fun q => α q.1 * y q.2)) ∧
        -- and through the coarse label wires
        ∀ (b : Bool) (α : (shoreFamily M).Tup bundleSort → ℂ) (y : (shoreFamily M).Tup ![b] → ℂ),
          bundleCodePass M xfer roots conj keep positive d hpc B b *ᵥ (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.1 * y p.2) =
            ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ (fl * unitBundleLift M xfer roots conj keep positive d hpc)) *ᵥ
              ((shoreFamily M).framePassage (tupCarrier (shoreFamily M) ![b]) bundleSort *ᵥ fun p => α p.1 * y p.2)) := by
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := equalLabels_lemma_core M xfer roots conj keep positive d hpc lxfer
  refine ⟨i1, i2, i3, i4, i5, fun B U hU m hm ml hml u hu fl hfl hleft hright => ⟨(i6 B U hU hm ml hml hu fl hfl hleft
    hright).1, (i6 B U hU hm ml hml hu fl hfl hleft hright).2, fun T α t => ?_, fun Z α y =>
      bundleUnitMap_cross M xfer roots conj keep positive d hpc lxfer B Z hu fl hfl α y,
    fun b α y => bundleUnitMap_codePass M xfer roots conj keep positive d hpc lxfer B hu fl hfl b α y⟩⟩
  exact (bundleUnit_passes_smul M xfer roots conj keep positive d hpc lxfer B B hu fl hfl).1 T α t

/-- **Lemma 15.58 ((11c) Equal labels, and products).** The printed statement: `equalLabels_lemma_printed`. -/
alias equalLabels_lemma := equalLabels_lemma_printed

end Corner

end SymPlGH.Paper.Section15Steps
