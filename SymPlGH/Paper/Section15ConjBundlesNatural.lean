module

public import SymPlGH.Paper.Section15ConjLongerLists
public import SymPlGH.Paper.Section15ConjLiftCross
public import SymPlGH.Paper.Section15StepsBundlesCoarseNatural
public import SymPlGH.Paper.Section15StepsBundlesPairNatural
public import SymPlGH.Paper.Section15StepsBundlesProductNatural
public import SymPlGH.Paper.Section15StepsBundlesUnitObject
public import SymPlGH.Paper.Section15StepsBundlesLemma

/-!
# Section 15.11, Lemmas 15.57, 15.58 and 15.66: the bundles are natural for the maps with the conjugate passages

Lemma 15.57 ((11b) The bundle) and the parts of Lemma 15.58 on the passages, with the lifted maps of `𝔉₀` read for
the maps of `F0MapC` (the maps of `𝔉₀` with the conjugate passages `ū` of Step 1, Lemma 15.66):

* `longTau_naturalC`, `bundleTau_naturalC`: the passages `τ_b` of the coarse codes through the bundles;
* `bundleCrossB_naturalC`, `bundleCross_naturalC`, `bundleCross_natural_rightC`: the passage of one bundle through
  another, in either argument;
* `Corner.bundle_strings_statementC`, `Corner.bundle_stringsC`: the bundle and its passages through the strings of legs;
* `bundles_lemmaC`: **Lemma 15.57** for the maps of `F0MapC`;
* `bundleCross_natural_juxtC`, `bundleCross_productMapC`: (15.abstractpass) for a bundled map out of `X ⊗ Y`;
* `bundleUnit_passesC`: the unit of a bundle passes the legs and the bundles.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Coarse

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
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin (Pt + 1) → Bool) {pc : (shoreFamily M).Tup s → ℂ}

/-- **The passage `τ` of the further lists through the lift is natural for the lifted maps of `F0MapC`**: for a map
`f : X → X₁` of `F0MapC` with its lift `f^♮` over `𝒩`, `τ_{X₁} (1 ⊗ f^♮) = (f^♮ ⊗ 1) τ_X`. -/
theorem longTau_naturalC (hpc : IsPlace M s pc)
    (X X₁ : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    {L L₁ : Type} [Fintype L] [DecidableEq L] [Fintype L₁] [DecidableEq L₁]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass []))
    (i₁ : Matrix (X₁.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L₁ ℂ)
    (hi₁ : i₁ᴴ * i₁ = 1)
    (hii₁ : i₁ * i₁ᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X₁.pass []))
    {f : Matrix X₁.Xo X.Xo ℂ} (hf : F0MapC X X₁ f) (fl : Matrix L₁ L ℂ)
    (hfl : IsLiftOf (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii)
      (longerBaseLift M xfer roots conj keep positive d s hpc X₁ i₁ hi₁ hii₁) f fl) :
    longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X₁) i₁ *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ fl) =
      (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i := by
  have hL := longer_listsC M xfer roots conj keep positive d s t hpc X i hi hii
  have hL₁ := longer_lists M xfer roots conj keep positive d s t hpc X₁ i₁ hi₁ hii₁
  have hd := hL.2.2.2.1 X₁ i₁ hi₁ hii₁ f hf
  have he : fl = i₁ᴴ * (f ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) ×
      ((shoreFamily M).Tup s × strType q [true])) (((shoreFamily M).Tup s × strType q [false]) ×
      ((shoreFamily M).Tup s × strType q [true])) ℂ)) * i :=
    isLiftOf_unique hpc hfl hd.1
  have hF := hd.2
  rw [← he] at hF
  refine commutesPass_of_passLeftAct ((shoreFamily M).frameMul t) ((shoreFamily M).frame_mul_unit t) _ _ fl
    fun a => ?_
  have h1 := (hF.1 (tailVec (shoreFamily M) s t (Pi.single a 1))).1
  rw [hL.1.2.1, hL₁.1.2.1] at h1
  exact h1

/-- **Lemma 15.57, the passages of the coarse codes through the bundles are natural for the lifted maps**: for a map
`f : X → X₁` of `F0MapC` between objects of grade zero at the place of `𝒪`, with its lift `f̲` over `𝒪`, and each code `b`,
`τ_b(X₁) (1 ⊗ f̲) = (f̲ ⊗ 1) τ_b(X)`. -/
theorem bundleTau_naturalC {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
    (X X₁ : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)))
    {L L₁ : Type} [Fintype L] [DecidableEq L] [Fintype L₁] [DecidableEq L₁]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass []))
    (i₁ : Matrix (X₁.Xo × (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true]))) L₁ ℂ)
    (hi₁ : i₁ᴴ * i₁ = 1)
    (hii₁ : i₁ * i₁ᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X₁.pass []))
    {f : Matrix X₁.Xo X.Xo ℂ} (hf : F0MapC X X₁ f) (fl : Matrix L₁ L ℂ)
    (hfl : IsLiftOf (bundleLift M xfer roots conj keep positive d hpc X i hi hii)
      (bundleLift M xfer roots conj keep positive d hpc X₁ i₁ hi₁ hii₁) f fl) (b : Bool) :
    bundleTau M xfer roots conj keep positive d hpc X₁ i₁ b *
        ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ fl) =
      (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) *
        bundleTau M xfer roots conj keep positive d hpc X i b :=
  longTau_naturalC M xfer roots conj keep positive d (n := 0) (Pt := 0) bundleSort ![b] hpc X X₁ i hi hii i₁ hi₁ hii₁
    hf fl hfl

end Coarse

section PairYB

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

/-- **Lemma 15.57, the passage of one bundle through another is natural for the lifted maps of `F0MapC`** in the first
argument: for a map `f : X → X₁` of `F0MapC`, with its lift `f̲` on the bundles and its lift `F` at the first numbers of
`𝒪 ⊗ 𝒪'`, if `J_{X,Y}` and `J_{Y,X}` carry `f̲` to `F`, then `R̲_{X₁,Y} (f̲ ⊗ 1) = (1 ⊗ f̲) R̲_{X,Y}`. -/
theorem bundleCrossB_naturalC (lxfer : LocalToFine D period M.X hl hr)
    (B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {f : Matrix B₁.X.Xo B.X.Xo ℂ} (hf : F0MapC B.X B₁.X f)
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
  have hnat := (Corner.bothSides_liftNatural_ybC M xfer roots conj keep positive d hR hC lxfer (pairPlace₁ M hpc)
    (pairPlace₂ M hpc) B.first B₁.first B'.second).1 hrng.2.1 f Fm
    ((F0MapC.reindex_iff _).2 hf) hF
  exact compress_natural_pair _ _ _ _ _ _ Fm fl hJ hJ' hnat hr hn

end PairYB

section PairNatural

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
  (B B' B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **Lemma 15.57, the passage of one bundle through another is natural for the lifted maps of `F0MapC`**: for a map
`f : X → X₁` of `F0MapC` between bundles, with its lift `f̲` over `𝒪`, `R̲_{X₁,Y} (f̲ ⊗ 1) = (1 ⊗ f̲) R̲_{X,Y}`. -/
theorem bundleCross_naturalC (lxfer : LocalToFine D period M.X hl hr) {f : Matrix B₁.X.Xo B.X.Xo ℂ}
    (hf : F0MapC B.X B₁.X f) (fl : Matrix B₁.L B.L ℂ) (hfl : IsLiftOf B.base B₁.base f fl) :
    bundleCrossB M xfer roots conj keep positive d B₁ B' * (fl ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) =
      ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ fl) * bundleCrossB M xfer roots conj keep positive d B B' := by
  have hd := (longer_listsC M xfer roots conj keep positive d bundleSort bundleSort hpc B.X B.i B.hi B.hii).2.2.2.1
    B₁.X B₁.i B₁.hi B₁.hii f hf
  have he : fl = B₁.iᴴ * (f ⊗ₖ (1 : Matrix (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true])) (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true])) ℂ)) * B.i :=
    isLiftOf_unique hpc hfl hd.1
  have hF : IsLiftOf B.first B₁.first f
      (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) := by
    rw [he]; exact hd.2
  have hι := kron_one_mul_pairOnesIns (F := shoreFamily M) bundleSort fl
  refine bundleCrossB_naturalC M xfer roots conj keep positive d B B' lxfer B₁ hf fl _ hF ?_ ?_
  · unfold pairIsoL
    rw [bundlePairIso_eq_balance (B := B₁) (B' := B'), bundlePairIso_eq_balance (B := B) (B' := B')]
    exact pairJ_ones_natural_left (F := shoreFamily M) bundleSort4 bundleSort (r := B.first.Λ.bim.r)
      (r₁ := B₁.first.Λ.bim.r) B'.second.Λ.bim.l
      (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) fl
      (fun η => (hF.1 η).2) hι (pairOnesIns bundleSort B'.L : Matrix B'.second.Λ.L B'.L ℂ)
  · unfold pairIsoSwapL
    rw [bundlePairIso_swap_eq_balance (B := B) (B' := B'), bundlePairIso_swap_eq_balance (B := B₁) (B' := B')]
    exact pairJ_ones_natural_right (F := shoreFamily M) bundleSort4 bundleSort B'.second.Λ.bim.r
      (l := B.first.Λ.bim.l) (l₁ := B₁.first.Λ.bim.l)
      (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) fl
      (fun η => (hF.1 η).1) hι (pairOnesIns bundleSort B'.L : Matrix B'.second.Λ.L B'.L ℂ)

/-- **Lemma 15.57, the passage of one bundle through another is natural in the second argument**: for a map
`g : Y → Y₁` of `F0MapC` between bundles, with its lift `g̲` over `𝒪`, `R̲_{X,Y₁} (1 ⊗ g̲) = (g̲ ⊗ 1) R̲_{X,Y}`. -/
theorem bundleCross_natural_rightC (lxfer : LocalToFine D period M.X hl hr) {g : Matrix B₁.X.Xo B'.X.Xo ℂ}
    (hg : F0MapC B'.X B₁.X g) (gl : Matrix B₁.L B'.L ℂ) (hgl : IsLiftOf B'.base B₁.base g gl) :
    bundleCrossB M xfer roots conj keep positive d B B₁ * ((1 : Matrix B.L B.L ℂ) ⊗ₖ gl) =
      (gl ⊗ₖ (1 : Matrix B.L B.L ℂ)) * bundleCrossB M xfer roots conj keep positive d B B' := by
  have hd := (longer_listsC M xfer roots conj keep positive d bundleSort bundleSort hpc B'.X B'.i B'.hi B'.hii).2.2.2.1
    B₁.X B₁.i B₁.hi B₁.hii g hg
  have he : gl = B₁.iᴴ * (g ⊗ₖ (1 : Matrix (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true])) (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true])) ℂ)) * B'.i :=
    isLiftOf_unique hpc hgl hd.1
  have hG1 : IsLiftOf B'.first B₁.first g
      (gl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) := by
    rw [he]; exact hd.2
  have hG : IsLiftOf B'.second B₁.second g
      (gl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) :=
    isLiftOf_renumber _ _ _ _ B'.first B₁.first hG1
  have hι := kron_one_mul_pairOnesIns (F := shoreFamily M) bundleSort gl
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  have hex := Corner.bothSides_lifts_exist M xfer roots conj keep positive d hR hC (pairPlace₂ M hpc)
  have hrd := Corner.bothSides_stringReadout M xfer roots conj keep positive d (pairPlace₂ M hpc) hex.2
  have hnat := (Corner.bothSides_liftNatural_ybC M xfer roots conj keep positive d hR hC lxfer (pairPlace₂ M hpc)
    (pairPlace₁ M hpc) B'.second B₁.second B.first).2.1 (pairPlace₂ M hpc) (pairPlace₁ M hpc) hrd g
    (gl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ))
    ((F0MapC.reindex_iff _).2 ((F0MapC.reindex_iff _).2 hg)) hG
  obtain ⟨-, -, hr⟩ := bundleCrossL_hyps M xfer roots conj keep positive d B B' lxfer
  obtain ⟨hn, -⟩ := bundlePairIso_spec M xfer roots conj keep positive d B₁ B
  refine compress_natural_right _ _ _ _ _ _
    (gl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) gl ?_ ?_ hnat hr hn
  · unfold pairIsoL
    rw [bundlePairIso_eq_balance (B := B) (B' := B'), bundlePairIso_eq_balance (B := B) (B' := B₁)]
    exact pairJ_ones_natural_right (F := shoreFamily M) bundleSort4 bundleSort B.first.Λ.bim.r
      (l := B'.second.Λ.bim.l) (l₁ := B₁.second.Λ.bim.l)
      (gl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) gl
      (fun η => (hG.1 η).1) hι (pairOnesIns bundleSort B.L : Matrix B.first.Λ.L B.L ℂ)
  · unfold pairIsoSwapL
    rw [bundlePairIso_swap_eq_balance (B := B) (B' := B₁), bundlePairIso_swap_eq_balance (B := B) (B' := B')]
    exact pairJ_ones_natural_left (F := shoreFamily M) bundleSort4 bundleSort (r := B'.second.Λ.bim.r)
      (r₁ := B₁.second.Λ.bim.r) B.first.Λ.bim.l
      (gl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) gl
      (fun η => (hG.1 η).2) hι (pairOnesIns bundleSort B.L : Matrix B.first.Λ.L B.L ℂ)

end PairNatural

section Wire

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

namespace Corner

/-- **Lemma 15.57, the bundle as a wire and its passages through the strings of legs**, for the lift `Y` over `𝒪` of an
object `X` of grade zero at the place `p_c` of `𝒪`:
(i) the realisation `ρ` read out of the string of `X` is a realisation of the bundle (`ρ^* ρ = ν > 0`, the idempotent
`ν⁻¹ ρ ρ^*` realisable) carrying its lifted unit to a positive multiple of the realised units;
(ii) every `R̲_{X,T}` is unitary; (iii) read through `ρ` it is realisable; (iv) it is made letter by letter;
(v) it commutes with the lifts `f̲` of the maps `f : X → X'` of `F0MapC`. -/
def bundle_strings_statementC {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
    {X : GradeZeroRange M d bundleSort pc
      (fun T => bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))} (Y : Lifted X) : Prop :=
  IsUnitRealisation Y (X.inclᴴ *ᵥ fun _ => 1) (wordLen X.word)
      (realOf (placeReadout M d bundleSort pc (bothSidesFP M xfer roots conj keep positive d bundleSort hpc)) Y)
      (placeScale pair X.word) ∧
    (∀ T : List Bool, (bundlePass Y T)ᴴ * bundlePass Y T = 1 ∧ bundlePass Y T * (bundlePass Y T)ᴴ = 1) ∧
    (∀ T : List Bool, (shoreKindCharts M).Realisable bundleSort (realPow (wordLen X.word) ++ T)
      (T ++ realPow (wordLen X.word))
      (bundlePassRealised Y T (wordLen X.word)
        (realOf (placeReadout M d bundleSort pc (bothSidesFP M xfer roots conj keep positive d bundleSort hpc)) Y)
        (placeScale pair X.word))) ∧
    (∀ T T' : List Bool, bundlePass Y (T ++ T') = bundleAppendPass Y T T') ∧
    (∀ (X' : GradeZeroRange M d bundleSort pc
        (fun T => bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))) (Y' : Lifted X')
      (f : Matrix X'.Xo X.Xo ℂ) (fl : Matrix Y'.Λ.L Y.Λ.L ℂ), F0MapC X X' f → IsLiftOf Y Y' f fl →
      ∀ T : List Bool, bundlePass Y' T * (fl ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ fl) * bundlePass Y T)

variable (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (stringPass M 1 0))
  (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (p1C M) (colCut M))

include hR hC in
/-- **Lemma 15.57 ((11b) The bundle), for the maps of `F0MapC`, the bundle and its passages through the strings of legs.** -/
theorem bundle_stringsC {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
    {X : GradeZeroRange M d bundleSort pc
      (fun T => bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))} (Y : Lifted X) :
    bundle_strings_statementC M xfer roots conj keep positive d hpc Y := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hex := bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc
  obtain ⟨Yw⟩ := hex.2 X.word
  obtain ⟨il, hil⟩ := isLiftOf_incl_exists xfer conj keep hpc Y Yw
  have hrd := bothSides_stringReadout M xfer roots conj keep positive d hpc hex.2
  have hrng := bothSides_realisation_range M xfer roots conj keep positive d hpc hR hC Y Yw il hpc hrd hil
  refine ⟨hrng.2.1, fun T => bundlePass_unitary hM Y T, fun T => ?_, fun T T' => ?_, ?_⟩
  · exact bundlePass_realisable hM Y (range_passagesRealised M xfer roots conj keep d bundleSort positive hpc X Y) T
  · exact bundlePass_append hM Y (bothSides_rule_L1 M xfer roots conj keep positive d hR hC hpc Y) T T'
  · intro X' Y' f fl hf hfl T
    have hL2 := bothSides_rule_L2C M xfer roots conj keep positive d hR hC hpc Y Y'
    exact bundlePass_natural hM Y Y' fl hfl.1 T (hL2.2.2 f fl hf hfl T)

end Corner

end Wire

section Lemma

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
theorem bundles_lemmaC (lxfer : LocalToFine D period M.X hl hr) :
    (∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) hpc,
        Corner.bundle_strings_statementC M xfer roots conj keep positive d hpc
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
    (∀ (B B' B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) hpc) {f : Matrix B₁.X.Xo B.X.Xo ℂ}, F0MapC B.X B₁.X f → ∀ fl : Matrix B₁.L B.L ℂ,
      IsLiftOf B.base B₁.base f fl →
      bundleCrossB M xfer roots conj keep positive d B₁ B' * (fl ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) =
        ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ fl) * bundleCrossB M xfer roots conj keep positive d B B') ∧
    (∀ (B B' B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) hpc) {g : Matrix B₁.X.Xo B'.X.Xo ℂ}, F0MapC B'.X B₁.X g → ∀ gl : Matrix B₁.L B'.L ℂ,
      IsLiftOf B'.base B₁.base g gl →
      bundleCrossB M xfer roots conj keep positive d B B₁ * ((1 : Matrix B.L B.L ℂ) ⊗ₖ gl) =
        (gl ⊗ₖ (1 : Matrix B.L B.L ℂ)) * bundleCrossB M xfer roots conj keep positive d B B') ∧
    (∀ (B B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) hpc) {f : Matrix B₁.X.Xo B.X.Xo ℂ}, F0MapC B.X B₁.X f → ∀ fl : Matrix B₁.L B.L ℂ,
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
    (∀ z : Matrix Unit Unit ℂ, z = z () () • (1 : Matrix Unit Unit ℂ)) := by
  have h := bundles_lemma M xfer roots conj keep positive d hpc lxfer
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  exact ⟨fun B => ⟨Corner.bundle_stringsC M xfer roots conj keep positive d hR hC hpc
      (bundleLift M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii), (h.1 B).2⟩, h.2.1,
    fun B B' B₁ _ hf fl hfl => bundleCross_naturalC M xfer roots conj keep positive d B B' B₁ lxfer hf fl hfl,
    fun B B' B₁ _ hg gl hgl => bundleCross_natural_rightC M xfer roots conj keep positive d B B' B₁ lxfer hg gl hgl,
    fun B B₁ _ hf fl hfl b => bundleTau_naturalC M xfer roots conj keep positive d hpc B.X B₁.X B.i B.hi B.hii
      B₁.i B₁.hi B₁.hii hf fl hfl b,
    h.2.2.2.2.2⟩

end Lemma

section ProductNatural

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
of `F0MapC` from `X ⊗ Y` to `X'` with lift `m^♮`, `R̲_{X',Z} (m^♮ ⊗ 1) = (1 ⊗ m^♮) R̲_{X⊗Y,Z}`. -/
theorem bundleCross_natural_juxtC (lxfer : LocalToFine D period M.X hl hr) {f : Matrix B₁.X.Xo (B.juxt B').X.Xo ℂ}
    (hf : F0MapC (B.juxt B').X B₁.X f) (fl : Matrix B₁.L (B.juxt B').L ℂ)
    (hfl : IsLiftOf (B.juxt B').base B₁.base f fl) :
    bundleCross M xfer roots conj keep positive d B₁ Bz * (fl ⊗ₖ (1 : Matrix Bz.L Bz.L ℂ)) =
      ((1 : Matrix Bz.L Bz.L ℂ) ⊗ₖ fl) * bundleCross M xfer roots conj keep positive d (B.juxt B') Bz :=
  (bundles_lemmaC M xfer roots conj keep positive d hpc lxfer).2.2.1 (B.juxt B') Bz B₁ hf fl hfl

/-- **Lemma 15.58, (15.abstractpass) for a bundled map out of `X ⊗ Y`**: for a map `m` of `F0MapC` from `X ⊗ Y` to `X'` with
lift `m^♮` and the identification `U` of rule (L2), the bundled map `m̲ = m^♮ U^*` satisfies
`R̲_{X',Z} (m̲ ⊗ 1) = (1 ⊗ m̲)(R̲_{X,Z} ⊗ 1)(1 ⊗ R̲_{Y,Z})`, on all of `X̲ ⊗ Y̲ ⊗ Z̲`. -/
theorem bundleCross_productMapC (lxfer : LocalToFine D period M.X hl hr) {U : Matrix (B.L × B'.L) (B.juxt B').L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U)
    {f : Matrix B₁.X.Xo (B.juxt B').X.Xo ℂ} (hf : F0MapC (B.juxt B').X B₁.X f) (fl : Matrix B₁.L (B.juxt B').L ℂ)
    (hfl : IsLiftOf (B.juxt B').base B₁.base f fl) :
    bundleCross M xfer roots conj keep positive d B₁ Bz * ((fl * Uᴴ) ⊗ₖ (1 : Matrix Bz.L Bz.L ℂ)) =
      ((1 : Matrix Bz.L Bz.L ℂ) ⊗ₖ (fl * Uᴴ)) *
        successivePass (bundleCross M xfer roots conj keep positive d B Bz)
          (bundleCross M xfer roots conj keep positive d B' Bz) :=
  productMap_pass hU.1 (bundleCross_juxt M xfer roots conj keep positive d B B' Bz lxfer hU)
    (Corner.bundleCross_unitary M xfer roots conj keep positive d (B.juxt B') Bz lxfer).2
    (successivePass_adj_mul (Corner.bundleCross_unitary M xfer roots conj keep positive d B Bz lxfer).1
      (Corner.bundleCross_unitary M xfer roots conj keep positive d B' Bz lxfer).1)
    _ fl (bundleCross_natural_juxtC M xfer roots conj keep positive d B B' B₁ Bz lxfer hf fl hfl)

end ProductNatural

section UnitObject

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **Lemma 15.58, the unit of a bundle passes the legs and the bundles.** For a map `u` of `F0MapC` from the unit object
to an object `X` with the lift `f̲` on the bundles, and `a = f̲ u_∅ : 𝒪 → X̲` (`a(α) = α · u̲`, `u̲ = a(𝟙)`): the passage
of the bundle through a string of legs, applied to `a(α)`, is the passage of the coarse classes applied to `α`,
`R̲_{X,T} (a(α) ⊗ t) = (1 ⊗ a)(c_T (α ⊗ t))`; and `u̲` passes the legs and every bundle,
`R̲_{X,T} (u̲ ⊗ t) = t ⊗ u̲`, `R̲_{X,Z} (u̲ ⊗ y) = y ⊗ u̲`. -/
theorem bundleUnit_passesC (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)
    (B Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {f : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hf : F0MapC (unitBundle M xfer roots conj keep positive d hpc).X B.X f)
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
  have hu' := (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  have hBL := bundles_lemmaC M xfer roots conj keep positive d hpc lxfer
  have hlegs : ∀ T : List Bool, bundlePassB M xfer roots conj keep positive d B T *
      ((fl * unitBundleLift M xfer roots conj keep positive d hpc) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ (fl * unitBundleLift M xfer roots conj keep positive d hpc)) *
        (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort := fun T =>
    lifted_pass_comp _ _ fl _ _ ((hBL.1 (unitBundle M xfer roots conj keep positive d hpc)).1.2.2.2.2 B.X B.base f fl
      hf hfl T)
      (bundlePass_liftedVector M xfer roots conj keep positive d (unitBundle M xfer roots conj keep positive d hpc)
        (unitBundleLift M xfer roots conj keep positive d hpc) hu' T)
  refine ⟨fun T α t => unitMap_pass _ _ _ (hlegs T) α t,
    fun T t => unit_pass_of_lift _ _ _ (hlegs T) (framePassage_unitAcross _ _ _) t, fun y => ?_⟩
  have hZ := hBL.2.2.1 (unitBundle M xfer roots conj keep positive d hpc) Z B hf fl hfl
  rw [← Matrix.mulVec_mulVec]
  exact lifted_vec_pass _ _ fl (unitBundleLift M xfer roots conj keep positive d hpc *ᵥ fun _ => 1) hZ
    (unitBundle_cross_unit M xfer roots conj keep positive d hpc lxfer Z) y

end UnitObject

end SymPlGH.Paper.Section15Steps
