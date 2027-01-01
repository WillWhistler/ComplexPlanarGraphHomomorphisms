module

public import SymPlGH.Paper.Section15Lemma1567Printed
public import SymPlGH.Paper.Section15CutsLongerListCarrier
public import SymPlGH.Paper.Section15BundlesPartCFamily
public import SymPlGH.Paper.Section15BundlesObjectsOfProjections
public import SymPlGH.Paper.Section15CutsTwoLetterEmbedding
public import SymPlGH.Paper.Section15CutsGradeCornerF0
public import SymPlGH.Paper.Section15StepsBundlesProductCross
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedLetterPass
public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening

/-!
# Lemma 15.72(iii), the finite test on the numbered bundles: the product step and the induction

Step 15.p.9.cuts with the numbering of the whole family adjoined (Lemma 15.67): the passage `p_B` of the algebra `𝒩`
of numberings through a bundle `B̲` (the passage of the regular frame through a carrier of the family, in the
coordinates of a resolution) is natural for a map `Z` of `𝒩` on every bundle as soon as it is on the bundles of the
parts of grade zero of the two-letter strings.

* `natural_carrier_tensor`: naturality on two carriers gives it on their tensor product;
* `bundleCross_juxt_commutes`: the passage of a bundle `Z̲` through the bundle of `X ⊗ Y` is made factor by factor,
  read as a map of carriers of `Z̲` through the identification `U` of rule (L2) into the full tensor product;
* `allBundles_of_twoLetter`: **the induction** (Lemma 15.44(iii), (L2)): a property of bundles carried back along
  the maps of `𝔉₀` that are isometric up to a positive factor and holding for the bundle of `X ⊗ Y` when it holds for
  those of `X` and `Y` holds for every bundle as soon as it holds for those of the two-letter parts;
* `bundleJuxt_carrierHom`, `bundleJuxt_natural`: **the product step**: the identification `U` of rule (L2) is a map
  of the carriers of the joint family into the tensor product, so naturality on the numbered bundles of `X` and `Y`
  gives it on that of `X ⊗ Y`;
* `wholeBundle_criterion`: **the finite test on the numbered bundles**, for every map `Z` of `𝒩`;
  `wholeBundle_criterion_partC`: at the family of Lemma 15.67(a).

Paper: Lemma 15.72(iii) (step 15.p.9.cuts); Lemmas 15.44(iii), 15.57, 15.58, 15.67; Lemma 13.19.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (FrobCodeFamily)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Carriers

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cs : F.Coords} {k : ℕ}
  (R : Cs.FrameResolution k) {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **Naturality on two carriers gives it on their tensor product** (Lemma 13.19: the list wire passes a tensor
carrier one factor after the other). -/
theorem natural_carrier_tensor {V : F.Carrier Y} {V' : F.Carrier Y'} {Z : Matrix (Fin k) (Fin k) ℂ}
    (h : MatrixPassNatural (R.carrierPass V) (R.carrierPass V) Z)
    (h' : MatrixPassNatural (R.carrierPass V') (R.carrierPass V') Z) :
    MatrixPassNatural (R.carrierPass (V.tensor V')) (R.carrierPass (V.tensor V')) Z := by
  rw [carrierPass_tensor R V V']
  exact MatrixPassNatural.successiveCarrier h h'

end Carriers

section Bundles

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

/-- **The passage of a bundle `Z̲` through the bundle of `X ⊗ Y`, made factor by factor, as a map of the carriers of
`Z̲`** (Lemma 15.58): `S (1 ⊗ U) = (U ⊗ 1) R̲_{Z,X⊗Y}` with `S` the successive passage of `Z̲` through `X̲` and `Y̲`,
for the identification `U` of rule (L2) into the full tensor product. -/
theorem bundleCross_juxt_commutes (lxfer : LocalToFine D period M.X hl hr)
    (Bz B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {U : Matrix (B.L × B'.L) (B.juxt B').L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U) :
    CommutesPass (bundleCross M xfer roots conj keep positive d Bz (B.juxt B'))
      (successiveCarrierPassage (bundleCross M xfer roots conj keep positive d Bz B)
        (bundleCross M xfer roots conj keep positive d Bz B')) U := by
  set τ' := bundleCross M xfer roots conj keep positive d (B.juxt B') Bz
  set S' := successivePass (bundleCross M xfer roots conj keep positive d B Bz)
    (bundleCross M xfer roots conj keep positive d B' Bz)
  have hA : ((1 : Matrix Bz.L Bz.L ℂ) ⊗ₖ U) * τ' = S' * (U ⊗ₖ (1 : Matrix Bz.L Bz.L ℂ)) :=
    bundleCross_juxt M xfer roots conj keep positive d B B' Bz lxfer hU
  have hτ : τ' * τ'ᴴ = 1 := (Corner.bundleCross_unitary M xfer roots conj keep positive d (B.juxt B') Bz lxfer).2
  have hS : S'ᴴ * S' = 1 := successivePass_adj_mul
    (Corner.bundleCross_unitary M xfer roots conj keep positive d B Bz lxfer).1
    (Corner.bundleCross_unitary M xfer roots conj keep positive d B' Bz lxfer).1
  have e1 : bundleCross M xfer roots conj keep positive d Bz (B.juxt B') = τ'ᴴ :=
    bundleCross_opposite M xfer roots conj keep positive d hpc lxfer (B.juxt B') Bz
  have e2 : successiveCarrierPassage (bundleCross M xfer roots conj keep positive d Bz B)
      (bundleCross M xfer roots conj keep positive d Bz B') = S'ᴴ := by
    rw [successiveCarrierPassage, bundleCross_opposite M xfer roots conj keep positive d hpc lxfer B Bz,
      bundleCross_opposite M xfer roots conj keep positive d hpc lxfer B' Bz, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, ← successivePass_eq_cable]
  unfold CommutesPass
  rw [e1, e2]
  calc S'ᴴ * ((1 : Matrix Bz.L Bz.L ℂ) ⊗ₖ U)
      = S'ᴴ * (((1 : Matrix Bz.L Bz.L ℂ) ⊗ₖ U) * (τ' * τ'ᴴ)) := by rw [hτ, Matrix.mul_one]
    _ = S'ᴴ * S' * (U ⊗ₖ (1 : Matrix Bz.L Bz.L ℂ)) * τ'ᴴ := by
        rw [← Matrix.mul_assoc ((1 : Matrix Bz.L Bz.L ℂ) ⊗ₖ U), hA]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hS, Matrix.one_mul]

variable {M xfer roots conj keep positive d}

/-- **The induction of step 15.p.9.cuts over the bundles** (Lemma 15.44(iii), rule (L2)): a property of bundles at
the place of `𝒪` which is carried back along every map of `𝔉₀` with `f^* f = r 1`, `r > 0`, and which holds for the
bundle of `X ⊗ Y` when it holds for those of `X` and `Y`, holds for every bundle as soon as it holds for the bundles of
the parts of grade zero of the two-letter strings. -/
theorem allBundles_of_twoLetter
    (Pr : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc → Prop)
    (transfer : ∀ (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc) (f : Matrix B'.X.Xo B.X.Xo ℂ) (r : ℝ), 0 < r → F0Map B.X B'.X f →
        fᴴ * f = (r : ℂ) • (1 : Matrix B.X.Xo B.X.Xo ℂ) → Pr B' → Pr B)
    (product : ∀ B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc, Pr B → Pr B' → Pr (B.juxt B'))
    (two : ∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc, IsTwoLetterPart B.X → Pr B) :
    ∀ B, Pr B := by
  have gen : ∀ X : BundleObject xfer roots conj keep positive d hpc, TwoLetterGenerated X →
      Pr (BundleData.ofObject (xfer := xfer) (roots := roots) (keep := keep) (positive := positive) X) := by
    intro X hX
    induction hX with
    | two h => exact two _ h
    | @juxt X X' X'' j hj _ _ ih ih' =>
      have hp := product _ _ ih ih'
      have hf : F0Map X'' ((BundleData.ofObject (xfer := xfer) (roots := roots) (keep := keep) (positive := positive) X).juxt (BundleData.ofObject (xfer := xfer) (roots := roots) (keep := keep) (positive := positive) X')).X j := by
        have k := F0Map.juxt' (f0Map_one X) (f0Map_one X') hj
          ((BundleData.ofObject (xfer := xfer) (roots := roots) (keep := keep) (positive := positive) X).juxt_isJuxt (BundleData.ofObject (xfer := xfer) (roots := roots) (keep := keep) (positive := positive) X'))
        rwa [Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mul] at k
      refine transfer (BundleData.ofObject (xfer := xfer) (roots := roots) (keep := keep) (positive := positive) X'') _ j 1 one_pos hf ?_ hp
      rw [hj.1, Complex.ofReal_one, one_smul]
  intro B
  obtain ⟨Z, hZ, f, r, hr, hf, hff⟩ := twoLetter_embedding xfer conj keep B.X
  exact transfer B (BundleData.ofObject (xfer := xfer) (roots := roots) (keep := keep) (positive := positive) Z) f r hr hf hff (gen Z hZ)

end Bundles

section Joint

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
  (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
  (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

/-- **The identification `U` of rule (L2) is a map of the carriers of the joint family** from the numbered bundle of
`X ⊗ Y` into the tensor product of those of `X` and `Y` (Lemmas 15.57, 15.58, 15.67): on the coarse codes by
`bundleIso_hom`, on the bundles with products by the passage made factor by factor. -/
theorem bundleJuxt_carrierHom
    (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {U : Matrix (B.L × B'.L) (B.juxt B').L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U) :
    FrobCodeFamily.Carrier.Hom (bundleJointCarrier lxfer W (B.juxt B'))
      ((bundleJointCarrier lxfer W B).tensor (bundleJointCarrier lxfer W B')) U := by
  intro s a c
  rcases s with b | t
  · exact bundleIso_hom M xfer roots conj keep positive d B B' hU b a c
  · exact (commutesPass_iff_block _ _ _).1
      (bundleCross_juxt_commutes M xfer roots conj keep positive d lxfer (W t).B B B' hU) a c

/-- **Step 3 of the finite test: the product.** If the passage of `𝒩` is natural for `Z` on the numbered bundles of
`X` and of `Y`, it is natural for `Z` on that of `X ⊗ Y`: the list wire passes the tensor product of the carriers one
factor after the other, and the identification `U` of rule (L2) is an isometric map of carriers into it. -/
theorem bundleJuxt_natural {Cs : (jointFamily lxfer W).Coords} {k : ℕ} (R : Cs.FrameResolution k)
    (Z : Matrix (Fin k) (Fin k) ℂ)
    (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc)
    (h : MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer W B))
      (R.carrierPass (bundleJointCarrier lxfer W B)) Z)
    (h' : MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer W B'))
      (R.carrierPass (bundleJointCarrier lxfer W B')) Z) :
    MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer W (B.juxt B')))
      (R.carrierPass (bundleJointCarrier lxfer W (B.juxt B'))) Z := by
  obtain ⟨U, hU⟩ := BundleData.juxt_productLift M xfer roots conj keep positive d B B'
  exact matrixPassNatural_of_carried _ _ U one_ne_zero (by rw [hU.1, one_smul])
    (carrierPass_mul_of_hom R (bundleJuxt_carrierHom M xfer roots conj keep positive d lxfer W B B' hU)) Z
    (natural_carrier_tensor R h h')

/-- **Lemma 15.72(iii), the finite test on the numbered bundles** (step 15.p.9.cuts, with the numbering of the whole
family adjoined, Lemma 15.67): for every map `Z` of the algebra `𝒩` of numberings of the joint family, the passage of
`𝒩` through every numbered bundle at the place of `𝒪` is natural for `Z` as soon as it is through the numbered
bundles of the parts of grade zero of the two-letter strings `F_L F_L` and `F_R F_R`. -/
theorem wholeBundle_criterion {Cs : (jointFamily lxfer W).Coords} {k : ℕ} (R : Cs.FrameResolution k)
    (Z : Matrix (Fin k) (Fin k) ℂ) :
    (∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc,
        MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer W B))
          (R.carrierPass (bundleJointCarrier lxfer W B)) Z) ↔
      (∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc, IsTwoLetterPart B.X →
        MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer W B))
          (R.carrierPass (bundleJointCarrier lxfer W B)) Z) :=
  ⟨fun h B _ => h B, fun h => allBundles_of_twoLetter
    (fun B => MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer W B))
      (R.carrierPass (bundleJointCarrier lxfer W B)) Z)
    (fun B B' f r hr hf hff hB' => bundleJoint_passNatural_of_F0Map lxfer W R Z hf
      (Complex.ofReal_ne_zero.mpr hr.ne') hff hB')
    (bundleJuxt_natural M xfer roots conj keep positive d lxfer W R Z) h⟩

end Joint

section PartC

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
  (lxfer : LocalToFine D period M.X hl hr)
/-- **Lemma 15.72(iii), the finite test on the numbered bundles, at the family of Lemma 15.67(a)**: the label wires of
the grades, the centre, `J` and `J′` (`partCFamily`), with the coarse label wires; at every coordinates and every
resolution of the regular frame of the joint family, for every map `Z` of `𝒩`. -/
theorem wholeBundle_criterion_partC {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (R : Cs.FrameResolution k) (Z : Matrix (Fin k) (Fin k) ℂ) :
    (∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc,
        MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B))
          (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)) Z) ↔
      (∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc, IsTwoLetterPart B.X →
        MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B))
          (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)) Z) :=
  wholeBundle_criterion M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R Z

end PartC

end SymPlGH.Paper.Section15Steps
