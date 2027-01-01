module

public import SymPlGH.Paper.Section15ChartActionNaturalAnchor
public import SymPlGH.Paper.Section15BundlesLabelsActNatural
public import SymPlGH.Paper.Section15BundlesLabelsActCoarse
public import SymPlGH.Paper.Section15CutsLongerListCarrier

/-!
# Lemma 15.71: the action of the lift of `𝖠₀` on the doubled wire commutes with the passages of the family

Lemmas 15.68, 15.71 ((5d)), Lemmas 15.43 ((L1), (L5)), 15.56, 15.57, 15.67.

For every bundle `X̲`, the action of the lift of `𝖠₀ = 𝔄 ⊗ 𝔄` on the doubled wire `Vᵛ V` (`chartAction`) is natural for
the passages of `X̲`: through `Vᵛ V` (`R̲_{X,Vᵛ V}`) and through the bundle of `𝖠₀` (`R̲_{X,𝖠₀}`); and for every
coarse code it is natural for the passage of the code through `Vᵛ V` and through the bundle of `𝖠₀`. The argument is
that of Lemma 15.68 for `υ_J`: the action is the map of strings `f` read on the realisation of the bundle of `𝖠₀`, `f`
read at the second numbers is respected by the lift of `X` at the first numbers (the anchor rule (L5)), and the further
list passes `Vᵛ V` beside the realised string by (L1) and the Yang–Baxter relation.

* `chartAction_natural`: the action is natural for the passages of every bundle;
* `chartAction_natural_coarse`: the action is natural for the coarse codes;
* `chartAction_natural_jointLeg`: **the action is natural for every code of the family of Lemma 15.67(a)**, with the
  doubled wire and the bundle of `𝖠₀` as carriers of the family;
* `partC_chartAction_natural`: the same for the bundles of the family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Matrix Kronecker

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ}


local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZA" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option maxHeartbeats 1600000 in
/-- **The action of the lift of an object on the doubled wire commutes with the passages of a bundle, from the action
read on the realisation** (Lemmas 15.68, 15.71): if the action is `(𝟙^* ⊗ 1) f ε (ρ ⊗ (𝟙 ⊗ ·))` for a map of strings
`f` whose renumbering to the second numbers has an adjoint respected by the lift of `X` at the first numbers and
commuting with the right actions, then the action is natural for the passage `R̲_{X,Vᵛ V}` and the line `R̲_{X,Z}`. -/
theorem liftAct_natural_of (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)
    (B Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc)
    (υ₀ : Matrix (strType q [false, true]) (Z.L × strType q [false, true]) ℂ)
    (f : Matrix (G × strType q [false, true]) (G × strType q (realPow (wordLen Z.X.word) ++ [false, true])) ℂ)
    (hB3 : ∀ (y : strType q [false, true]) (l : Z.L) (y' : strType q [false, true]),
      υ₀ y (l, y') = ∑ g, (f * strConcat (shoreKindCharts M) bundleSort (realPow (wordLen Z.X.word)) [false, true] *
        (bundleReal M xfer roots conj keep positive d hpc Z.X Z.i Z.hi Z.hii ⊗ₖ
          unitIns (F := shoreFamily M) bundleSort (strType q [false, true]))) (g, y) (l, y'))
    (hanch : anchorRule B.first [false, true] (realPow (wordLen Z.X.word) ++ [false, true])
      (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (realPow (wordLen Z.X.word) ++ [false, true]))
        ((shoreKindCharts M).strCarrier [false, true]) f)ᴴ)
    (hfr0 : ∀ η, (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (realPow (wordLen Z.X.word) ++ [false, true]))
        ((shoreKindCharts M).strCarrier [false, true]) f)ᴴ *
        adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier [false, true]) η =
      adjRight (shoreFamily M) bundleSort4
          ((shoreKindCharts M).strCarrier (realPow (wordLen Z.X.word) ++ [false, true])) η *
        (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (realPow (wordLen Z.X.word) ++ [false, true]))
          ((shoreKindCharts M).strCarrier [false, true]) f)ᴴ) :
    PassReaderNatural (bundlePassB M xfer roots conj keep positive d B [false, true])
      (bundleCross M xfer roots conj keep positive d B Z) (placeSlice υ₀) := by
  set e := doubledLegEquiv q with he
  set cT := (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier ((realPow (wordLen Z.X.word)) ++ [false, true])) bundleSort with hcT
  set cS := (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (realPow (wordLen Z.X.word))) bundleSort with hcS
  set ζ := cT * strConcat (shoreKindCharts M) bundleSort (realPow (wordLen Z.X.word)) [false, true] *
    (cSᴴ ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false, true])) with hζ
  set φ := (stringsFreeCol M f)ᴴ * ζ with hφ
  set υs : Matrix (strType q [false, true])
      (Z.L × strType q [false, true]) ℂ :=
    υ₀ with hυs
  have hF := bundleCross_compress M xfer roots conj keep positive d B
    Z lxfer
  have hfr := hfr0
  -- the action read through `z = c ρ`
  have hυ : υs = φ * (bundleRealPass M xfer roots conj keep positive d
      Z ⊗ₖ (1 : Matrix (strType q [false, true])
        (strType q [false, true]) ℂ)) := by
    have hcSu : cSᴴ * cS = 1 := strFramePassage_unitary (shoreKindCharts M) bundleSort (realPow (wordLen Z.X.word))
    have hcTu : cTᴴ * cT = 1 := strFramePassage_unitary (shoreKindCharts M) bundleSort ((realPow (wordLen Z.X.word)) ++ [false, true])
    have e1 : φ * (bundleRealPass M xfer roots conj keep positive d
        Z ⊗ₖ (1 : Matrix (strType q [false, true])
          (strType q [false, true]) ℂ)) =
        (unitIns (F := shoreFamily M) bundleSort (strType q [false, true]))ᴴ * (f *
          strConcat (shoreKindCharts M) bundleSort (realPow (wordLen Z.X.word)) [false, true] *
          (bundleReal M xfer roots conj keep positive d hpc Z.X Z.i Z.hi Z.hii ⊗ₖ
            unitIns (F := shoreFamily M) bundleSort (strType q [false, true]))) := by
      rw [hφ, hζ, stringsFreeCol, bundleRealPass]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc cSᴴ, hcSu, Matrix.one_mul,
        ← Matrix.mul_assoc cTᴴ, hcTu, Matrix.one_mul]
    rw [e1]
    ext y ⟨l, y'⟩
    rw [hυs]
    refine (hB3 y l y').trans ?_
    conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, unitIns, Matrix.of_apply, star_ite, star_one, star_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Equiv.apply_symm_apply, id]
  -- the naturality of `φ = Φ^* ζ`
  have hN : ∀ a c, passageBlock (bundlePassB M xfer roots conj keep positive d B [false, true]) a c * φ =
      φ * passageBlock (throughTwo (bundleCompressH M xfer roots conj keep positive d B (realPow (wordLen Z.X.word)))
        (bundlePassB M xfer roots conj keep positive d B [false, true])) a c := by
    intro a c
    have h1 := blocks_of_intertwine _ _ _
      (bundlePass_adj_free_of_anchor M xfer roots conj keep positive d B lxfer (T := (realPow (wordLen Z.X.word)) ++ [false, true])
        (T' := [false, true]) f hanch hfr) a c
    have hz : ζ = (besideOf ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [false, true])
        bundleSort)).submatrix (fun p => (strAppendEquiv (realPow (wordLen Z.X.word)) [false, true] p.1, p.2)) id :=
      framePassage_concat_besideOf (realPow (wordLen Z.X.word)) [false, true]
    have h2 := besideOf_bundle_natural M xfer roots conj keep positive d B (realPow (wordLen Z.X.word)) [false, true] a c
    rw [hφ, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, hz, h2, ← Matrix.mul_assoc]
  have hPR := passReaderNatural_of_compress_blocks (bundlePassB M xfer roots conj keep positive d B [false, true])
    (bundleCross M xfer roots conj keep positive d B Z)
    (bundleRealPass M xfer roots conj keep positive d Z)
    (bundleCompressH M xfer roots conj keep positive d B (realPow (wordLen Z.X.word))) φ υs hF hυ hN
  exact hPR


/-- **Lemma 15.71, the action of the lift of `𝖠₀` commutes with the passages of a bundle**: the action is natural for
the passage `R̲_{X,Vᵛ V}` and the line `R̲_{X,𝖠₀}`. -/
theorem chartAction_natural (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) :
    PassReaderNatural (bundlePassB M xfer roots conj keep positive d B [false, true])
      (bundleCross M xfer roots conj keep positive d B (ZA))
      (placeSlice (chartAction M xfer roots conj keep positive d hpc)) :=
  liftAct_natural_of M xfer roots conj keep positive d hpc lxfer B (ZA) _
    (chartActString M xfer roots conj keep positive d hpc)
    (fun y l y' => chartAction_eq_chartActString M xfer roots conj keep positive d hpc (y.1, y.2.1) (y'.1, y'.2.1) l)
    (chartActStringSecond_anchorRule M xfer roots conj keep positive d hpc lxfer B).2
    (chartActStringSecond_adj_adjRight M xfer roots conj keep positive d hpc)

/-! ### The coarse codes -/

section Coarse

variable {M xfer roots conj keep positive d} in
/-- **The action of a coordinate of `𝖢 𝖢` on `Vᵛ V`, read on an object** (the bare action at the place), for an object
with inclusion `ι` into the string. -/
def liftObjAct (b : Bool) {Xo : Type} [Fintype Xo] [DecidableEq Xo] (incl : Matrix (stringWire d (pairWord b)) Xo ℂ) :
    Matrix (strType q [false] × strType q [true]) (((G × strType q [false]) × Xo) × strType q [true]) ℂ :=
  pairAct0 M d b * ((onesCutH M ⊗ₖ incl) ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ))

/-- The lift of the object of a bundle carried past `Vᵛ` and cut at the place, on the space of the bundle. -/
def liftPastDualL {hpc : IsPlace M bundleSort pc}
    (Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) : Matrix ((G × strType q [false]) × Z.X.Xo) (Z.L × strType q [false]) ℂ :=
  liftPastDual Z.base

/-- **The action of the lift of an object of `𝖢 𝖢` on the string `Vᵛ V`**: the lift carried past `Vᵛ`, cut at the
place, the coordinates acting on the two letters, and the lists read by `𝟙^*`. -/
def liftPairStr {hpc : IsPlace M bundleSort pc}
    (Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (b : Bool) (incl : Matrix (stringWire d (pairWord b)) Z.X.Xo ℂ) :
    Matrix (strType q [false, true]) (Z.L × strType q [false, true]) ℂ :=
  appFT (q := q) * liftObjAct (M := M) b incl *
    (liftPastDualL M xfer roots conj keep positive d Z ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) *
    CodeFamily.Carrier.assocMat Z.L (strType q [false]) (strType q [true]) *
    ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ (appFT (q := q))ᴴ)

theorem liftPairStr_commutes {hpc : IsPlace M bundleSort pc}
    (Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (b : Bool) (incl : Matrix (stringWire d (pairWord b)) Z.X.Xo ℂ)
    (hX : ∀ c, CommutesPass (objCodePass M xfer roots conj keep positive d Z c) ((wordCarrier M d (pairWord b)).pass c)
      incl) (c : Bool) :
    CommutesPass (successiveCarrierPassage ((bundleCodeCarrier M xfer roots conj keep positive d Z).pass c)
        (((shoreKindCharts M).strCarrier [false, true]).pass c))
      (((shoreKindCharts M).strCarrier [false, true]).pass c) (liftPairStr M xfer roots conj keep positive d Z b incl) := by
  set pL := (bundleCodeCarrier M xfer roots conj keep positive d Z).pass c with hpL
  set pF := ((shoreKindCharts M).strCarrier [false]).pass c
  set pT := ((shoreKindCharts M).strCarrier [true]).pass c
  set pFT := ((shoreKindCharts M).strCarrier [false, true]).pass c
  set pH := (legHCarrier M bundleSort).pass c
  set pX := objCodePass M xfer roots conj keep positive d Z c
  have hA : CommutesPass (successiveCarrierPassage pF pT) pFT (appFT (q := q)) :=
    commutesPass_of_hom M (appendMat_hom (shoreKindCharts M) [false] [true]) c
  have hAd : CommutesPass pFT (successiveCarrierPassage pF pT) (appFT (q := q))ᴴ :=
    commutesPass_of_hom M (appendMat_hom (shoreKindCharts M) [false] [true]).adjoint c
  have a1 : CommutesPass (successiveCarrierPassage pL pFT) (successiveCarrierPassage pL (successiveCarrierPassage pF pT))
      ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ (appFT (q := q))ᴴ) := (CommutesPass.passOne (cX := pL)).passKron hAd
  have a2 : CommutesPass (successiveCarrierPassage pL (successiveCarrierPassage pF pT))
      (successiveCarrierPassage (successiveCarrierPassage pL pF) pT)
      (CodeFamily.Carrier.assocMat Z.L (strType q [false]) (strType q [true])) := commutesPass_assoc pL pF pT
  have a3 : CommutesPass (successiveCarrierPassage (successiveCarrierPassage pL pF) pT)
      (successiveCarrierPassage (successiveCarrierPassage pH pX) pT)
      (liftPastDualL M xfer roots conj keep positive d Z ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) :=
    (liftPastDual_code M xfer roots conj keep positive d Z c).passKron (CommutesPass.passOne (cX := pT))
  have h0 : CommutesPass (successiveCarrierPassage (successiveCarrierPassage pF ((wordCarrier M d (pairWord b)).pass c))
      pT) (successiveCarrierPassage pF pT) (pairAct0 M d b) := commutesPass_of_hom M (pairAct0_hom M d b) c
  have hcut : CommutesPass pH pF (onesCutH M) := commutesPass_of_hom M (onesCutH_hom M) c
  have a4 : CommutesPass (successiveCarrierPassage (successiveCarrierPassage pH pX) pT)
      (successiveCarrierPassage pF pT) (liftObjAct (M := M) b incl) :=
    ((hcut.passKron (hX c)).passKron (CommutesPass.passOne (cX := pT))).passComp h0
  unfold liftPairStr
  exact a1.passComp (a2.passComp (a3.passComp (a4.passComp hA)))

theorem liftObjAct_apply (b : Bool) {Xo : Type} [Fintype Xo] [DecidableEq Xo] (incl : Matrix (stringWire d (pairWord b)) Xo ℂ)
    (v : strType q [false] × strType q [true]) (h : G × strType q [false]) (x : Xo) (t : strType q [true]) :
    liftObjAct (M := M) b incl v ((h, x), t) =
      ∑ z, incl z x * (loopHat d b (pairSplit d b z).1 h.2.1 v.1.1 * loopHat d b (pairSplit d b z).2 v.2.1 t.1) := by
  rw [liftObjAct, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, onesCutH_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single h.2]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [if_pos rfl, pairAct0_apply]
    ring
  · intro c _ hc
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [if_neg (Ne.symm hc)]
  · simp

/-- **The action on the string is the action of the lift read on the string.** -/
theorem liftPairStr_apply {hpc : IsPlace M bundleSort pc}
    (Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (b : Bool) (incl : Matrix (stringWire d (pairWord b)) Z.X.Xo ℂ)
    (o : strType q [false, true]) (l : Z.L) (y : strType q [false, true]) :
    liftPairStr M xfer roots conj keep positive d Z b incl o (l, y) =
      liftPairAct Z.base (pairHatAct d b incl) (o.1, o.2.1) (l, (y.1, y.2.1)) := by
  rw [liftPairStr, mul_appFT_adj_apply, CodeFamily.Carrier.mul_assocMat_apply, Matrix.mul_apply,
    Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true, appFT_mul_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [liftPairAct, Matrix.of_apply, pairHatAct, liftObjAct_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [sum_strType_one]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [liftPastDualL, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- **Lemma 15.71, the action of the lift of `𝖠₀` commutes with the passages of the coarse classes**, on the string
`Vᵛ V`: for every coarse code `c`, the slices are natural for the passage of `c` through `Vᵛ V`, with line the passage of
`c` through the bundle of `𝖠₀`. -/
theorem chartAction_natural_coarse (hpc : IsPlace M bundleSort pc) (c : Bool) :
    PassReaderNatural (((shoreKindCharts M).strCarrier [false, true]).pass c)
      ((bundleCodeCarrier M xfer roots conj keep positive d (ZA)).pass c)
      (placeSlice (chartAction M xfer roots conj keep positive d hpc)) := by
  have hX : ∀ c, CommutesPass (objCodePass M xfer roots conj keep positive d (ZA) c)
      ((wordCarrier M d (pairWord true)).pass c) (chartIncl M xfer roots conj keep positive d hpc) := fun c =>
    commutesPass_dispCompress _ _ (ZA).X.iso (coarse_objectComm M xfer roots conj keep positive d bundleSort hpc (ZA).X c)
  have he : chartAction M xfer roots conj keep positive d hpc =
      liftPairStr M xfer roots conj keep positive d (ZA) true (chartIncl M xfer roots conj keep positive d hpc) := by
    ext o ⟨l, y⟩
    rw [liftPairStr_apply]
    rfl
  have h' : OnePassHom
      (successiveCarrierPassage ((bundleCodeCarrier M xfer roots conj keep positive d (ZA)).pass c)
        (((shoreKindCharts M).strCarrier [false, true]).pass c))
      (((shoreKindCharts M).strCarrier [false, true]).pass c) (chartAction M xfer roots conj keep positive d hpc) := by
    rw [he]
    exact (commutesPass_iff_block _ _ _).1 (liftPairStr_commutes M xfer roots conj keep positive d (ZA) true _ hX c)
  exact passReaderNatural_of_onePassHom h'

end Coarse

/-! ### The family of Lemma 15.67(a) -/

/-- **Lemma 15.71, the action of the lift of `𝖠₀` is natural for every code of the family of Lemma 15.67(a)**: for
every code `t` of the coarse label wires and the bundles of Part C, the slices of the action on `Vᵛ V` are natural for
the passage of `t` through the doubled wire (`doubledCarrier`) and for its passage through the bundle of `𝖠₀`, the
bundle as a carrier of the family (`bundleJointCarrier`). -/
theorem chartAction_natural_jointLeg (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)
    (t : Bool ⊕ PartCIndex) :
    PassReaderNatural ((doubledCarrier M xfer roots conj keep positive d lxfer hpc).pass t)
      ((bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (ZA)).pass t)
      (placeSlice (chartAction M xfer roots conj keep positive d hpc)) :=
  match t with
  | Sum.inl s => chartAction_natural_coarse M xfer roots conj keep positive d hpc s
  | Sum.inr j => chartAction_natural M xfer roots conj keep positive d hpc lxfer
      ((partCFamily M xfer roots conj keep positive d hpc) j).B

/-- **Lemma 15.71, the action of the lift of `𝖠₀` is natural for the bundles of the family of Lemma 15.67(a).** -/
theorem partC_chartAction_natural (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)
    (j : PartCIndex) :
    PassReaderNatural (bundlePassB M xfer roots conj keep positive d ((partCFamily M xfer roots conj keep positive d hpc) j).B
        [false, true])
      (bundleCross M xfer roots conj keep positive d ((partCFamily M xfer roots conj keep positive d hpc) j).B (ZA))
      (placeSlice (chartAction M xfer roots conj keep positive d hpc)) :=
  chartAction_natural M xfer roots conj keep positive d hpc lxfer _

end SymPlGH.Paper.Section15Steps
