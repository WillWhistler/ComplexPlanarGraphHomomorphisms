module

public import SymPlGH.Paper.Section15SecondWireBundleW
public import SymPlGH.Paper.Section15SecondWireReadsProduct
public import SymPlGH.Paper.Section15BundlesWithProductsLaws
public import SymPlGH.Paper.Section15DualLegPlaceLawsInstances
public import SymPlGH.Paper.Section15StepsCapsUncutLift
public import SymPlGH.Paper.Section15GradeZeroKeepsAll
public import SymPlGH.Paper.Section15ConjLiftsConcrete

/-!
# Lemma 15.68 for `J′`: the hypotheses of the product of the reads at a bundle with a product

For a bundle with a product and a unit (Lemma 15.67), the lift `m^♮` of its product commutes with the passages of the
lifts through every string (L2) (`bundleProduct_liftR`).

Paper: Lemma 15.68; Lemma 15.43, (L2); Lemma 15.67.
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
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Lifts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo']
  [DecidableEq Xo']
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo')
    (Xo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **A multiple of a lift is a lift of the multiple.** -/
theorem IsLiftOf.smul_lift {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX}
    {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX'} {f : Matrix Xo' Xo ℂ} {fl : Matrix Y'.Λ.L Y.Λ.L ℂ}
    (h : IsLiftOf Y Y' f fl) (c : ℂ) : IsLiftOf Y Y' (c • f) (c • fl) := by
  obtain ⟨hb, h1, h2⟩ := h
  refine ⟨fun η => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, (hb η).1]
  · rw [Matrix.smul_mul, Matrix.mul_smul, (hb η).2]
  · rw [Matrix.smul_kronecker, Matrix.mul_smul, h1, Matrix.kronecker_smul, Matrix.smul_mul]
  · rw [Matrix.smul_kronecker, Matrix.mul_smul, h2, Matrix.kronecker_smul, Matrix.smul_mul]

end Lifts


section Append

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  {Tw Xa Xb : Type} [Fintype Tw] [DecidableEq Tw] [Fintype Xa] [DecidableEq Xa] [Fintype Xb] [DecidableEq Xb]

/-- **The cut passage of a juxtaposition is made letter by letter**, block by block: for the inclusion `ι ⊗ ι'` of the
juxtaposition of two strings, when the cut `Q` is a projection commuting with the blocks of the second string,
`c_{AB}((a, b), (x, x')) = c_A(a, x) c_B(b, x')`. -/
theorem cutComp_append_blocks (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (Q : Matrix Tw Tw ℂ)
    {A B : List FineLetter} (ι : Matrix (stringWire d A) Xa ℂ) (ι' : Matrix (stringWire d B) Xb ℂ)
    (hQ : ∀ r r', Q * passageBlock (stringPass d c B) r r' = passageBlock (stringPass d c B) r r' * Q)
    (hQQ : Q * Q = Q)
    (a x : Xa) (b x' : Xb) :
    passageBlock (cutComp d (A ++ B) ((ι ⊗ₖ ι').submatrix (stringAppendEquiv d A B) id) c Q) (a, b) (x, x') =
      passageBlock (cutComp d A ι c Q) a x * passageBlock (cutComp d B ι' c Q) b x' := by
  rw [cutComp_block, cutComp_block, cutComp_block]
  simp only [compressFamily, cutBlock, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have key : ∀ F : stringWire d (A ++ B) → stringWire d (A ++ B) → Matrix Tw Tw ℂ,
      ∑ r, ∑ r', F r r' = ∑ ra, ∑ rb, ∑ ra', ∑ rb',
        F ((stringAppendEquiv d A B).symm (ra, rb)) ((stringAppendEquiv d A B).symm (ra', rb')) := by
    intro F
    rw [← (stringAppendEquiv d A B).symm.sum_comp (fun r => ∑ r', F r r'), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ra _ => Finset.sum_congr rfl fun rb _ => ?_
    rw [← (stringAppendEquiv d A B).symm.sum_comp (fun r' => F _ r'), Fintype.sum_prod_type]
  rw [key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun rb _ => ?_
  rw [Finset.sum_congr rfl fun ra _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun rb' _ => Finset.sum_congr rfl fun ra _ => Finset.sum_congr rfl fun ra' _ => ?_
  have hblk := stringPass_append_blocks c B A ((stringAppendEquiv d A B).symm (ra, rb))
    ((stringAppendEquiv d A B).symm (ra', rb'))
  rw [appendSplit_eq] at hblk
  simp only [Equiv.apply_symm_apply] at hblk
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply, id, star_mul', hblk]
  rw [Matrix.mul_assoc (passageBlock (stringPass d c A) ra ra') Q, ← Matrix.mul_assoc Q, hQ, Matrix.mul_assoc _ Q Q,
    hQQ]
  congr 1
  · ring
  · rw [Matrix.mul_assoc]

end Append

section Bundle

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
  (Bw : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

/-- **The lift of the product commutes with the passages of the lifts** (Lemma 15.43, (L2)): for the product `m` of
a bundle with a product, `R_{X,T} (m^♮ ⊗ 1) = (1 ⊗ m^♮) R_{X ⊗ X, T}`. -/
theorem bundleProduct_liftR (T : List Bool) :
    HMul.hMul (α := Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q T) × Bw.B.L)
        (Bw.B.L × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T)) ℂ)
      (β := Matrix (Bw.B.L × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T))
        ((Bw.B.juxt Bw.B).L × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T)) ℂ)
      (γ := Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q T) × Bw.B.L)
        ((Bw.B.juxt Bw.B).L × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T)) ℂ)
      (Bw.B.base.R T) (Bw.ml ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T)
        (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T) ℂ)) =
    HMul.hMul (α := Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q T) × Bw.B.L)
        ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q T) × (Bw.B.juxt Bw.B).L) ℂ)
      (β := Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q T) × (Bw.B.juxt Bw.B).L)
        ((Bw.B.juxt Bw.B).L × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T)) ℂ)
      (γ := Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q T) × Bw.B.L)
        ((Bw.B.juxt Bw.B).L × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T)) ℂ)
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T)
        (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T) ℂ) ⊗ₖ Bw.ml) ((Bw.B.juxt Bw.B).base.R T) := by
  obtain ⟨c, hc, hF⟩ := Bw.hm
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  have h := (Corner.bothSides_rule_L2C M xfer roots conj keep positive d hR hC hpc (Bw.B.juxt Bw.B).base
    Bw.B.base).2.2 _ _ hF (Bw.hml.smul_lift c) T
  rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.kronecker_smul, Matrix.smul_mul] at h
  exact smul_right_injective _ hc h


include xfer roots conj keep positive hpc in
/-- **The cut of `𝒩 ⊗ Vᵛ` returning to the place is not zero**: its trace is `m = |S| |T| / q`. -/
theorem returning_false_ne_zero : returning (shoreKindCharts M) bundleSort pc [false] ≠ 0 := by
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  have ht := (LegPlaceLaws.shore M xfer roots conj keep positive bundleSort hpc).legH_trace c₀
  have e : adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort (Pi.single c₀ 1) *
      legHs (shoreKindCharts M) bundleSort pc = returning (shoreKindCharts M) bundleSort pc [false] := by
    rw [← hc₀]; rfl
  rw [e] at ht
  intro h0
  rw [h0, Matrix.trace_zero] at ht
  have hS : (pair.rightSupport.card : ℂ) ≠ 0 := by
    have : 0 < pair.rightSupport.card := Finset.card_pos.mpr (by
      obtain ⟨x⟩ := (inferInstance : Nonempty pair.rightSupport); exact ⟨x.1, x.2⟩)
    exact_mod_cast this.ne'
  have hT : (pair.leftSupport.card : ℂ) ≠ 0 := by
    have : 0 < pair.leftSupport.card := Finset.card_pos.mpr (by
      obtain ⟨x⟩ := (inferInstance : Nonempty pair.leftSupport); exact ⟨x.1, x.2⟩)
    exact_mod_cast this.ne'
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast positive.ne'
  exact mul_ne_zero (mul_ne_zero hS hT) (inv_ne_zero hq) ht.symm

variable (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)

include lxfer in
/-- **The two actions of the place agree on the lift of a bundle** (rule (L3)). -/
theorem bundle_place_lr (B₀ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc) : B₀.base.Λ.bim.l pc = B₀.base.Λ.bim.r pc :=
  (bundle_ruleL3 M xfer roots conj keep positive d lxfer hpc B₀).2.2.1


include lxfer in
/-- **The place map of a bundle lies on the cut of the lift at the place**, for both actions. -/
theorem bundlePlaceW_placeCut_lr (B₀ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc) :
    B₀.base.Λ.bim.l pc * placeCutV B₀.base (bundlePlaceW M xfer roots conj keep positive d hpc B₀) =
        placeCutV B₀.base (bundlePlaceW M xfer roots conj keep positive d hpc B₀) ∧
      B₀.base.Λ.bim.r pc * placeCutV B₀.base (bundlePlaceW M xfer roots conj keep positive d hpc B₀) =
        placeCutV B₀.base (bundlePlaceW M xfer roots conj keep positive d hpc B₀) := by
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  have hll : B₀.base.Λ.bim.l pc * B₀.base.Λ.bim.l pc = B₀.base.Λ.bim.l pc := by
    have hl := leftAct_single_mul (shoreFamily_mixedLiteral (M := M)) B₀.base.Λ.bim.isLeftActionOf c₀ c₀
    rw [if_pos rfl] at hl
    convert hl using 2 <;> exact congrArg _ hc₀
  have hl : B₀.base.Λ.bim.l pc * placeCutV B₀.base (bundlePlaceW M xfer roots conj keep positive d hpc B₀) =
      placeCutV B₀.base (bundlePlaceW M xfer roots conj keep positive d hpc B₀) := by
    rw [placeCutV_bundlePlaceW, ← Matrix.mul_assoc, hll]
  refine ⟨hl, ?_⟩
  rw [← bundle_place_lr M xfer roots conj keep positive d hpc lxfer B₀, hl]

include lxfer in
/-- **The place maps are compatible with the identification of the lift of the juxtaposition**
(`productLift_placeMap`): `U w_{X X} = w_X ⊗ w_X` for a bundle with a product. -/
theorem bundleProduct_placeMap :
    HMul.hMul (α := Matrix (Bw.B.base.Λ.L × Bw.B.base.Λ.L) (Bw.B.juxt Bw.B).base.Λ.L ℂ)
      (β := Matrix (Bw.B.juxt Bw.B).base.Λ.L (Bw.B.X.Xo × Bw.B.X.Xo) ℂ)
      (γ := Matrix (Bw.B.base.Λ.L × Bw.B.base.Λ.L) (Bw.B.X.Xo × Bw.B.X.Xo) ℂ) Bw.U
      (placeCutV (Bw.B.juxt Bw.B).base (bundlePlaceW M xfer roots conj keep positive d hpc (Bw.B.juxt Bw.B))) =
      placeCutV Bw.B.base (bundlePlaceW M xfer roots conj keep positive d hpc Bw.B) ⊗ₖ
        placeCutV Bw.B.base (bundlePlaceW M xfer roots conj keep positive d hpc Bw.B) := by
  have hQ := returning_false_ne_zero M xfer roots conj keep positive hpc
  obtain ⟨hlw, hrw⟩ := bundlePlaceW_placeCut_lr M xfer roots conj keep positive d hpc lxfer Bw.B
  obtain ⟨-, hrw₂⟩ := bundlePlaceW_placeCut_lr M xfer roots conj keep positive d hpc lxfer (Bw.B.juxt Bw.B)
  refine productLift_placeMap hpc hQ Bw.hU (bundlePlaceW_psi M xfer roots conj keep positive d hpc Bw.B)
    (bundlePlaceW_psi M xfer roots conj keep positive d hpc Bw.B)
    (bundlePlaceW_psi M xfer roots conj keep positive d hpc (Bw.B.juxt Bw.B)) ?_ hrw hrw hlw hrw₂
  intro a b x x'
  have hc := fun bw => finePassOf_onRange_cut
    (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc [false]) bw
  exact cutComp_append_blocks _ _ Bw.B.X.incl Bw.B.X.incl
    (returning_comm_block d _ hc Bw.B.X.word) (returning_place_facts hpc [false]).1 a x b x'

end Bundle

end SymPlGH.Paper.Section15Steps
