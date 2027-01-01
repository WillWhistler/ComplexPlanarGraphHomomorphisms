module

public import SymPlGH.Paper.Section15BundlesLabelsActStringPsiHom
public import SymPlGH.Paper.Section15BundlesLabelsActStringHatHom
public import SymPlGH.Paper.Section15BundlesLabelsActStringRealisable
public import SymPlGH.Paper.Section15BundlesSecondNumbersUnits
public import SymPlGH.Paper.Section15BundlesLabelsActStringAnchor

/-!
# Lemma 15.68: the action of the bundles read at the second numbers

Lemma 15.68 ((5d), the action commutes with the passages of the bundles), Lemmas 15.57, (L5).

The action `f` of the bundle of `J` or `J′` between strings of legs is natural for the coarse codes
(`pairActString_hom`); so, read at the second numbers of `𝒪 ⊗ 𝒪'`, it is `f̂ = 1 ⊗ f`, which commutes with the two
actions of `𝒪 ⊗ 𝒪'` (`pairActStringSecond_actsCommute`, `pairActStringSecond_adj_adjRight`) and is carried by the lift
of every bundle at the first numbers (`pairActStringSecond_anchorRule`).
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
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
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
local notation "G₄" => CodeFamily.Tup (shoreFamily M) bundleSort4

/-- **The action between strings of legs is natural for the coarse codes.** -/
theorem pairActString_hom (hpc : IsPlace M bundleSort pc) (b : Bool) :
    CodeFamily.Carrier.Hom (legStrCar M (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true]))
      (legStrCar M [false, true]) (pairActString M xfer roots conj keep positive d hpc b) :=
  pairActString_hom_of M xfer roots conj keep positive d hpc b (pairPsiZ_hom M xfer roots conj keep positive d hpc b)
    (hatPair_cut_hom M d hpc b)

/-- **The action read at the second numbers commutes with the two actions of `𝒪 ⊗ 𝒪'`.** -/
theorem pairActStringSecond_actsCommute (hpc : IsPlace M bundleSort pc) (b : Bool) :
    ActsCommute M bundleSort4 (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true]) [false, true]
      (pairActStringSecond M xfer roots conj keep positive d hpc b) :=
  pairActStringSecond_actsCommute_of M xfer roots conj keep positive d hpc b
    (pairActString_hom M xfer roots conj keep positive d hpc b)

/-- **The adjoint of the action read at the second numbers commutes with the right actions of `𝒪 ⊗ 𝒪'`.** -/
theorem pairActStringSecond_adj_adjRight (hpc : IsPlace M bundleSort pc) (b : Bool) (η : G₄ → ℂ) :
    (pairActStringSecond M xfer roots conj keep positive d hpc b)ᴴ *
        adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier [false, true]) η =
      adjRight (shoreFamily M) bundleSort4
          ((shoreKindCharts M).strCarrier (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true])) η *
        (pairActStringSecond M xfer roots conj keep positive d hpc b)ᴴ :=
  adj_adjRight_of_actsCommute M (pairActStringSecond_actsCommute M xfer roots conj keep positive d hpc b) η

/-- The action between strings of legs before its scale. -/
abbrev pairActRaw (hpc : IsPlace M bundleSort pc) (b : Bool) :
    Matrix (G × strType q [false, true]) (G × strType q (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true])) ℂ :=
  pairActLegs M d b *
    (pairPsiZ M xfer roots conj keep positive d hpc b ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
    splitConcat M (pairRealStr M xfer roots conj keep positive d hpc b)

/-- The scale `c^{1/2} ν` of the action. -/
abbrev pairActScale (hpc : IsPlace M bundleSort pc) (b : Bool) : ℂ :=
  (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc b) : ℝ) : ℂ)) *
    ((placeScale pair (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word : ℝ) : ℂ)

theorem pairActScale_ne (hpc : IsPlace M bundleSort pc) (b : Bool) : pairActScale M xfer roots conj keep positive d hpc b ≠ 0 :=
  mul_ne_zero (pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc b)
    (Complex.ofReal_ne_zero.mpr (pairReal_isRealisation M xfer roots conj keep positive d hpc b).1.ne')

theorem pairActString_eq_smul (hpc : IsPlace M bundleSort pc) (b : Bool) :
    pairActString M xfer roots conj keep positive d hpc b =
      (pairActScale M xfer roots conj keep positive d hpc b)⁻¹ • pairActRaw M xfer roots conj keep positive d hpc b :=
  rfl

theorem pairActRaw_eq_smul (hpc : IsPlace M bundleSort pc) (b : Bool) :
    pairActRaw M xfer roots conj keep positive d hpc b =
      pairActScale M xfer roots conj keep positive d hpc b • pairActString M xfer roots conj keep positive d hpc b := by
  rw [pairActString_eq_smul, smul_smul, mul_inv_cancel₀ (pairActScale_ne M xfer roots conj keep positive d hpc b),
    one_smul]

theorem pairHat_const_smul {F : CodeFamily Bool} {n : ℕ} (σ : Fin n → Bool) {Y Y' : Type} [Fintype Y] [DecidableEq Y]
    [Fintype Y'] [DecidableEq Y'] (c : ℂ) (f : Matrix (F.Tup σ × Y') (F.Tup σ × Y) ℂ) :
    pairHat σ (c • f) = c • pairHat σ f := by
  ext p p'
  simp only [pairHat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The anchor at the second numbers: the realised units of the place at the second numbers, beside the cup of the
leg cut by that place. -/
abbrev secondAnchor (k : ℕ) : Matrix (G₄ × strType q (realPow k ++ [false, true])) G₄ ℂ :=
  concatMaps (M := M) (sort := bundleSort4) (realUnitPow M bundleSort4 (pairBraid M *ᵥ
      (shoreFamily M).appendedConst bundleSort bundleSort pc) k)
    (junctionAction (shoreKindCharts M) bundleSort4 [false] [true]
      (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc) * cupMap (shoreFamily M) bundleSort4)

/-- The cup of the leg cut at the place, at the second numbers. -/
abbrev secondCup : Matrix (G₄ × strType q [false, true]) G₄ ℂ :=
  junctionAction (shoreKindCharts M) bundleSort4 [false] [true]
    (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc) * cupMap (shoreFamily M) bundleSort4

theorem secondIns_mulVec_apply {F : CodeFamily Bool} {n : ℕ} (σ : Fin n → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]
    (w : F.Tup σ × Y → ℂ) (p : F.Tup (CodeFamily.appendSort σ σ)) (y : Y) :
    (secondIns σ Y *ᵥ w) (p, y) = w ((F.tupSplit σ σ p).2, y) := by
  simp only [Matrix.mulVec, dotProduct, secondIns, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ((F.tupSplit σ σ p).2, y) (fun q _ hq => by
    rw [if_neg]; rintro ⟨h1, h2⟩; exact hq (Prod.ext h1.symm h2.symm)) (by simp)]
  simp

theorem cutCup_ones_apply (g : G) (x m : Fin q) :
    ((junctionAction (shoreKindCharts M) bundleSort [false] [true] pc * cupMap (shoreFamily M) bundleSort) *ᵥ
      (fun _ => (1 : ℂ))) (g, (x, (m, ()))) =
      ∑ g' : G, legHs (shoreKindCharts M) bundleSort pc (g, (x, ())) (g', (m, ())) := by
  have hJ : ∀ (g' : G) (a c : Fin q), junctionAction (shoreKindCharts M) bundleSort [false] [true] pc
      (g, (x, (m, ()))) (g', (a, (c, ()))) =
        legHs (shoreKindCharts M) bundleSort pc (g, (x, ())) (g', (a, ())) * (if m = c then 1 else 0) := by
    intro g' a c
    show (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) pc ⊗ₖ
      (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) ((g, (x, ())), (m, ())) ((g', (a, ())), (c, ())) = _
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h : m = c
    · subst h; simp
    · have : ((m, ()) : strType q [true]) ≠ (c, ()) := fun e => h (congrArg Prod.fst e)
      simp [h, this]
  have hC : ∀ (g' : G) (a c : Fin q), (cupMap (shoreFamily M) bundleSort *ᵥ (fun _ => (1 : ℂ)))
      (g', ((a, (c, ())) : strType q [false, true])) = if a = c then 1 else 0 := by
    intro g' a c
    simp [cupMap, insertVec, legCupVec, Matrix.mulVec, dotProduct]
  have hsum : ∀ f : strType q ([false] ++ [true]) → ℂ, ∑ y, f y = ∑ a : Fin q, ∑ c : Fin q, f (a, (c, ())) := by
    intro f
    exact (Fintype.sum_prod_type (f := f)).trans (Finset.sum_congr rfl fun a _ =>
      (Fintype.sum_prod_type (f := fun p : Fin q × strType q [] => f (a, p))).trans
        (Finset.sum_congr rfl fun c _ => by rw [Fintype.sum_unique]; rfl))
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [hsum]
  simp only [hJ, hC, mul_ite, ite_mul, mul_one, one_mul, zero_mul, mul_zero]
  rw [Finset.sum_eq_single m (fun a _ ha => Finset.sum_eq_zero fun c _ => by
    by_cases hac : a = c
    · subst hac; simp [Ne.symm ha]
    · simp [hac]) (by simp)]
  simp

/-- **The cup of the leg cut at the place is not zero.** -/
theorem cutCup_ones_ne (hpc : IsPlace M bundleSort pc) :
    (junctionAction (shoreKindCharts M) bundleSort [false] [true] pc * cupMap (shoreFamily M) bundleSort) *ᵥ
      (fun _ => (1 : ℂ)) ≠ 0 := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨-, -, -, -, hcap⟩ := isPlace_legs hpc
  obtain ⟨⟨x₀, -⟩⟩ := M.nonemptyS
  have hq0 : 0 < q := Fin.pos x₀
  have hs0 : legSize M ≠ 0 := by
    unfold legSize
    have h1 : (pair.rightSupport.card : ℂ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨_, (Classical.arbitrary pair.rightSupport).2⟩).ne'
    have h2 : (pair.leftSupport.card : ℂ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨_, (Classical.arbitrary pair.leftSupport).2⟩).ne'
    have h3 : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    exact mul_ne_zero (mul_ne_zero h1 h2) (inv_ne_zero h3)
  have hG : Nonempty G := by
    obtain ⟨lnum, rnum, hl, hr, a, b', -, -, -⟩ := hpc
    have hl0 : lnum = 0 := by
      fin_cases lnum
      · rfl
      · exact absurd hl (by decide)
    have hr1 : rnum = 1 := by
      fin_cases rnum
      · exact absurd hr (by decide)
      · rfl
    subst hl0 hr1
    exact ⟨bundleTupOf a b'⟩
  have hQ := legHs_ne_zero_of_cap (M := M) (sort := bundleSort) (pc := pc) hs0 hcap
  obtain ⟨⟨g, x⟩, ⟨g', m⟩, hgm⟩ : ∃ a a', legHs (shoreKindCharts M) bundleSort pc a a' ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hQ (Matrix.ext hc)
  have hgg : g' = g := by
    by_contra hne
    exact hgm (by rw [legHs, adjRight_bundle_apply hM]; simp [hne])
  subst hgg
  intro h0
  have e := congrFun h0 (g', (x.1, (m.1, ())))
  rw [Pi.zero_apply, cutCup_ones_apply, Finset.sum_eq_single g'] at e
  · exact hgm e
  · intro g'' _ hg''
    rw [legHs, adjRight_bundle_apply hM]; simp [hg'']
  · simp

theorem pairActStringSecond_anchorRule_of (hpc : IsPlace M bundleSort pc) (b : Bool)
    (lxfer : LocalToFine D period M.X hl hr)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc)
    (hre : (shoreKindCharts M).Realisable bundleSort (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true])
      [false, true] (pairActRaw M xfer roots conj keep positive d hpc b))
    (κ : ℂ) (hκ : κ ≠ 0)
    (hF0 : pairActRaw M xfer roots conj keep positive d hpc b *
        concatMaps (M := M) (sort := bundleSort) (T₂ := [false, true])
          (realUnitPow M bundleSort pc (wordLen (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word))
          (junctionAction (shoreKindCharts M) bundleSort [false] [true] pc * cupMap (shoreFamily M) bundleSort) =
        κ • (junctionAction (shoreKindCharts M) bundleSort [false] [true] pc * cupMap (shoreFamily M) bundleSort)) :
    anchorRule (BundleData.first M xfer roots conj keep positive d B)
        (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true]) [false, true]
        (pairActStringSecond M xfer roots conj keep positive d hpc b) ∧
      anchorRule (BundleData.first M xfer roots conj keep positive d B) [false, true]
        (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true])
        (pairActStringSecond M xfer roots conj keep positive d hpc b)ᴴ := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hcR := CodeFamily.Carrier.Hom.smul (pairActScale M xfer roots conj keep positive d hpc b)
    (pairActString_hom M xfer roots conj keep positive d hpc b)
  rw [← pairActRaw_eq_smul] at hcR
  have hact : ActsCommute M bundleSort (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true]) [false, true]
      (pairActRaw M xfer roots conj keep positive d hpc b) :=
    actsCommute_of_psi M d hpc b _ (pairPsiZ_adjLeft M xfer roots conj keep positive d hpc b)
      (pairPsiZ_cut M xfer roots conj keep positive d hpc b)
  have hact₂ := pairHat_actsCommute hM hact hcR
  have hre₂ := pairHat_realisable xfer positive hre
  have hP₂ := pairPlace₂ M hpc
  have hP₁ := pairPlace₁ M hpc
  have hcen := (isPlace_facts hP₂).2.2
  have hRCP := realisableCentralProjection_place M xfer roots conj keep positive hP₂
  set k := wordLen (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word with hk
  set p₂ := pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc with hp₂
  have hgl₁ : ∀ η, realUnitPow M bundleSort4 p₂ k * listLeft (shoreFamily M) bundleSort4 η =
      adjLeft (shoreFamily M) bundleSort4 η * realUnitPow M bundleSort4 p₂ k := realUnitPow_listLeft _ k
  have hgr₁ : ∀ η, realUnitPow M bundleSort4 p₂ k * listRight (shoreFamily M) bundleSort4 η =
      adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier (realPow k)) η *
        realUnitPow M bundleSort4 p₂ k := realUnitPow_listRight _ hcen k
  have hgl₂ : ∀ η, secondCup M (pc := pc) * listLeft (shoreFamily M) bundleSort4 η =
      adjLeft (shoreFamily M) bundleSort4 η * secondCup M (pc := pc) := by
    intro η
    rw [secondCup, Matrix.mul_assoc, cupMap, insertVec_adjLeft, ← Matrix.mul_assoc, junctionAction_adjLeft_comm,
      Matrix.mul_assoc]
  have hgr₂ : ∀ η, secondCup M (pc := pc) * listRight (shoreFamily M) bundleSort4 η =
      adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier [false, true]) η * secondCup M (pc := pc) := by
    intro η
    rw [secondCup, Matrix.mul_assoc, cupMap_listRight, ← Matrix.mul_assoc]
    erw [junctionAction_adjRight_comm [false] [true] _ hcen η]
    rw [Matrix.mul_assoc]
    rfl
  have hgl : ∀ η, secondAnchor M (pc := pc) k * listLeft (shoreFamily M) bundleSort4 η =
      adjLeft (shoreFamily M) bundleSort4 η * secondAnchor M (pc := pc) k :=
    fun η => concatMaps_listLeft _ _ hgl₁ η
  have hgr : ∀ η, secondAnchor M (pc := pc) k * listRight (shoreFamily M) bundleSort4 η =
      adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier (realPow k ++ [false, true])) η *
        secondAnchor M (pc := pc) k :=
    fun η => concatMaps_listRight _ _ hgr₁ hgl₂ hgr₂ η
  have hPC := Corner.bothSides_placesCups M lxfer xfer roots conj keep positive d hP₁
    (BundleData.first M xfer roots conj keep positive d B)
  have hcupP : LiftPassesUnchanged (BundleData.first M xfer roots conj keep positive d B) [false, true]
      (secondCup M (pc := pc)) :=
    passes_of_relRule _ (hPC.2.1 _ hRCP [false] [true]) hPC.2.2.1
  have hR0 := liftPassage_empty_of_place hP₁ (BundleData.first M xfer roots conj keep positive d B)
  have hL1 := rule_L1_shore xfer conj keep hP₁
    (Corner.finePasses39_bothSides M xfer roots conj keep positive d
      (Corner.pair_hR M xfer roots conj keep positive) (Corner.pair_hC M xfer roots conj keep positive) bundleSort4 hP₁)
    (BundleData.first M xfer roots conj keep positive d B)
  have hU := realUnitPow_passed_holds M xfer roots conj keep positive d lxfer
    (Corner.pair_hR M xfer roots conj keep positive) (Corner.pair_hC M xfer roots conj keep positive) hP₂ hP₁
    (BundleData.first M xfer roots conj keep positive d B) k
  have hp1 := passes_concat _ hL1 hR0 _ _ hgl₁ hgr₁ hgl₂ hU hcupP
  have hval : pairHat bundleSort (pairActRaw M xfer roots conj keep positive d hpc b) * secondAnchor M (pc := pc) k =
      κ • secondCup M (pc := pc) := by
    refine eq_of_adjLeft_ones (F := shoreFamily M) (sort := bundleSort4) _ _ (fun η => ?_) (fun η => ?_) ?_
    · rw [Matrix.mul_assoc, hgl, ← Matrix.mul_assoc, (hact₂ η).1, Matrix.mul_assoc]
    · rw [Matrix.smul_mul, hgl₂, Matrix.mul_smul]
    · show _ *ᵥ (fun _ => (1 : ℂ)) = _ *ᵥ (fun _ => (1 : ℂ))
      rw [← Matrix.mulVec_mulVec, secondUnits_ones, Matrix.mulVec_mulVec, pairHat_secondIns, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec (fun _ => (1 : ℂ)) (pairActRaw M xfer roots conj keep positive d hpc b), hF0, Matrix.smul_mulVec, Matrix.mulVec_smul,
        ← secondCup_ones, Matrix.smul_mulVec]
  have hne : secondCup M (pc := pc) ≠ 0 := by
    intro h0
    apply cutCup_ones_ne M hpc
    funext ⟨g, y⟩
    have e := congrArg (fun v => v ((shoreFamily M).tupJoin bundleSort bundleSort g g, y))
      (congrArg (· *ᵥ (fun _ => (1 : ℂ))) h0)
    simp only [Matrix.zero_mulVec, Pi.zero_apply] at e
    rw [secondCup_ones, secondIns_mulVec_apply, (shoreFamily M).tupSplit_tupJoin] at e
    exact e
  have hp2 : LiftPassesUnchanged (BundleData.first M xfer roots conj keep positive d B) [false, true]
      (pairHat bundleSort (pairActRaw M xfer roots conj keep positive d hpc b) * secondAnchor M (pc := pc) k) := by
    rw [hval]; exact passes_smul _ hcupP κ
  have hne₂ : pairHat bundleSort (pairActRaw M xfer roots conj keep positive d hpc b) * secondAnchor M (pc := pc) k ≠ 0 := by
    rw [hval]; exact smul_ne_zero hκ hne
  have L5 := Corner.bothSides_rule_L5 M lxfer xfer roots conj keep positive d hP₁
    (BundleData.first M xfer roots conj keep positive d B) _ [false, true]
    (pairHat bundleSort (pairActRaw M xfer roots conj keep positive d hpc b)) (secondAnchor M (pc := pc) k)
    hre₂ hact₂ hgl hgr hne₂ hp1 hp2
  have hS : pairActStringSecond M xfer roots conj keep positive d hpc b =
      (pairActScale M xfer roots conj keep positive d hpc b)⁻¹ •
        pairHat bundleSort (pairActRaw M xfer roots conj keep positive d hpc b) := by
    rw [pairActStringSecond_eq_pairHat M xfer roots conj keep positive d hpc b
      (pairActString_hom M xfer roots conj keep positive d hpc b), pairActString_eq_smul, pairHat_const_smul]
  rw [hS, Matrix.conjTranspose_smul]
  exact ⟨anchorRule_smul _ L5.1 _, anchorRule_smul _ L5.2 _⟩

/-- **Lemma 15.68, the lift of every bundle at the first numbers carries the action read at the second numbers**, and its
adjoint: the anchor rule (L5) at the place of the first numbers, anchored at the realised units of the place at the
second numbers beside the cup of the leg cut by that place. -/
theorem pairActStringSecond_anchorRule (hpc : IsPlace M bundleSort pc) (b : Bool)
    (lxfer : LocalToFine D period M.X hl hr)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) :
    anchorRule (BundleData.first M xfer roots conj keep positive d B)
        (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true]) [false, true]
        (pairActStringSecond M xfer roots conj keep positive d hpc b) ∧
      anchorRule (BundleData.first M xfer roots conj keep positive d B)
        [false, true] (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true])
        (pairActStringSecond M xfer roots conj keep positive d hpc b)ᴴ := by
  obtain ⟨κ, hκ, h⟩ := pairActString_unitAnchor M xfer roots conj keep positive d hpc b
  refine pairActStringSecond_anchorRule_of M xfer roots conj keep positive d hpc b lxfer B
    (pairActStringZ_realisable M xfer roots conj keep positive d hpc b)
    (pairActScale M xfer roots conj keep positive d hpc b * κ)
    (mul_ne_zero (pairActScale_ne M xfer roots conj keep positive d hpc b) hκ) ?_
  rw [pairActRaw_eq_smul, Matrix.smul_mul]
  erw [h]
  rw [smul_smul]

end SymPlGH.Paper.Section15Steps
