module

public import SymPlGH.Paper.Section15DualLegSecondActCommute
public import SymPlGH.Paper.Section15DualLegConjPsiHom
public import SymPlGH.Paper.Section15DualLegConjHatHom

/-!
# Lemma 15.68 for `J′ = J̄`: the action through the conjugate hats commutes with the two actions

The action of a bundle on the wire `V Vᵛ` through the conjugate hats, between strings of legs (`secondActRawConj`),
commutes with the left and the right actions of `𝒪` (`secondActRawConj_actsCommute`), as the action through the hats
of the dual leg does: the padding `Ψ′` carries the left action and lands in the cut `M′`, so the action reads only the
part of the last leg `Vᵛ` at the place, where the right action is a matrix of `Vᵛ` beside the place commuting with the
adjoints of the coordinates of the loops (`legLvAdj_adjRight_eq`, `conjHatPair_comm_right`). It is natural for the coarse
codes (`secondActRawConj_hom`), given the naturality of the inclusion `ι` of the object into the string of the pairs; so
every multiple `f′` of it, read at the second numbers, has its adjoint commuting with the right actions
(`secondActConj_adj_adjRight`), the side condition `hfr` of `bundleAct_natural_of_string`.

Paper: Lemma 15.68; Lemma 15.57, (L5); Lemma 15.17(a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Legs

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort


/-- **At the place, the right action on `𝒪 ⊗ Vᵛ` is a matrix of `Vᵛ` beside the place**, commuting with the adjoints of
the coordinates of the loops: `l(p_c) r(η) = L_{p_c} ⊗ B^ᵀ`. -/
theorem legLvAdj_adjRight_eq (hpc : IsPlace M bundleSort pc) (b : Bool) (η : G → ℂ) :
    ∃ B : Matrix (Fin q) (Fin q) ℂ,
      (∀ u : stringWire d (loopWord b), (loopHat d b u)ᴴ * B = B * (loopHat d b u)ᴴ) ∧
      adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
          adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) η =
        listLeft (shoreFamily M) bundleSort pc ⊗ₖ vdT B := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨lnum, rnum, hl, hr, a, b', ha, hb, rfl⟩ := hpc
  have hl0 : lnum = 0 := by
    fin_cases lnum
    · rfl
    · exact absurd hl (by decide)
  have hr1 : rnum = 1 := by
    fin_cases rnum
    · exact absurd hr (by decide)
    · rfl
  subst hl0 hr1
  have hlt : (0 : Fin 2) < 1 := by decide
  set c₀ : G := bundleTupOf a b' with hc₀
  have hpcv : ∀ z : G, place (shoreFamily M) bundleSort 0 1 a b' z = if z = c₀ then 1 else 0 := by
    intro z
    rw [place_apply (F := shoreFamily M) (sort := bundleSort) hlt a b' z]
    by_cases h : z = c₀
    · subst h; simp [hc₀, bundleTupOf]
    · have : ¬ (z 0 = a ∧ z 1 = b') := fun ⟨h0, h1⟩ => h (bundleTup_ext z c₀ h0 h1)
      by_cases h0 : z 0 = a
      · simp [h, h0, show ¬ z 1 = b' from fun h1 => this ⟨h0, h1⟩]
      · simp [h, h0]
  set P := (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [false]) bundleSort with hP
  have hA0 : ∀ g : G, (passageBlock (M.L1.pass false) a (g 0))ᴴ = passageBlock (M.L1.pass false) a (g 0) :=
    fun g => L1_refFirst_herm M false a (Or.inl ⟨rfl, ha⟩) (g 0)
  have hA1 : ∀ g : G, (passageBlock (M.L1.pass true) b' (g 1))ᴴ = passageBlock (M.L1.pass true) b' (g 1) :=
    fun g => L1_refFirst_herm M true b' (Or.inr ⟨rfl, hb⟩) (g 1)
  refine ⟨∑ g : G, η g • (passageBlock (M.L1.pass true) b' (g 1) * passageBlock (M.L1.pass false) a (g 0))ᴴ,
    ?_, ?_⟩
  · intro u
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    obtain ⟨h0, -⟩ := loopHat_comm_L1_refFirst (M := M) (d := d) b u false a (Or.inl ⟨rfl, ha⟩) (g 0)
    obtain ⟨h1, -⟩ := loopHat_comm_L1_refFirst (M := M) (d := d) b u true b' (Or.inr ⟨rfl, hb⟩) (g 1)
    have h0' := congrArg Matrix.conjTranspose h0
    have h1' := congrArg Matrix.conjTranspose h1
    simp only [Matrix.conjTranspose_mul, hA0 g, hA1 g] at h0' h1'
    rw [Matrix.conjTranspose_mul, hA0, hA1, ← Matrix.mul_assoc, ← h0', Matrix.mul_assoc, ← h1', Matrix.mul_assoc]
  · have hA := adjRight_bundle_apply hM ((shoreKindCharts M).strCarrier [false]) η
    ext ⟨p, y⟩ ⟨p', y'⟩
    have hblk : ∀ g : G, P (y', g) (c₀, y) =
        vdT (passageBlock (M.L1.pass true) b' (g 1) * passageBlock (M.L1.pass false) a (g 0)) y' y := by
      intro g
      have e := passageBlock_framePassage_pair ((shoreKindCharts M).strCarrier [false]) g c₀
      rw [strCarrier_false_block_eq M false (g 0) (c₀ 0) (hA0 g), strCarrier_false_block_eq M true (g 1) (c₀ 1) (hA1 g),
        vdT_mul] at e
      exact congrFun (congrFun e y') y
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [adjLeft, Matrix.kroneckerMap_apply, listLeft_bundle_apply, Matrix.one_apply, hA, hpcv]
    simp only [ite_mul, zero_mul, one_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    by_cases hp : p = c₀
    · subst hp
      by_cases hp' : p' = c₀
      · subst hp'
        rw [Finset.sum_eq_single c₀ (fun x _ hx => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]) (by simp)]
        rw [Finset.sum_eq_single y (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
        simp only [ite_true, vdT, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
          smul_eq_mul, ← hP, hblk]
        exact Finset.sum_congr rfl fun g _ => mul_comm _ _
      · simp [hp']
    · simp [hp]

/-- **The conjugate pairs commute with a matrix of `𝒪 ⊗ Vᵛ` beside them** whose matrix commutes with the adjoints of
the coordinates of the second loop. -/
theorem conjHatPair_comm_right (b : Bool) (E : Matrix G G ℂ) (B : Matrix (Fin q) (Fin q) ℂ)
    (hB : ∀ u : stringWire d (loopWord b), (loopHat d b u)ᴴ * B = B * (loopHat d b u)ᴴ) :
    conjHatPair M d b * ((1 : Matrix ((G × strType q [true]) × stringWire d (pairWord b))
        ((G × strType q [true]) × stringWire d (pairWord b)) ℂ) ⊗ₖ (E ⊗ₖ vdT B)) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ (E ⊗ₖ vdT B)) * conjHatPair M d b := by
  rw [conjHatPair_eq_sum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, vdT_mul, vdT_mul, hB]

/-- **The conjugate pairs act keeping the lists.** -/
theorem conjHatPair_adjLeft (b : Bool) (η : G → ℂ) :
    conjHatPair M d b * (((adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort η ⊗ₖ
        (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ))) ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort η ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) * conjHatPair M d b := by
  ext ⟨⟨g, c⟩, ⟨g', m⟩⟩ ⟨⟨⟨g₁, c₁⟩, w⟩, ⟨g₂, m₂⟩⟩
  simp only [Matrix.mul_apply, conjHatPair, Matrix.of_apply, Matrix.kroneckerMap_apply, adjLeft, Matrix.one_apply,
    listLeft_bundle_apply, Fintype.sum_prod_type]
  simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero, Prod.mk.injEq, ite_and, Finset.sum_ite_irrel]
  by_cases h1 : g₁ = g
  · subst h1
    by_cases h2 : g' = g₂
    · simp [h2]; ring
    · simp [h2]
  · have h1' : g ≠ g₁ := Ne.symm h1
    simp [h1, h1']

/-- **The action read through a padding commutes with the two actions** when the padding carries the left action and
lands in the cut `M′` of its first leg. -/
theorem conjActsCommute_of_psi (hpc : IsPlace M bundleSort pc) (b : Bool) {T : List Bool}
    (Ψ : Matrix ((G × strType q [true]) × stringWire d (pairWord b)) ((G × strType q T) × (G × strType q [true])) ℂ)
    (hl : ∀ η, Ψ * (adjLeft (Y := strType q T) (shoreFamily M) bundleSort η ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort η ⊗ₖ
        (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) * Ψ)
    (hΨ : (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
      (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) * Ψ = Ψ) :
    ActsCommute M bundleSort (T ++ [true, false]) [true, false]
      (secondActLegsConj M d b * (Ψ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        secondSplitConcat M T) := by
  intro η
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc, secondSplitConcat_adjLeft, ← Matrix.mul_assoc, Matrix.mul_assoc (secondActLegsConj M d b),
      ← mul_kron_one, hl, mul_kron_one, ← Matrix.mul_assoc, secondActLegsConj, Matrix.mul_assoc _ (conjHatPair M d b),
      conjHatPair_adjLeft, ← Matrix.mul_assoc, strConcat_adjLeft]
    simp only [Matrix.mul_assoc]
  · obtain ⟨B, hB, hBe⟩ := legLvAdj_adjRight_eq M d hpc b η
    have hAL : adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) η =
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) η *
          adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc :=
      adjLeft_adjRight_comm (F := shoreFamily M) (sort := bundleSort) ((shoreKindCharts M).strCarrier [false]) pc η
    have hcut := secondActLegsConj_cut M d hpc b Ψ hΨ
    have hcomm := conjHatPair_comm_right M d b (listLeft (shoreFamily M) bundleSort pc) B hB
    rw [← hBe] at hcomm
    have hsr := strConcat_adjRight (K := shoreKindCharts M) (sort := bundleSort) [true] [false] η
    unfold secondActLegsConj at hcut ⊢
    have hcutR : ∀ {E : Type} [Fintype E] (R : Matrix (((G × strType q T) ×
        (G × strType q [true])) × (G × strType q [false])) E ℂ),
        strConcat (shoreKindCharts M) bundleSort [true] [false] * (conjHatPair M d b *
          ((Ψ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) * R)) =
        strConcat (shoreKindCharts M) bundleSort [true] [false] * (conjHatPair M d b *
          ((Ψ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
            (((1 : Matrix ((G × strType q T) × (G × strType q [true]))
              ((G × strType q T) × (G × strType q [true])) ℂ) ⊗ₖ
              adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc) * R))) := by
      intro E _ R
      have := congrArg (· * R) hcut
      simpa only [Matrix.mul_assoc] using this
    simp only [Matrix.mul_assoc]
    rw [hcutR, secondSplitConcat_adjRight, ← Matrix.mul_assoc (_ ⊗ₖ adjLeft (Y := strType q [false]) _ _ pc),
      ← oneKron_mul, ← Matrix.mul_assoc (_ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)),
      kronOne_comm_oneKron, Matrix.mul_assoc, ← Matrix.mul_assoc (conjHatPair M d b), hcomm, hAL, oneKron_mul]
    simp only [← Matrix.mul_assoc]
    rw [hsr]
    simp only [Matrix.mul_assoc]
    rw [mul_assoc_of (conjHatPair_legR M d b).symm, mul_assoc_of (kronOne_comm_oneKron _ _).symm]
    conv_rhs => rw [hcutR]
    rfl

end Legs

section Bundle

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)
  (ι : Matrix (stringWire d (pairWord true)) B.X.Xo ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "G₄" => CodeFamily.Tup (shoreFamily M) bundleSort4

/-- **`Ψ′` through the conjugate hats carries the left action.** -/
theorem secondPsiZConj_adjLeft (η : G → ℂ) :
    secondPsiZConj M xfer roots conj keep positive d hpc B ι *
        (adjLeft (Y := strType q (realPow (wordLen B.X.word))) (shoreFamily M) bundleSort η ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort η ⊗ₖ
          (1 : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true)) ℂ)) *
        secondPsiZConj M xfer roots conj keep positive d hpc B ι :=
  psiZ_adjLeft_of B.base (bundlePlaceW M xfer roots conj keep positive d hpc B) (bundleRho M B) ι η
    (realisation_comm (Corner.placeRealisation_of M xfer roots conj keep positive d bundleSort hpc _ :
      IsRealisation B.base (wordLen B.X.word) (bundleRho M B) (bundleNu M B)) η).2.1

include lxfer in
/-- **The action of a bundle through the conjugate hats, between strings of legs and before its scale, commutes with
the two actions.** -/
theorem secondActRawConj_actsCommute :
    ActsCommute M bundleSort (realPow (wordLen B.X.word) ++ [true, false]) [true, false]
      (secondActRawConj M xfer roots conj keep positive d hpc B ι) :=
  conjActsCommute_of_psi M d hpc true _ (secondPsiZConj_adjLeft M xfer roots conj keep positive d hpc B ι)
    (secondPsiZConj_cut M xfer roots conj keep positive d lxfer hpc B ι)

variable (hι : ∀ c, CommutesPass (objCodePass M xfer roots conj keep positive d B c)
  ((wordCarrier M d (pairWord true)).pass c) ι)

include hι in
/-- **`Ψ′` through the conjugate hats is a map of carriers** for the coarse codes, given the naturality of `ι`. -/
theorem secondPsiZConj_hom :
    CodeFamily.Carrier.Hom ((legStrCar M (realPow (wordLen B.X.word))).tensor (legStrCar M [true]))
      ((legStrCar M [true]).tensor (wordCarrier M d (pairWord true)))
      (secondPsiZConj M xfer roots conj keep positive d hpc B ι) :=
  psiZ_hom_of M xfer roots conj keep positive d B _ _ ι (bundlePlaceW_code M xfer roots conj keep positive d B) hι

include lxfer in
/-- **The action through the conjugate hats is the action at the place after the padding.** -/
theorem secondActRawConj_eq_cut :
    secondActRawConj M xfer roots conj keep positive d hpc B ι =
      conjHatPairCut M d (pc := pc) true * (secondPsiZConj M xfer roots conj keep positive d hpc B ι ⊗ₖ
        (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        secondSplitConcat M (realPow (wordLen B.X.word)) := by
  have hΨ := secondPsiZConj_cut M xfer roots conj keep positive d lxfer hpc B ι
  unfold secondActRawConj
  rw [secondActLegsConj_cut M d hpc true _ hΨ]
  unfold conjHatPairCut secondActLegsConj
  rw [Matrix.mul_assoc (strConcat (shoreKindCharts M) bundleSort [true] [false] * conjHatPair M d true) _
      (_ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)),
    ← Matrix.mul_kronecker_mul, hΨ, Matrix.mul_one,
    Matrix.mul_assoc _ (_ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

include lxfer hι in
/-- **The action of a bundle through the conjugate hats between strings of legs is natural for the coarse codes**,
given the naturality of `ι`. -/
theorem secondActRawConj_hom :
    CodeFamily.Carrier.Hom (legStrCar M (realPow (wordLen B.X.word) ++ [true, false])) (legStrCar M [true, false])
      (secondActRawConj M xfer roots conj keep positive d hpc B ι) := by
  have hS := secondSplitConcat_hom M (realPow (wordLen B.X.word))
  have hK := (secondPsiZConj_hom M xfer roots conj keep positive d hpc B ι hι).kron
    (CodeFamily.Carrier.Hom.id (legStrCar M [false]))
  have h := (hS.comp hK).comp (conjHatPairCut_hom M d hpc true)
  rw [secondActRawConj_eq_cut M xfer roots conj keep positive d lxfer hpc B ι]
  simpa only [Matrix.mul_assoc] using h

include lxfer hι in
/-- **The adjoint of a multiple of the action through the conjugate hats, read at the second numbers, commutes with the
right actions of `𝒪 ⊗ 𝒪'`** (the side condition `hfr` of `bundleAct_natural_of_string` for `J′ = J̄`). -/
theorem secondActConj_adj_adjRight (s : ℂ) (η : G₄ → ℂ) :
    (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (realPow (wordLen B.X.word) ++ [true, false]))
        ((shoreKindCharts M).strCarrier [true, false]) (s • secondActRawConj M xfer roots conj keep positive d hpc B ι))ᴴ *
        adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier [true, false]) η =
      adjRight (shoreFamily M) bundleSort4
          ((shoreKindCharts M).strCarrier (realPow (wordLen B.X.word) ++ [true, false])) η *
        (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (realPow (wordLen B.X.word) ++ [true, false]))
          ((shoreKindCharts M).strCarrier [true, false])
          (s • secondActRawConj M xfer roots conj keep positive d hpc B ι))ᴴ := by
  have hc := CodeFamily.Carrier.Hom.smul s (secondActRawConj_hom M xfer roots conj keep positive d lxfer hpc B ι hι)
  have hact : ActsCommute M bundleSort (realPow (wordLen B.X.word) ++ [true, false]) [true, false]
      (s • secondActRawConj M xfer roots conj keep positive d hpc B ι) := fun η' =>
    actsCommute_smul_of M _ _ (secondActRawConj_actsCommute M xfer roots conj keep positive d lxfer hpc B ι η')
  have h2 : ActsCommute M bundleSort4 (realPow (wordLen B.X.word) ++ [true, false]) [true, false]
      (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (realPow (wordLen B.X.word) ++ [true, false]))
        ((shoreKindCharts M).strCarrier [true, false])
        (s • secondActRawConj M xfer roots conj keep positive d hpc B ι)) := by
    rw [secondNumbersMap_eq_pairHat bundleSort _ _ _ hc]
    exact pairHat_actsCommute (shoreFamily_mixedLiteral (M := M)) hact hc
  exact adj_adjRight_of_actsCommute M h2 η

end Bundle

end SymPlGH.Paper.Section15Steps
