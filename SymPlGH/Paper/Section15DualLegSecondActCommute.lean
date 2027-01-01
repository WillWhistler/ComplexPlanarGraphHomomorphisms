module

public import SymPlGH.Paper.Section15DualLegSecondActLegs

/-!
# Lemma 15.68 for `J′`: the action between strings of legs commutes with the two actions

The action `f′` of the bundle of `J′` between strings of legs (`secondActString`) commutes with the left and the right
actions of `𝒪` (`secondActString_actsCommute`), as at the shore: the padding `Ψ′` carries the left action and lands in
the cut `M′` of its first leg, so `f′` reads only the part of the last leg `Vᵛ` at the place, where the right action is
a matrix of `Vᵛ` beside the place commuting with the coordinates of the second loop (`legLv_adjRight_eq`,
`secondHatPair_comm_right`). Read at the second numbers of `𝒪 ⊗ 𝒪'`, its adjoint then commutes with the right actions
(`secondActString_adj_adjRight`), given the naturality of `f′` for the coarse codes.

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

theorem vdT_conjTranspose (A : Matrix (Fin q) (Fin q) ℂ) : (vdT A)ᴴ = vdT Aᴴ := by
  ext o i; rfl

/-- The blocks of the passage of the coarse classes through `Vᵛ` out of a self-adjoint block of `V`. -/
theorem strCarrier_false_block_eq (s : Bool) (x x' : (shoreFamily M).X s)
    (hO : (passageBlock (M.L1.pass s) x' x)ᴴ = passageBlock (M.L1.pass s) x' x) :
    passageBlock (((shoreKindCharts M).strCarrier [false]).pass s) x x' = vdT (passageBlock (M.L1.pass s) x' x) := by
  rw [← Matrix.conjTranspose_conjTranspose (passageBlock (((shoreKindCharts M).strCarrier [false]).pass s) x x'),
    strCarrier_false_block_adj s x x' hO, vdT_conjTranspose, hO]

/-- **The blocks of the passage of the coarse classes through `V` out of the distinguished classes, with the
distinguished class first, are self-adjoint.** -/
theorem L1_refFirst_herm (s : Bool) (x : (shoreFamily M).X s)
    (hx : (s = false ∧ HEq x S.charts.left.referenceClass) ∨ (s = true ∧ HEq x S.charts.right.referenceClass))
    (x' : (shoreFamily M).X s) :
    (passageBlock (M.L1.pass s) x x')ᴴ = passageBlock (M.L1.pass s) x x' := by
  have hC := (pair.classRefinement M.hadamard S.charts).2.2.1
  have hD := (pair.classRefinement M.hadamard S.charts).2.2.2.1
  rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  · obtain rfl := eq_of_heq hx
    obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite S.charts
    obtain ⟨σ, hσ⟩ := S.charts.left.exists_perm_passageBlock_ref_out S.charts.leftForm M.hadamard.transpose
      (fun k _ _ h => entL.pointBlock_offDiag k h)
    have e : passageBlock (M.L1.pass false) S.charts.left.referenceClass x' =
        fineLeftOuter S.charts.right S.charts.left (σ x') := by
      rw [M.L1_leftBlock, hσ x', Matrix.diagonal_transpose]
      ext a c
      rw [fineLeftOuter_apply hC, Matrix.diagonal_apply]
      by_cases h : a = c
      · subst h; simp
      · simp [h]
    rw [e]
    exact fineLeftOuter_conjTranspose S.charts.right S.charts.left hC (σ x')
  · obtain rfl := eq_of_heq hx
    have e : passageBlock (M.L1.pass true) S.charts.right.referenceClass x' =
        fineRightOuter S.charts.right S.charts.left x' := by
      erw [M.L1_rightBlock]
      rw [S.charts.right.passageBlock_chargedPassage_ref_into S.charts.rightForm M.hadamard x',
        OddSupportPair.ShoreMatrices.transport_classDiag_eq_fineRightOuter (charts := S.charts) hD]
    rw [e]
    exact fineRightOuter_conjTranspose S.charts.right S.charts.left x'

/-- **At the place, the right action on `𝒪 ⊗ Vᵛ` is a matrix of `Vᵛ` beside the place**, commuting with the coordinates
of the loops: `l(p_c) r(η) = L_{p_c} ⊗ B^ᵀ`. -/
theorem legLv_adjRight_eq (hpc : IsPlace M bundleSort pc) (η : G → ℂ) :
    ∃ B : Matrix (Fin q) (Fin q) ℂ, (∀ u : stringWire d (loopWord false), loopHat d false u * B = B * loopHat d false u) ∧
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
    obtain ⟨h0, -⟩ := loopHat_comm_L1_refFirst (M := M) (d := d) false u false a (Or.inl ⟨rfl, ha⟩) (g 0)
    obtain ⟨h1, -⟩ := loopHat_comm_L1_refFirst (M := M) (d := d) false u true b' (Or.inr ⟨rfl, hb⟩) (g 1)
    rw [Matrix.conjTranspose_mul, hA0, hA1, ← Matrix.mul_assoc, h0, Matrix.mul_assoc, h1, Matrix.mul_assoc]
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

/-- **The pairs commute with a matrix of `𝒪 ⊗ Vᵛ` beside them** whose matrix commutes with the coordinates of the
second loop. -/
theorem secondHatPair_comm_right (E : Matrix G G ℂ) (B : Matrix (Fin q) (Fin q) ℂ)
    (hB : ∀ u : stringWire d (loopWord false), loopHat d false u * B = B * loopHat d false u) :
    secondHatPair M d * ((1 : Matrix ((G × strType q [true]) × stringWire d (pairWord false))
        ((G × strType q [true]) × stringWire d (pairWord false)) ℂ) ⊗ₖ (E ⊗ₖ vdT B)) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ (E ⊗ₖ vdT B)) * secondHatPair M d := by
  rw [secondHatPair_eq_sum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, vdT_mul, vdT_mul, hB]

/-- **The action read through a padding commutes with the two actions** when the padding carries the left action and
lands in the cut `M′` of its first leg. -/
theorem secondActsCommute_of_psi (hpc : IsPlace M bundleSort pc) {T : List Bool}
    (Ψ : Matrix ((G × strType q [true]) × stringWire d (pairWord false)) ((G × strType q T) × (G × strType q [true])) ℂ)
    (hl : ∀ η, Ψ * (adjLeft (Y := strType q T) (shoreFamily M) bundleSort η ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort η ⊗ₖ
        (1 : Matrix (stringWire d (pairWord false)) (stringWire d (pairWord false)) ℂ)) * Ψ)
    (hΨ : (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
      (1 : Matrix (stringWire d (pairWord false)) (stringWire d (pairWord false)) ℂ)) * Ψ = Ψ) :
    ActsCommute M bundleSort (T ++ [true, false]) [true, false]
      (secondActLegs M d * (Ψ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        secondSplitConcat M T) := by
  intro η
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc, secondSplitConcat_adjLeft, ← Matrix.mul_assoc, Matrix.mul_assoc (secondActLegs M d),
      ← mul_kron_one, hl, mul_kron_one, ← Matrix.mul_assoc, secondActLegs, Matrix.mul_assoc _ (secondHatPair M d),
      secondHatPair_adjLeft, ← Matrix.mul_assoc, strConcat_adjLeft]
    simp only [Matrix.mul_assoc]
  · obtain ⟨B, hB, hBe⟩ := legLv_adjRight_eq M d hpc η
    have hAL : adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) η =
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) η *
          adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc :=
      adjLeft_adjRight_comm (F := shoreFamily M) (sort := bundleSort) ((shoreKindCharts M).strCarrier [false]) pc η
    have hcut := secondActLegs_cut M d hpc Ψ hΨ
    have hcomm := secondHatPair_comm_right M d (listLeft (shoreFamily M) bundleSort pc) B hB
    rw [← hBe] at hcomm
    have hsr := strConcat_adjRight (K := shoreKindCharts M) (sort := bundleSort) [true] [false] η
    unfold secondActLegs at hcut ⊢
    have hcutR : ∀ {E : Type} [Fintype E] (R : Matrix (((G × strType q T) ×
        (G × strType q [true])) × (G × strType q [false])) E ℂ),
        strConcat (shoreKindCharts M) bundleSort [true] [false] * (secondHatPair M d *
          ((Ψ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) * R)) =
        strConcat (shoreKindCharts M) bundleSort [true] [false] * (secondHatPair M d *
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
      kronOne_comm_oneKron, Matrix.mul_assoc, ← Matrix.mul_assoc (secondHatPair M d), hcomm, hAL, oneKron_mul]
    simp only [← Matrix.mul_assoc]
    rw [hsr]
    simp only [Matrix.mul_assoc]
    rw [mul_assoc_of (secondHatPair_legR M d).symm, mul_assoc_of (kronOne_comm_oneKron _ _).symm]
    conv_rhs => rw [hcutR]
    rfl

end Legs

section SecondWire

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

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "G₄" => CodeFamily.Tup (shoreFamily M) bundleSort4

set_option quotPrecheck false in
set_option hygiene false in
local notation "TJ" => pairRealStr M xfer roots conj keep positive d hpc false

include lxfer in
/-- **The action of the bundle of `J′` between strings of legs, before its scale, commutes with the two actions.** -/
theorem secondActRaw_actsCommute :
    ActsCommute M bundleSort (TJ ++ [true, false]) [true, false] (secondActRaw M xfer roots conj keep positive d hpc) :=
  secondActsCommute_of_psi M d hpc _ (secondPsiZ_adjLeft M xfer roots conj keep positive d hpc)
    (secondPsiZ_cut M xfer roots conj keep positive d lxfer hpc)

include lxfer in
/-- **The action of the bundle of `J′` between strings of legs commutes with the two actions.** -/
theorem secondActString_actsCommute :
    ActsCommute M bundleSort (TJ ++ [true, false]) [true, false]
      (secondActString M xfer roots conj keep positive d hpc) := fun η =>
  actsCommute_smul_of M _ _ (secondActRaw_actsCommute M xfer roots conj keep positive d lxfer hpc η)

include lxfer in
/-- **The action read at the second numbers commutes with the two actions of `𝒪 ⊗ 𝒪'`**, given its naturality for the
coarse codes. -/
theorem secondActStringSecond_actsCommute_of
    (hc : CodeFamily.Carrier.Hom (legStrCar M (TJ ++ [true, false])) (legStrCar M [true, false])
      (secondActString M xfer roots conj keep positive d hpc)) :
    ActsCommute M bundleSort4 (TJ ++ [true, false]) [true, false]
      (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (TJ ++ [true, false]))
        ((shoreKindCharts M).strCarrier [true, false]) (secondActString M xfer roots conj keep positive d hpc)) := by
  rw [secondNumbersMap_eq_pairHat bundleSort _ _ _ hc]
  exact pairHat_actsCommute (shoreFamily_mixedLiteral (M := M))
    (secondActString_actsCommute M xfer roots conj keep positive d lxfer hpc) hc

include lxfer in
/-- **The adjoint of the action read at the second numbers commutes with the right actions of `𝒪 ⊗ 𝒪'`** (the side
condition `hfr` of `bundleAct_natural_of_string` for `J′`), given the naturality of `f′` for the coarse codes. -/
theorem secondActString_adj_adjRight
    (hc : CodeFamily.Carrier.Hom (legStrCar M (TJ ++ [true, false])) (legStrCar M [true, false])
      (secondActString M xfer roots conj keep positive d hpc)) (η : G₄ → ℂ) :
    (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (TJ ++ [true, false]))
        ((shoreKindCharts M).strCarrier [true, false]) (secondActString M xfer roots conj keep positive d hpc))ᴴ *
        adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier [true, false]) η =
      adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier (TJ ++ [true, false])) η *
        (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (TJ ++ [true, false]))
          ((shoreKindCharts M).strCarrier [true, false]) (secondActString M xfer roots conj keep positive d hpc))ᴴ :=
  adj_adjRight_of_actsCommute M (secondActStringSecond_actsCommute_of M xfer roots conj keep positive d lxfer hpc hc) η

end SecondWire

end SymPlGH.Paper.Section15Steps
