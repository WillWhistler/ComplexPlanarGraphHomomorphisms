module

public import SymPlGH.Paper.Section15SecondWireActString
public import SymPlGH.Paper.Section15DualLegSecondWireNatural

/-!
# Lemma 15.68 for `J′`: the splitting, the pairs and the lift past `V` carry the left action

The pieces of the action `f′` of the bundle of `J′` between strings of legs (`secondActString`) carry the left action of
`𝒪` and the cuts of the legs, as at the shore (Lemma 15.68):

* `secondSplitConcat_adjLeft`, `secondSplitConcat_adjRight`, `secondSplitConcat_hom`: the splitting of `𝒪 ⊗ T V Vᵛ`
  carries the left action, carries the right action to the last leg `Vᵛ`, and is natural for the coarse codes;
* `secondHatPair_adjLeft`: the pairs act keeping the lists;
* `psiZ_adjLeft_of`, `secondPsiZ_adjLeft`: `Ψ′` carries the left action.

Paper: Lemma 15.68; Lemma 15.43, (L3); Lemma 15.17(a).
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

/-- **The splitting carries the left action.** -/
theorem secondSplitConcat_adjLeft (T : List Bool) (η : G → ℂ) :
    secondSplitConcat M T * adjLeft (Y := strType q (T ++ [true, false])) (shoreFamily M) bundleSort η =
      ((adjLeft (Y := strType q T) (shoreFamily M) bundleSort η ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) ⊗ₖ
        (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) * secondSplitConcat M T := by
  unfold secondSplitConcat
  rw [Matrix.mul_assoc, strConcatTo_adjoint_adjLeft, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, strConcatTo_adjoint_adjLeft, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **The splitting carries the right action** to that on the last leg `Vᵛ`. -/
theorem secondSplitConcat_adjRight (T : List Bool) (η : G → ℂ) :
    secondSplitConcat M T *
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier (T ++ [true, false])) η =
      ((1 : Matrix ((G × strType q T) × (G × strType q [true])) ((G × strType q T) × (G × strType q [true])) ℂ) ⊗ₖ
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) η) * secondSplitConcat M T := by
  unfold secondSplitConcat
  rw [Matrix.mul_assoc, strConcatTo_adjoint_adjRight, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **The splitting is natural for the coarse codes.** -/
theorem secondSplitConcat_hom (T : List Bool) :
    CodeFamily.Carrier.Hom (legStrCar M (T ++ [true, false]))
      (((legStrCar M T).tensor (legStrCar M [true])).tensor (legStrCar M [false])) (secondSplitConcat M T) :=
  (strConcatTo_hom M (T ++ [true]) [false] (T ++ [true, false]) (by simp)).adjoint.comp
    ((strConcatTo_hom M T [true] (T ++ [true]) rfl).adjoint.kron (CodeFamily.Carrier.Hom.id _))

/-- **The pairs act keeping the lists**: `secondHatPair` carries the left action on the first factor. -/
theorem secondHatPair_adjLeft (η : G → ℂ) :
    secondHatPair M d * (((adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort η ⊗ₖ
        (1 : Matrix (stringWire d (pairWord false)) (stringWire d (pairWord false)) ℂ))) ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort η ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) * secondHatPair M d := by
  ext ⟨⟨g, c⟩, ⟨g', m⟩⟩ ⟨⟨⟨g₁, c₁⟩, w⟩, ⟨g₂, m₂⟩⟩
  simp only [Matrix.mul_apply, secondHatPair, Matrix.of_apply, Matrix.kroneckerMap_apply, adjLeft, Matrix.one_apply,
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

end Legs

section Cut

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [true]
set_option quotPrecheck false in
set_option hygiene false in
local notation "Qm" => adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc

/-- **`(1 ⊗ ι) ψ′ (ρ^* ⊗ 1)` carries the left action** when `ρ^*` does. -/
theorem psiZ_adjLeft_of {T : List Bool} {Wd : Type} [Fintype Wd] [DecidableEq Wd]
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (W : Matrix Y.Λ.L (G × Xo) ℂ)
    (ρ : Matrix (G × strType q T) Y.Λ.L ℂ) (ι : Matrix Wd Xo ℂ) (η : G → ℂ)
    (hc : ρᴴ * adjLeft (Y := strType q T) (shoreFamily M) bundleSort η = Y.Λ.bim.l η * ρᴴ) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ ι) * (psiV Y W * (ρᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ))) *
        (adjLeft (Y := strType q T) (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix Wd Wd ℂ)) *
        (((1 : Matrix Gm Gm ℂ) ⊗ₖ ι) * (psiV Y W * (ρᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)))) := by
  have hR := (Y.isPass [true]).2.2.1 η
  have h1 : (ρᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
      (adjLeft (Y := strType q T) (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (ρᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hc, Matrix.one_mul]
  rw [psiV]
  simp only [Matrix.mul_assoc]
  rw [h1, mul_assoc_of hR, mul_assoc_of (kronOne_comm_oneKron _ _).symm, mul_assoc_of (kronOne_comm_oneKron _ _).symm]

end Cut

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "BJ" => pairLoopsBundle M xfer roots conj keep positive d hpc false

set_option quotPrecheck false in
set_option hygiene false in
local notation "TJ" => pairRealStr M xfer roots conj keep positive d hpc false

/-- **`Ψ′` carries the left action**, from `𝒪 ⊗ T_{J′}` to `𝒪 ⊗ V`. -/
theorem secondPsiZ_adjLeft (η : G → ℂ) :
    secondPsiZ M xfer roots conj keep positive d hpc *
        (adjLeft (Y := strType q TJ) (shoreFamily M) bundleSort η ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort η ⊗ₖ
          (1 : Matrix (stringWire d (pairWord false)) (stringWire d (pairWord false)) ℂ)) *
        secondPsiZ M xfer roots conj keep positive d hpc :=
  psiZ_adjLeft_of (BJ).base (secondWireW M xfer roots conj keep positive d hpc)
    (pairReal M xfer roots conj keep positive d hpc false) (BJ).X.incl η
    (realisation_comm (pairReal_isRealisation M xfer roots conj keep positive d hpc false) η).2.1

end SecondWire

end SymPlGH.Paper.Section15Steps
