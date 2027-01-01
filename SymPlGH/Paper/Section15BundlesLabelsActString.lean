module

public import SymPlGH.Paper.Section15BundlesLabelsActUnit
public import SymPlGH.Paper.Section15BundlesStringMapsRules
public import SymPlGH.Paper.Section15StepsBundlesCrossRealised
public import SymPlGH.Paper.Section15StepsLiftsPassagesConcrete
public import SymPlGH.Paper.Section15StepsLiftsCrossRealisableSorts
public import SymPlGH.Paper.Section15StepsLiftsPaddingsRealisable
public import SymPlGH.Paper.Section15StepsDoubledChartLegs
public import SymPlGH.Paper.Section15BundlesLabelsActNaturalAlgebra
public import SymPlGH.Paper.Section15StepsLiftsLoopHatComm
public import SymPlGH.Paper.Section15BundlesReferencePointLiteral
public import SymPlGH.Paper.Section15StepsBundlesPhiNatural
public import SymPlGH.Paper.Section15StepsBundlesCoarseCarrier
public import SymPlGH.Paper.Section15BundlesLabelsActCoarse
public import SymPlGH.Paper.Section15BundlesSecondNumbersPairHat
public import SymPlGH.Paper.Section15BundlesPairLegsAnchored

/-!
# Lemma 15.68: the action of the bundles of `J` and `J′` read between strings of legs

Lemma 15.68 ((5d), the action commutes with the passages of the bundles), Lemmas 15.46, 15.57, (L5).

With the lift of `J` realised by `ρ` into `𝒪 ⊗ T_J` (`ρ^* ρ = ν`), the action `υ_J` of the bundle on the doubled wire
becomes a map between strings of legs, `f = c^{-1/2} ν⁻¹ υ̂ (ρ^* ⊗ 1) : 𝒪 ⊗ T_J Vᵛ V → 𝒪 ⊗ Vᵛ V`: the string `T_J Vᵛ`
is split over `𝒪`, the lift is carried past `Vᵛ` by `ψ`, and the pairs act on `Vᵛ V` (`pairActString`). It commutes
with the two actions of `𝒪`, it reads `υ_J` on the realisation (`bundlePairAct_eq_pairActString`), and the lift of
every bundle carries it; renumbered to the second numbers of `𝒪 ⊗ 𝒪'` (`pairActStringSecond`) it is carried by the lift
of every bundle at the first numbers.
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

/-- The realised string `T_J` of the bundle of `J` or `J′`. -/
abbrev pairRealStr (hpc : IsPlace M bundleSort pc) (b : Bool) : List Bool :=
  realPow (wordLen (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word)

/-- The realisation `ρ` of the bundle of `J` or `J′`. -/
abbrev pairReal (hpc : IsPlace M bundleSort pc) (b : Bool) :
    Matrix (G × strType q (pairRealStr M xfer roots conj keep positive d hpc b))
      (pairLoopsBundle M xfer roots conj keep positive d hpc b).L ℂ :=
  bundleReal M xfer roots conj keep positive d hpc (pairLoopsBundle M xfer roots conj keep positive d hpc b).X
    (pairLoopsBundle M xfer roots conj keep positive d hpc b).i (pairLoopsBundle M xfer roots conj keep positive d hpc b).hi
    (pairLoopsBundle M xfer roots conj keep positive d hpc b).hii

/-- A lift of the string `W` of `J` (the four letters) at the place. -/
noncomputable abbrev pairStrLift (hpc : IsPlace M bundleSort pc) (b : Bool) :
    LiftedString (M := M) (d := d) (sort := bundleSort) (pc := pc)
      (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))
      (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word :=
  Classical.choice ((Corner.bothSides_lifts_exist M xfer roots conj keep positive d
    (Corner.bothSides_capConcat_rows M xfer roots conj keep positive)
    (Corner.bothSides_capConcat_cols M xfer roots conj keep positive) hpc).2 _)

/-- The realisation `ρ_W = J_W A_W` of the lift of the string of `J`. -/
abbrev pairStrReal (hpc : IsPlace M bundleSort pc) (b : Bool) :
    Matrix (G × strType q (pairRealStr M xfer roots conj keep positive d hpc b))
      (pairStrLift M xfer roots conj keep positive d hpc b).Λ.L ℂ :=
  realOfString (placeReadout M d bundleSort pc (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc))
    (pairStrLift M xfer roots conj keep positive d hpc b)

/-- **The lift of the string carried past `Vᵛ`, read on the realisation**: `ψ_W (ρ_W^* ⊗ 1)`, a map
`(𝒪 ⊗ T_J) ⊗ (𝒪 ⊗ Vᵛ) → (𝒪 ⊗ Vᵛ) ⊗ W`. -/
abbrev pairPsiReal (hpc : IsPlace M bundleSort pc) (b : Bool) :
    Matrix ((G × strType q [false]) × stringWire d (pairWord b))
      ((G × strType q (pairRealStr M xfer roots conj keep positive d hpc b)) × (G × strType q [false])) ℂ :=
  (pairStrLift M xfer roots conj keep positive d hpc b).Λ.ψ *
    ((pairStrReal M xfer roots conj keep positive d hpc b)ᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))

/-- **The splitting of `𝒪 ⊗ T Vᵛ V`** into `((𝒪 ⊗ T) ⊗_𝒪 (𝒪 ⊗ Vᵛ)) ⊗_𝒪 (𝒪 ⊗ V)`: the adjoints of the
concatenations. -/
def splitConcat (T : List Bool) :
    Matrix (((G × strType q T) × (G × strType q [false])) × (G × strType q [true]))
      (G × strType q (T ++ [false, true])) ℂ :=
  ((strConcat (shoreKindCharts M) bundleSort T [false])ᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
    (strConcatTo (shoreKindCharts M) bundleSort (T ++ [false]) [true] (T ++ [false, true]) (by simp))ᴴ

/-- **A pair acts on `(𝒪 ⊗ Vᵛ) ⊗ (𝒪 ⊗ V)`** (Lemma 15.68): a coordinate `w₁ ⊗ w₂` of `W` acts by `ŵ₁` on the letter
`Vᵛ` from the right and by `ŵ₂` on the letter `V` from the left, the lists kept. -/
def hatPair (b : Bool) :
    Matrix ((G × strType q [false]) × (G × strType q [true]))
      (((G × strType q [false]) × stringWire d (pairWord b)) × (G × strType q [true])) ℂ :=
  Matrix.of fun o i => ((if o.1.1 = i.1.1.1 then (1 : ℂ) else 0) * (if o.2.1 = i.2.1 then (1 : ℂ) else 0)) *
    (loopHat d b (pairSplit d b i.1.2).1 i.1.1.2.1 o.1.2.1 * loopHat d b (pairSplit d b i.1.2).2 o.2.2.1 i.2.2.1)

/-- **The pairs act on `𝒪 ⊗ Vᵛ V`**: the action `hatPair` followed by the concatenation. -/
def pairActLegs (b : Bool) :
    Matrix (G × strType q [false, true]) (((G × strType q [false]) × stringWire d (pairWord b)) × (G × strType q [true])) ℂ :=
  strConcat (shoreKindCharts M) bundleSort [false] [true] * hatPair M d b

/-! ### The two actions -/

theorem kronOne_comm_oneKron {A B U V : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] (X : Matrix A B ℂ) (Y : Matrix U V ℂ) :
    (X ⊗ₖ (1 : Matrix U U ℂ)) * ((1 : Matrix B B ℂ) ⊗ₖ Y) = ((1 : Matrix A A ℂ) ⊗ₖ Y) * (X ⊗ₖ (1 : Matrix V V ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one]

theorem mul_assoc_of {A B B' C E : Type} [Fintype B] [Fintype B'] [Fintype C] {X : Matrix A B ℂ} {Y : Matrix B C ℂ}
    {X' : Matrix A B' ℂ} {Y' : Matrix B' C ℂ} (h : X * Y = X' * Y') (R : Matrix C E ℂ) :
    X * (Y * R) = X' * (Y' * R) := by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]

theorem oneKron_mul {A U V W : Type} [Fintype A] [DecidableEq A] [Fintype V] (X : Matrix U V ℂ) (Y : Matrix V W ℂ) :
    (1 : Matrix A A ℂ) ⊗ₖ (X * Y) = ((1 : Matrix A A ℂ) ⊗ₖ X) * ((1 : Matrix A A ℂ) ⊗ₖ Y) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem mul_kron_one {A B C W : Type} [Fintype B] [Fintype W] [DecidableEq W] (X : Matrix A B ℂ)
    (Y : Matrix B C ℂ) : (X * Y) ⊗ₖ (1 : Matrix W W ℂ) = (X ⊗ₖ (1 : Matrix W W ℂ)) * (Y ⊗ₖ (1 : Matrix W W ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- The left multiplication of the lists of one label of each side is diagonal. -/
theorem listLeft_bundle_apply (η : G → ℂ) (z x : G) :
    listLeft (shoreFamily M) bundleSort η z x = if x = z then η z else 0 := by
  simp only [listLeft, leftMulM, Matrix.of_apply, frameMul_bundleSort (shoreFamily_mixedLiteral (M := M))]
  by_cases h : x = z
  · subst h; simp
  · simp [h]

/-- The adjoint of a concatenation carries the left action. -/
theorem strConcatTo_adjoint_adjLeft (S S' U : List Bool) (h : S ++ S' = U) (η : G → ℂ) :
    (strConcatTo (shoreKindCharts M) bundleSort S S' U h)ᴴ * adjLeft (Y := strType q U) (shoreFamily M) bundleSort η =
      (adjLeft (Y := strType q S) (shoreFamily M) bundleSort η ⊗ₖ
        (1 : Matrix (G × strType q S') (G × strType q S') ℂ)) *
        (strConcatTo (shoreKindCharts M) bundleSort S S' U h)ᴴ := by
  obtain ⟨η', h1⟩ := listLeft_star (shoreFamily M) bundleSort η
  have hS : (adjLeft (Y := strType q S) (shoreFamily M) bundleSort η')ᴴ =
      adjLeft (Y := strType q S) (shoreFamily M) bundleSort η := by
    rw [adjLeft, adjLeft, conjTranspose_kronecker, conjTranspose_one, ← h1, conjTranspose_conjTranspose]
  have hU : (adjLeft (Y := strType q U) (shoreFamily M) bundleSort η')ᴴ =
      adjLeft (Y := strType q U) (shoreFamily M) bundleSort η := by
    rw [adjLeft, adjLeft, conjTranspose_kronecker, conjTranspose_one, ← h1, conjTranspose_conjTranspose]
  have e := congrArg conjTranspose (strConcatTo_adjLeft (shoreKindCharts M) bundleSort S S' U h η')
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hS, hU] at e
  exact e.symm

/-- The adjoint of a concatenation carries the right action. -/
theorem strConcatTo_adjoint_adjRight (S S' U : List Bool) (h : S ++ S' = U) (η : G → ℂ) :
    (strConcatTo (shoreKindCharts M) bundleSort S S' U h)ᴴ *
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier U) η =
      ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier S') η) *
        (strConcatTo (shoreKindCharts M) bundleSort S S' U h)ᴴ := by
  subst h
  exact strConcat_adjoint_adjRight S S' η

/-- **The splitting carries the left action.** -/
theorem splitConcat_adjLeft (T : List Bool) (η : G → ℂ) :
    splitConcat M T * adjLeft (Y := strType q (T ++ [false, true])) (shoreFamily M) bundleSort η =
      ((adjLeft (Y := strType q T) (shoreFamily M) bundleSort η ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) * splitConcat M T := by
  unfold splitConcat
  rw [Matrix.mul_assoc, strConcatTo_adjoint_adjLeft, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, strConcatTo_adjoint_adjLeft, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **The splitting carries the right action** to that on the last leg. -/
theorem splitConcat_adjRight (T : List Bool) (η : G → ℂ) :
    splitConcat M T * adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier (T ++ [false, true])) η =
      ((1 : Matrix ((G × strType q T) × (G × strType q [false])) ((G × strType q T) × (G × strType q [false])) ℂ) ⊗ₖ
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) η) * splitConcat M T := by
  unfold splitConcat
  rw [Matrix.mul_assoc, strConcatTo_adjoint_adjRight, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- The realisation of the lift of the string of `J` is a realisation. -/
theorem pairStrReal_isRealisation (hpc : IsPlace M bundleSort pc) (b : Bool) :
    IsRealisation (pairStrLift M xfer roots conj keep positive d hpc b)
      (wordLen (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word)
      (pairStrReal M xfer roots conj keep positive d hpc b)
      (placeScale pair (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word) :=
  ((Corner.bothSides_stringReadout M xfer roots conj keep positive d hpc
    (Corner.bothSides_lifts_exist M xfer roots conj keep positive d
      (Corner.bothSides_capConcat_rows M xfer roots conj keep positive)
      (Corner.bothSides_capConcat_cols M xfer roots conj keep positive) hpc).2).1.1 _ _).1

/-- **`ψ_W (ρ_W^* ⊗ 1)` carries the left action.** -/
theorem pairPsiReal_adjLeft (hpc : IsPlace M bundleSort pc) (b : Bool) (η : G → ℂ) :
    pairPsiReal M xfer roots conj keep positive d hpc b *
        (adjLeft (Y := strType q (pairRealStr M xfer roots conj keep positive d hpc b)) (shoreFamily M) bundleSort η ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η ⊗ₖ
          (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) *
        pairPsiReal M xfer roots conj keep positive d hpc b := by
  have hc := (realisation_comm (pairStrReal_isRealisation M xfer roots conj keep positive d hpc b) η).2.1
  unfold pairPsiReal
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hc, mul_kron_one, ← Matrix.mul_assoc,
    (pairStrLift M xfer roots conj keep positive d hpc b).Λ.ψ_left η, Matrix.mul_assoc]

/-- **The pairs act keeping the lists**: `hatPair` carries the left action on the first factor. -/
theorem hatPair_adjLeft (b : Bool) (η : G → ℂ) :
    hatPair M d b * (((adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η ⊗ₖ
        (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ))) ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) * hatPair M d b := by
  ext ⟨⟨g, c⟩, ⟨g', m⟩⟩ ⟨⟨⟨g₁, c₁⟩, w⟩, ⟨g₂, m₂⟩⟩
  simp only [Matrix.mul_apply, hatPair, Matrix.of_apply, Matrix.kroneckerMap_apply, adjLeft, Matrix.one_apply,
    listLeft_bundle_apply, Fintype.sum_prod_type]
  simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const_zero, Prod.mk.injEq, ite_and, Finset.sum_ite_irrel]
  by_cases h1 : g₁ = g
  · subst h1
    by_cases h2 : g' = g₂ <;> simp [h2] <;> ring
  · have h1' : g ≠ g₁ := Ne.symm h1
    simp [h1, h1']

/-- A matrix of `V` read on the letter `V`. -/
abbrev vM (A : Matrix (Fin q) (Fin q) ℂ) : Matrix (strType q [true]) (strType q [true]) ℂ :=
  Matrix.of fun o i => A o.1 i.1

theorem vM_mul (A B : Matrix (Fin q) (Fin q) ℂ) : vM A * vM B = vM (A * B) := by
  ext o i
  simp only [vM, Matrix.mul_apply, Matrix.of_apply]
  let e : Fin q ≃ strType q [true] := ⟨fun j => (j, ()), fun t => t.1, fun _ => rfl, fun _ => rfl⟩
  exact Fintype.sum_equiv e.symm (fun m : strType q [true] => A o.1 m.1 * B m.1 i.1)
    (fun j : Fin q => A o.1 j * B j i.1) (fun m => rfl)

theorem vM_add (A B : Matrix (Fin q) (Fin q) ℂ) : vM A + vM B = vM (A + B) := by
  ext o i; rfl

theorem vM_conjTranspose (A : Matrix (Fin q) (Fin q) ℂ) : (vM A)ᴴ = vM Aᴴ := by
  ext o i; rfl

theorem vM_sum {ι : Type} (t : Finset ι) (A : ι → Matrix (Fin q) (Fin q) ℂ) : ∑ k ∈ t, vM (A k) = vM (∑ k ∈ t, A k) := by
  ext o i
  simp [vM, Matrix.sum_apply]

theorem vM_smul (c : ℂ) (A : Matrix (Fin q) (Fin q) ℂ) : c • vM A = vM (c • A) := by
  ext o i; rfl

/-- The blocks of the passage of the coarse classes through the letter `V` are those through `V`. -/
theorem strCarrier_true_block (s : Bool) (x x' : (shoreFamily M).X s) :
    passageBlock (((shoreKindCharts M).strCarrier [true]).pass s) x x' = vM (passageBlock (M.L1.pass s) x x') := by
  ext o i
  have e : passageBlock (((shoreKindCharts M).strCarrier [true]).pass s) x x' =
      ∑ k, passageBlock (M.L1.pass s) k x' ⊗ₖ passageBlock ((CodeFamily.Carrier.unitC (shoreFamily M)).pass s) x k :=
    CodeFamily.Carrier.passageBlock_tensor _ _ s x x'
  rw [e, Matrix.sum_apply]
  rw [Finset.sum_eq_single x (fun k _ hk => by
    rw [Matrix.kroneckerMap_apply, CodeFamily.Carrier.unitC_block, if_neg (Ne.symm hk), Matrix.zero_apply, mul_zero])
    (by simp)]
  rw [Matrix.kroneckerMap_apply, CodeFamily.Carrier.unitC_block, if_pos rfl]
  have h1 : (1 : Matrix (strType q []) (strType q []) ℂ) o.2 i.2 = 1 := by
    rw [show o.2 = i.2 from rfl]; exact Matrix.one_apply_eq _
  rw [h1, mul_one]
  rfl

/-- **At the place, the right action on `𝒪 ⊗ V` is a matrix of `V` beside the place**: `l(p_c) r(η) = L_{p_c} ⊗ B`,
`B = Σ_b η_b (B_{b←c})^*`, the blocks of the passage of the lists through `V` out of the place. -/
theorem legMs_adjRight_eq (hpc : IsPlace M bundleSort pc) (η : G → ℂ) :
    ∃ B : Matrix (Fin q) (Fin q) ℂ, (∀ u : Matrix (Fin q) (Fin q) ℂ,
        (∀ s (x x' : (shoreFamily M).X s), ((s = false ∧ HEq x S.charts.left.referenceClass) ∨
          (s = true ∧ HEq x S.charts.right.referenceClass)) →
          u * passageBlock (M.L1.pass s) x' x = passageBlock (M.L1.pass s) x' x * u ∧
          u * (passageBlock (M.L1.pass s) x' x)ᴴ = (passageBlock (M.L1.pass s) x' x)ᴴ * u) → u * B = B * u) ∧
      legMs (q := q) bundleSort pc * adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) η =
        listLeft (shoreFamily M) bundleSort pc ⊗ₖ vM B := by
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
  set P := (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [true]) bundleSort with hP
  refine ⟨∑ g : G, η g • (passageBlock (M.L1.pass false) (g 0) a * passageBlock (M.L1.pass true) (g 1) b')ᴴ, ?_, ?_⟩
  · intro u hu
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have h0 := (hu false a (g 0) (Or.inl ⟨rfl, ha⟩)).2
    have h1 := (hu true b' (g 1) (Or.inr ⟨rfl, hb⟩)).2
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h0, Matrix.mul_assoc]
  · have hA := adjRight_bundle_apply hM ((shoreKindCharts M).strCarrier [true]) η
    ext ⟨p, y⟩ ⟨p', y'⟩
    have hblk : ∀ g : G, P (y', g) (c₀, y) =
        (passageBlock (M.L1.pass false) (g 0) a * passageBlock (M.L1.pass true) (g 1) b') y'.1 y.1 := by
      intro g
      have e := passageBlock_framePassage_pair ((shoreKindCharts M).strCarrier [true]) g c₀
      rw [strCarrier_true_block, strCarrier_true_block, vM_mul] at e
      exact congrFun (congrFun e y') y
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [legMs, adjLeft, Matrix.kroneckerMap_apply, listLeft_bundle_apply, Matrix.one_apply, hA, hpcv]
    simp only [ite_mul, zero_mul, one_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    by_cases hp : p = c₀
    · subst hp
      by_cases hp' : p' = c₀
      · subst hp'
        rw [Finset.sum_eq_single c₀ (fun x _ hx => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]) (by simp)]
        rw [Finset.sum_eq_single y (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
        simp only [if_true, vM, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
          smul_eq_mul, ← hP, hblk]
        exact Finset.sum_congr rfl fun g _ => mul_comm _ _
      · simp [hp']
    · simp [hp]

/-- The action of the first loop of a coordinate on `𝒪 ⊗ Vᵛ`. -/
def hatFirst (b : Bool) (w : stringWire d (pairWord b)) :
    Matrix (G × strType q [false]) ((G × strType q [false]) × stringWire d (pairWord b)) ℂ :=
  Matrix.of fun o i => (if i.2 = w then (1 : ℂ) else 0) * (if o.1 = i.1.1 then (1 : ℂ) else 0) *
    loopHat d b (pairSplit d b w).1 i.1.2.1 o.2.1

/-- **`hatPair` is the sum over the coordinates of the actions of the two loops.** -/
theorem hatPair_eq_sum (b : Bool) :
    hatPair M d b = ∑ w, hatFirst M d b w ⊗ₖ ((1 : Matrix G G ℂ) ⊗ₖ vM (loopHat d b (pairSplit d b w).2)) := by
  ext ⟨⟨g, c⟩, ⟨g', m⟩⟩ ⟨⟨⟨g₁, c₁⟩, w⟩, ⟨g₂, m₂⟩⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single w (fun w' _ hw => by
    simp [hatFirst, Matrix.kroneckerMap_apply, Ne.symm hw]) (by simp)]
  simp only [hatPair, hatFirst, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, vM, if_true, one_mul]
  by_cases h1 : g = g₁ <;> by_cases h2 : g' = g₂ <;> simp [h1, h2] <;> ring

/-- **The pairs commute with a matrix of `𝒪 ⊗ V` beside them** whose matrix of `V` commutes with the coordinates of
the second loop. -/
theorem hatPair_comm_right (b : Bool) (E : Matrix G G ℂ) (B : Matrix (Fin q) (Fin q) ℂ)
    (hB : ∀ u : stringWire d (loopWord b), loopHat d b u * B = B * loopHat d b u) :
    hatPair M d b * ((1 : Matrix ((G × strType q [false]) × stringWire d (pairWord b))
        ((G × strType q [false]) × stringWire d (pairWord b)) ℂ) ⊗ₖ (E ⊗ₖ vM B)) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ (E ⊗ₖ vM B)) * hatPair M d b := by
  rw [hatPair_eq_sum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, vM_mul, vM_mul, hB]

/-- The coordinates of a loop commute with the blocks of the passage of the lists through `V` out of the place. -/
theorem loopHat_comm_B (hpc : IsPlace M bundleSort pc) (b : Bool) (η : G → ℂ) :
    ∃ B : Matrix (Fin q) (Fin q) ℂ, (∀ u : stringWire d (loopWord b), loopHat d b u * B = B * loopHat d b u) ∧
      legMs (q := q) bundleSort pc * adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) η =
        listLeft (shoreFamily M) bundleSort pc ⊗ₖ vM B := by
  obtain ⟨B, hB, he⟩ := legMs_adjRight_eq M hpc η
  refine ⟨B, fun u => hB _ fun s x x' hx => ?_, he⟩
  obtain ⟨h1, h2⟩ := loopHat_comm_L1_ref (M := M) (d := d) b u s x hx x'
  exact ⟨h1, by rw [h2]; exact h1⟩

theorem actsCommute_smul_of {T T' : List Bool} {η : G → ℂ}
    (X : Matrix (G × strType q T') (G × strType q T) ℂ) (c : ℂ)
    (h : X * adjLeft (shoreFamily M) bundleSort η = adjLeft (shoreFamily M) bundleSort η * X ∧
      X * adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T) η =
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T') η * X) :
    (c • X) * adjLeft (shoreFamily M) bundleSort η = adjLeft (shoreFamily M) bundleSort η * (c • X) ∧
      (c • X) * adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T) η =
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T') η * (c • X) :=
  ⟨by rw [Matrix.smul_mul, h.1, Matrix.mul_smul], by rw [Matrix.smul_mul, h.2, Matrix.mul_smul]⟩

/-- The selection of a coordinate of `W` beside `𝒪 ⊗ Vᵛ`. -/
def selW (b : Bool) (w : stringWire d (pairWord b)) :
    Matrix (G × strType q [false]) ((G × strType q [false]) × stringWire d (pairWord b)) ℂ :=
  Matrix.of fun h i => if i.2 = w ∧ i.1 = h then 1 else 0

theorem hatFirst_eq (b : Bool) (w : stringWire d (pairWord b)) :
    hatFirst M d b w = (loopHatH d b (pairSplit d b w).1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) *
      selW M d b w := by
  ext ⟨g, c⟩ ⟨⟨g₁, c₁⟩, w'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single g₁ (fun x _ hx => Finset.sum_eq_zero fun y _ => by
    simp [selW, Ne.symm hx]) (by simp), Finset.sum_eq_single c₁ (fun y _ hy => by simp [selW, Ne.symm hy]) (by simp)]
  simp only [hatFirst, selW, loopHatH, vdualAct, Matrix.of_apply, and_true, true_and]
  by_cases h1 : w' = w <;> by_cases h2 : g = g₁ <;> simp [h1, h2]

theorem selW_kron (b : Bool) (w : stringWire d (pairWord b)) (X : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) :
    selW M d b w * (X ⊗ₖ (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) = X * selW M d b w := by
  ext h ⟨h', w'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [selW, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]
  by_cases h1 : w' = w
  · subst h1; simp
  · simp [h1, Ne.symm h1]

/-- **The loops keep the cut of `H`.** -/
theorem hatPair_cut_left (hpc : IsPlace M bundleSort pc) (b : Bool) :
    (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
        hatPair M d b =
      hatPair M d b * ((legHs (shoreKindCharts M) bundleSort pc ⊗ₖ
        (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) := by
  rw [hatPair_eq_sum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hatFirst_eq,
    Matrix.mul_assoc, selW_kron, ← Matrix.mul_assoc, ← Matrix.mul_assoc, loopHatH_comm_legHs hpc]

theorem vM_one : vM (1 : Matrix (Fin q) (Fin q) ℂ) = 1 := by
  ext o i
  simp only [vM, Matrix.of_apply, Matrix.one_apply]
  by_cases h : o = i
  · subst h; simp
  · have : o.1 ≠ i.1 := fun e => h (Prod.ext e (Subsingleton.elim _ _))
    simp [h, this]

theorem legMs_eq_vM : legMs (q := q) bundleSort pc = listLeft (shoreFamily M) bundleSort pc ⊗ₖ vM 1 := by
  rw [vM_one]

theorem hatPair_legMs (b : Bool) :
    hatPair M d b * ((1 : Matrix ((G × strType q [false]) × stringWire d (pairWord b))
      ((G × strType q [false]) × stringWire d (pairWord b)) ℂ) ⊗ₖ legMs (q := q) bundleSort pc) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ legMs (q := q) bundleSort pc) *
        hatPair M d b := by
  rw [legMs_eq_vM M]
  exact hatPair_comm_right M d b _ 1 (fun u => by rw [Matrix.mul_one, Matrix.one_mul])

/-- **The action reads only the part of the last leg at the place**: `f = f (1 ⊗ l(p_c))`. -/
theorem pairActLegs_cut (hpc : IsPlace M bundleSort pc) (b : Bool) {T : List Bool}
    (Ψ : Matrix ((G × strType q [false]) × stringWire d (pairWord b)) ((G × strType q T) × (G × strType q [false])) ℂ)
    (hΨ : (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ
      (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) * Ψ = Ψ) :
    pairActLegs M d b * (Ψ ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      pairActLegs M d b * (Ψ ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
        ((1 : Matrix ((G × strType q (T)) × (G × strType q [false]))
          ((G × strType q (T)) × (G × strType q [false])) ℂ) ⊗ₖ
          legMs (q := q) bundleSort pc) := by
  have hbal := strConcat_balance (K := shoreKindCharts M) (sort := bundleSort) [false] [true] pc
  have hL : hatPair M d b * ((1 : Matrix ((G × strType q [false]) × stringWire d (pairWord b))
      ((G × strType q [false]) × stringWire d (pairWord b)) ℂ) ⊗ₖ legMs (q := q) bundleSort pc) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ legMs (q := q) bundleSort pc) *
        hatPair M d b := by
    rw [legMs_eq_vM M]
    exact hatPair_comm_right M d b _ 1 (fun u => by rw [Matrix.mul_one, Matrix.one_mul])
  unfold pairActLegs
  calc strConcat (shoreKindCharts M) bundleSort [false] [true] * hatPair M d b *
        (Ψ ⊗ₖ 1)
      = strConcat (shoreKindCharts M) bundleSort [false] [true] * hatPair M d b *
          (((legHs (shoreKindCharts M) bundleSort pc ⊗ₖ 1) ⊗ₖ 1) *
            (Ψ ⊗ₖ 1)) := by
        rw [← mul_kron_one, hΨ]
    _ = strConcat (shoreKindCharts M) bundleSort [false] [true] *
          ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ legMs (q := q) bundleSort pc) *
          hatPair M d b * (Ψ ⊗ₖ 1) := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (hatPair M d b), ← hatPair_cut_left M d hpc b,
          ← Matrix.mul_assoc, hbal]
    _ = _ := by
        rw [Matrix.mul_assoc _ _ (hatPair M d b), ← hL, Matrix.mul_assoc, Matrix.mul_assoc,
          ← kronOne_comm_oneKron]
        simp only [Matrix.mul_assoc]

/-- **The action read through a padding commutes with the two actions** when the padding carries the left action and
lands in the cut of `H`. -/
theorem actsCommute_of_psi (hpc : IsPlace M bundleSort pc) (b : Bool) {T : List Bool}
    (Ψ : Matrix ((G × strType q [false]) × stringWire d (pairWord b)) ((G × strType q T) × (G × strType q [false])) ℂ)
    (hl : ∀ η, Ψ * (adjLeft (Y := strType q T) (shoreFamily M) bundleSort η ⊗ₖ
        (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η ⊗ₖ
        (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) * Ψ)
    (hΨ : (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ
      (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) * Ψ = Ψ) :
    ActsCommute M bundleSort (T ++ [false, true]) [false, true]
      (pairActLegs M d b * (Ψ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) * splitConcat M T) := by
  intro η
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc, splitConcat_adjLeft, ← Matrix.mul_assoc, Matrix.mul_assoc (pairActLegs M d b),
      ← mul_kron_one, hl, mul_kron_one, ← Matrix.mul_assoc, pairActLegs, Matrix.mul_assoc _ (hatPair M d b),
      hatPair_adjLeft, ← Matrix.mul_assoc, strConcat_adjLeft]
    simp only [Matrix.mul_assoc]
  · obtain ⟨B, hB, hBe⟩ := loopHat_comm_B M d hpc b η
    have hAL : legMs (q := q) bundleSort pc *
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) η =
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) η * legMs (q := q) bundleSort pc :=
      adjLeft_adjRight_comm (F := shoreFamily M) (sort := bundleSort) ((shoreKindCharts M).strCarrier [true]) pc η
    have hcut := pairActLegs_cut M d hpc b Ψ hΨ
    have hcomm := hatPair_comm_right M d b (listLeft (shoreFamily M) bundleSort pc) B hB
    rw [← hBe] at hcomm
    have hsr := strConcat_adjRight (shoreKindCharts M) bundleSort [false] [true] η
    unfold pairActLegs at hcut ⊢
    have hcutR : ∀ {E : Type} [Fintype E] (R : Matrix (((G × strType q (T)) ×
        (G × strType q [false])) × (G × strType q [true])) E ℂ),
        strConcat (shoreKindCharts M) bundleSort [false] [true] * (hatPair M d b *
          ((Ψ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) * R)) =
        strConcat (shoreKindCharts M) bundleSort [false] [true] * (hatPair M d b *
          ((Ψ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
            (((1 : Matrix ((G × strType q (T)) × (G × strType q [false]))
              ((G × strType q (T)) × (G × strType q [false])) ℂ) ⊗ₖ
              legMs (q := q) bundleSort pc) * R))) := by
      intro E _ R
      have := congrArg (· * R) hcut
      simpa only [Matrix.mul_assoc] using this
    simp only [Matrix.mul_assoc]
    rw [hcutR, splitConcat_adjRight, ← Matrix.mul_assoc (_ ⊗ₖ legMs (q := q) bundleSort pc),
      ← oneKron_mul, ← Matrix.mul_assoc (_ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)),
      kronOne_comm_oneKron, Matrix.mul_assoc, ← Matrix.mul_assoc (hatPair M d b), hcomm, hAL, oneKron_mul]
    simp only [← Matrix.mul_assoc]
    rw [hsr]
    simp only [Matrix.mul_assoc]
    rw [mul_assoc_of (hatPair_legMs M d b).symm, mul_assoc_of (kronOne_comm_oneKron _ _).symm]
    conv_rhs => rw [hcutR]
    rfl


/-- The inclusion of the object of the bundle into its string `W`. -/
abbrev pairInclW (hpc : IsPlace M bundleSort pc) (b : Bool) :
    Matrix (stringWire d (pairWord b)) (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.Xo ℂ :=
  (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl

/-- **The lift of `J` carried past `Vᵛ`, read on the realisation and in the string**: `(1 ⊗ ι) ψ_J (ρ^* ⊗ 1)`, a map
`(𝒪 ⊗ T_J) ⊗ (𝒪 ⊗ Vᵛ) → (𝒪 ⊗ Vᵛ) ⊗ W`. -/
abbrev pairPsiZ0 (hpc : IsPlace M bundleSort pc) (b : Bool) :
    Matrix ((G × strType q [false]) × (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.Xo)
      ((G × strType q (pairRealStr M xfer roots conj keep positive d hpc b)) × (G × strType q [false])) ℂ :=
  (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.ψ *
    (((pairReal M xfer roots conj keep positive d hpc b)ᴴ :
      Matrix (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.L
        (G × strType q (pairRealStr M xfer roots conj keep positive d hpc b)) ℂ) ⊗ₖ
      (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))

abbrev pairPsiZ (hpc : IsPlace M bundleSort pc) (b : Bool) :
    Matrix ((G × strType q [false]) × stringWire d (pairWord b))
      ((G × strType q (pairRealStr M xfer roots conj keep positive d hpc b)) × (G × strType q [false])) ℂ :=
  ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      pairInclW M xfer roots conj keep positive d hpc b) * pairPsiZ0 M xfer roots conj keep positive d hpc b

theorem pairReal_isRealisation (hpc : IsPlace M bundleSort pc) (b : Bool) :
    IsRealisation (pairLoopsBundle M xfer roots conj keep positive d hpc b).base
      (wordLen (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word)
      (pairReal M xfer roots conj keep positive d hpc b)
      (placeScale pair (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word) :=
  Corner.placeRealisation_of M xfer roots conj keep positive d bundleSort hpc _

theorem pairPsiZ0_adjLeft (hpc : IsPlace M bundleSort pc) (b : Bool) (η : G → ℂ) :
    pairPsiZ0 M xfer roots conj keep positive d hpc b *
        (adjLeft (Y := strType q (pairRealStr M xfer roots conj keep positive d hpc b)) (shoreFamily M) bundleSort η ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η ⊗ₖ
          (1 : Matrix (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.Xo
            (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.Xo ℂ)) *
        pairPsiZ0 M xfer roots conj keep positive d hpc b := by
  have hc := (realisation_comm (pairReal_isRealisation M xfer roots conj keep positive d hpc b) η).2.1
  unfold pairPsiZ0
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hc, mul_kron_one, ← Matrix.mul_assoc,
    (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.ψ_left η, Matrix.mul_assoc]

theorem pairPsiZ_adjLeft (hpc : IsPlace M bundleSort pc) (b : Bool) (η : G → ℂ) :
    pairPsiZ M xfer roots conj keep positive d hpc b *
        (adjLeft (Y := strType q (pairRealStr M xfer roots conj keep positive d hpc b)) (shoreFamily M) bundleSort η ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η ⊗ₖ
          (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) *
        pairPsiZ M xfer roots conj keep positive d hpc b := by
  unfold pairPsiZ
  rw [Matrix.mul_assoc, pairPsiZ0_adjLeft, ← Matrix.mul_assoc, ← kronOne_comm_oneKron, Matrix.mul_assoc]

theorem pairPsiZ_cut (hpc : IsPlace M bundleSort pc) (b : Bool) :
    (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ
      (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) *
        pairPsiZ M xfer roots conj keep positive d hpc b = pairPsiZ M xfer roots conj keep positive d hpc b := by
  obtain ⟨-, hQi, -⟩ := isPlace_legs hpc
  have hQh := ((isPlace_facts hpc).2.1 _ ((shoreKindCharts M).strCarrier [false])).2
  have hψ := (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.psi_cut_left hQh hQi
  unfold pairPsiZ pairPsiZ0
  rw [← Matrix.mul_assoc, kronOne_comm_oneKron, Matrix.mul_assoc, ← Matrix.mul_assoc _
    (pairLoopsBundle M xfer roots conj keep positive d hpc b).base.Λ.ψ, hψ]

/-- **The action of the bundle of `J` (`b = true`) or `J′` (`b = false`) between strings of legs** (Lemma 15.68): `f`
on `𝒪 ⊗ T_J Vᵛ V`, the string split over `𝒪`, the realisation read back by `ρ^*`, the lift carried past `Vᵛ` by `ψ` and
read in the string `W` of the object, the pairs acting on `Vᵛ V`, scaled by `c^{-1/2} ν⁻¹`. -/
def pairActString (hpc : IsPlace M bundleSort pc) (b : Bool) :
    Matrix (G × strType q [false, true]) (G × strType q (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true])) ℂ :=
  ((((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc b) : ℝ) : ℂ)) *
      ((placeScale pair (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word : ℝ) : ℂ))⁻¹ •
    (pairActLegs M d b *
      (pairPsiZ M xfer roots conj keep positive d hpc b ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
      splitConcat M (pairRealStr M xfer roots conj keep positive d hpc b))

theorem pairActString_actsCommute (hpc : IsPlace M bundleSort pc) (b : Bool) :
    ActsCommute M bundleSort (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true]) [false, true]
      (pairActString M xfer roots conj keep positive d hpc b) := fun η =>
  actsCommute_smul_of M _ _ (actsCommute_of_psi M d hpc b _ (pairPsiZ_adjLeft M xfer roots conj keep positive d hpc b)
    (pairPsiZ_cut M xfer roots conj keep positive d hpc b) η)

/-! ### Naturality for the coarse codes -/

/-- The carrier of the coarse codes on `𝒪 ⊗ T`. -/
abbrev legStrCar (T : List Bool) : (shoreFamily M).Carrier (G × strType q T) :=
  (SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).tensor ((shoreKindCharts M).strCarrier T)

theorem hom_of_commutesPass {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {P : (shoreFamily M).Carrier X} {Q : (shoreFamily M).Carrier Y} {f : Matrix Y X ℂ}
    (h : ∀ c, CommutesPass (P.pass c) (Q.pass c) f) : CodeFamily.Carrier.Hom P Q f :=
  fun c a b => (commutesPass_iff_block _ _ _).1 (h c) a b

/-- **A concatenation of strings with lists adjoined is natural for the coarse codes.** -/
theorem strConcatTo_hom (S S' U : List Bool) (h : S ++ S' = U) :
    CodeFamily.Carrier.Hom ((legStrCar M S).tensor (legStrCar M S')) (legStrCar M U) (strConcatTo (shoreKindCharts M) bundleSort S S' U h) := by
  refine hom_of_commutesPass M fun c => ?_
  have k := strConcatTo_longStrPass (shoreKindCharts M) bundleSort ![c] S S' U h
  rw [longStrPass, longStrPass, longStrPass, longTailCarrier, listStrPass_one, listStrPass_one, listStrPass_one,
    successive_reindexLabel] at k
  rw [CodeFamily.Carrier.tensor_pass]
  exact commutesPass_of_reindexLabel _ k

/-- **The splitting is natural for the coarse codes.** -/
theorem splitConcat_hom (T : List Bool) :
    CodeFamily.Carrier.Hom (legStrCar M (T ++ [false, true])) (((legStrCar M T).tensor (legStrCar M [false])).tensor (legStrCar M [true]))
      (splitConcat M T) :=
  (strConcatTo_hom M (T ++ [false]) [true] (T ++ [false, true]) (by simp)).adjoint.comp
    ((strConcatTo_hom M T [false] (T ++ [false]) rfl).adjoint.kron (CodeFamily.Carrier.Hom.id _))

/-- The action at the doubled wire with its middle at the place, read on `H ⊗ W ⊗ M`. -/
abbrev hatPairCut (b : Bool) :
    Matrix (G × strType q [false, true])
      (((G × strType q [false]) × stringWire d (pairWord b)) × (G × strType q [true])) ℂ :=
  strConcat (shoreKindCharts M) bundleSort [false] [true] * hatPair M d b *
    ((legHs (shoreKindCharts M) bundleSort pc ⊗ₖ (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) ⊗ₖ
      legMs (q := q) bundleSort pc)

/-- **The action between strings of legs is the action at the place after the padding.** -/
theorem pairActString_eq_cut (hpc : IsPlace M bundleSort pc) (b : Bool) :
    pairActLegs M d b * (pairPsiZ M xfer roots conj keep positive d hpc b ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
        splitConcat M (pairRealStr M xfer roots conj keep positive d hpc b) =
      hatPairCut M d (pc := pc) b * (pairPsiZ M xfer roots conj keep positive d hpc b ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
        splitConcat M (pairRealStr M xfer roots conj keep positive d hpc b) := by
  rw [pairActLegs_cut M d hpc b _ (pairPsiZ_cut M xfer roots conj keep positive d hpc b)]
  unfold hatPairCut pairActLegs
  rw [Matrix.mul_assoc (strConcat (shoreKindCharts M) bundleSort [false] [true] * hatPair M d b) _ (_ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)),
    ← Matrix.mul_kronecker_mul, pairPsiZ_cut, Matrix.mul_one, Matrix.mul_assoc _ (_ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **The action between strings of legs is natural for the coarse codes**, given the naturality of the padding and of
the action at the place. -/
theorem pairActString_hom_of (hpc : IsPlace M bundleSort pc) (b : Bool)
    (h1 : CodeFamily.Carrier.Hom ((legStrCar M (pairRealStr M xfer roots conj keep positive d hpc b)).tensor (legStrCar M [false]))
      ((legStrCar M [false]).tensor (wordCarrier M d (pairWord b))) (pairPsiZ M xfer roots conj keep positive d hpc b))
    (h3 : CodeFamily.Carrier.Hom (((legStrCar M [false]).tensor (wordCarrier M d (pairWord b))).tensor (legStrCar M [true]))
      (legStrCar M [false, true]) (hatPairCut M d (pc := pc) b)) :
    CodeFamily.Carrier.Hom (legStrCar M (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true]))
      (legStrCar M [false, true]) (pairActString M xfer roots conj keep positive d hpc b) := by
  have hS := splitConcat_hom M (pairRealStr M xfer roots conj keep positive d hpc b)
  have hK : CodeFamily.Carrier.Hom
      (((legStrCar M (pairRealStr M xfer roots conj keep positive d hpc b)).tensor (legStrCar M [false])).tensor (legStrCar M [true]))
      (((legStrCar M [false]).tensor (wordCarrier M d (pairWord b))).tensor (legStrCar M [true]))
      (pairPsiZ M xfer roots conj keep positive d hpc b ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) :=
    h1.kron (CodeFamily.Carrier.Hom.id (legStrCar M [true]))
  have h := (hS.comp hK).comp h3
  unfold pairActString
  rw [pairActString_eq_cut]
  refine CodeFamily.Carrier.Hom.smul _ ?_
  simpa only [Matrix.mul_assoc] using h

local notation "G₄" => CodeFamily.Tup (shoreFamily M) bundleSort4

/-- **The action renumbered to the second numbers of `𝒪 ⊗ 𝒪'`**: the base lists carried to the second numbers by the
further lists and the block braid. -/
abbrev pairActStringSecond (hpc : IsPlace M bundleSort pc) (b : Bool) :
    Matrix (G₄ × strType q [false, true]) (G₄ × strType q (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true])) ℂ :=
  secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true]))
    ((shoreKindCharts M).strCarrier [false, true]) (pairActString M xfer roots conj keep positive d hpc b)

section HomOf

variable (hpc : IsPlace M bundleSort pc) (b : Bool)
  (hc : CodeFamily.Carrier.Hom (legStrCar M (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true]))
      (legStrCar M [false, true]) (pairActString M xfer roots conj keep positive d hpc b))

include hc in
theorem pairActStringSecond_eq_pairHat :
    pairActStringSecond M xfer roots conj keep positive d hpc b =
      pairHat bundleSort (pairActString M xfer roots conj keep positive d hpc b) :=
  secondNumbersMap_eq_pairHat bundleSort _ _ _ hc

include hc in
theorem pairActStringSecond_actsCommute_of :
    ActsCommute M bundleSort4 (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true]) [false, true]
      (pairActStringSecond M xfer roots conj keep positive d hpc b) := by
  rw [pairActStringSecond_eq_pairHat M xfer roots conj keep positive d hpc b hc]
  exact pairHat_actsCommute (shoreFamily_mixedLiteral (M := M))
    (pairActString_actsCommute M xfer roots conj keep positive d hpc b) hc

end HomOf

/-- A map commuting with the right actions has an adjoint commuting with them. -/
theorem adj_adjRight_of_actsCommute {T T' : List Bool}
    {f : Matrix (G₄ × strType q T') (G₄ × strType q T) ℂ} (hf : ActsCommute M bundleSort4 T T' f) (η : G₄ → ℂ) :
    fᴴ * adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier T') η =
      adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier T) η * fᴴ := by
  obtain ⟨η', h⟩ := listRight_star (shoreFamily M) bundleSort4 η
  have hY : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (P : (shoreFamily M).Carrier Y),
      (adjRight (shoreFamily M) bundleSort4 P η')ᴴ = adjRight (shoreFamily M) bundleSort4 P η := by
    intro Y _ _ P
    have e : (adjRight (shoreFamily M) bundleSort4 P η)ᴴ = adjRight (shoreFamily M) bundleSort4 P η' := by
      rw [adjRight_eq_conj, adjRight_eq_conj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_kronecker, conjTranspose_one, h, Matrix.mul_assoc]
    rw [← e, conjTranspose_conjTranspose]
  have k := congrArg conjTranspose (hf η').2
  rw [conjTranspose_mul, conjTranspose_mul, hY, hY] at k
  exact k.symm

end SymPlGH.Paper.Section15Steps
