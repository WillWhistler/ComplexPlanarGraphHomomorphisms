module

public import SymPlGH.Paper.Section15StepsBundlesLaws
public import SymPlGH.Paper.Section15StepsBundlesObjectBraid
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyRuleCarrier

/-!
# Section 15.11, Lemma 15.56 (v): the product laws of the passage of the further lists through `𝒩 ⊗ T`

Over `𝒩' = 𝒩 ⊗ ℛ` the further lists `ℛ` (product `m`) pass `𝒩 ⊗ T` by `Φ_T`: first `𝒩` by the inverse `ρ` of the
passage of `𝒩` through them, then the string `T` by the passage of its carrier. This passage is unitary
(`longListPass_unitary`) and has the product law read both ways:

* `rightProductLaw_of_leftProductLaw`: for a unitary passage the leftward product law gives the rightward one,
  `Φ (m ⊗ 1) = (1 ⊗ m)(Φ Φ)`;
* `framePassage_tensor`: the passage of the lists through a tensor of carriers is the successive passage;
* `tailRho_leftProductLaw`: `ρ` respects the product of `ℛ`, the product being natural for the codes;
* `longPhi_leftProductLaw`, `longPhi_rightProductLaw`: the two laws for `Φ_T`;
* `objLongPassage_leftProductLaw`: the leftward law for the passage of `ℛ` through `X ⊗ (𝒩 ⊗ T)`, for an object `X`
  of grade zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Unitary

variable {N R : Type} [Fintype N] [DecidableEq N] [Fintype R] [DecidableEq R]

/-- **The rightward product law of a unitary passage**: if `Φ` is unitary and `Φ^*` respects the product, then
`Φ (m ⊗ 1) = (1 ⊗ m)(Φ Φ)`, in coordinates. -/
theorem rightProductLaw_of_leftProductLaw (Φ : Matrix (N × R) (R × N) ℂ) (m : Matrix R (R × R) ℂ)
    (hu : Φ * Φᴴ = 1 ∧ Φᴴ * Φ = 1) (h : LeftProductLaw Φ m) :
    ∀ (h₃ h₂ : N) (k k' u : R), ∑ s', Φ (h₃, k) (s', h₂) * m s' (k', u) =
      ∑ a, ∑ b, ∑ h₅, m k (a, b) * Φ (h₃, a) (k', h₅) * Φ (h₅, b) (u, h₂) := by
  rw [leftProductLaw_iff] at h
  unfold CommutesPass at h
  have hS := successiveCablePassage_unitary Φ Φ hu.2 hu.1 hu.2 hu.1
  have e : successiveCarrierPassage Φᴴ Φᴴ = (successiveCablePassage Φ Φ)ᴴ := by
    rw [successiveCarrierPassage, conjTranspose_conjTranspose]
  rw [e] at h
  have key : Φ * (m ⊗ₖ (1 : Matrix N N ℂ)) = ((1 : Matrix N N ℂ) ⊗ₖ m) * successiveCablePassage Φ Φ := by
    calc Φ * (m ⊗ₖ (1 : Matrix N N ℂ))
        = Φ * ((m ⊗ₖ (1 : Matrix N N ℂ)) * ((successiveCablePassage Φ Φ)ᴴ * successiveCablePassage Φ Φ)) := by
          rw [hS.1, Matrix.mul_one]
      _ = Φ * (Φᴴ * ((1 : Matrix N N ℂ) ⊗ₖ m)) * successiveCablePassage Φ Φ := by
          rw [h]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc, hu.1, Matrix.one_mul]
  intro h₃ h₂ k k' u
  have e2 := congrFun (congrFun key (h₃, k)) ((k', u), h₂)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero] at e2
  rw [e2]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Unitary

section Tail

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)

/-- **The passage of the lists through a tensor of carriers is the successive passage.** -/
theorem framePassage_tensor {U Y : Type} [Fintype U] [DecidableEq U] [Fintype Y] [DecidableEq Y]
    (P₁ : F.Carrier U) (P₂ : F.Carrier Y) :
    F.framePassage (P₁.tensor P₂) s = successiveCarrierPassage (F.framePassage P₁ s) (F.framePassage P₂ s) := by
  have h := congrArg Matrix.conjTranspose (listRhoPass_tensor F s P₁ P₂)
  rw [listRhoPass, conjTranspose_conjTranspose] at h
  rw [h, successiveCarrierPassage]

/-- **`ρ` respects the product of the further lists**: the passage of `ℛ` through `𝒩` has the leftward product law,
the product of `ℛ` being natural for the codes. -/
theorem tailRho_leftProductLaw :
    LeftProductLaw (listRhoPass F s (longTailCarrier F t)) (F.frameMul t) := by
  rw [leftProductLaw_iff, listRhoPass, conjTranspose_conjTranspose]
  unfold CommutesPass
  rw [← framePassage_tensor]
  exact framePassage_hom_kron (SymPlGH.Paper.Section15.frameMul_hom F t) s

/-- **The leftward product law of `Φ_T`**, the passage of `ℛ` through `𝒩 ⊗ T`. -/
theorem longPhi_leftProductLaw {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier Y) :
    LeftProductLaw (successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pc t))
      (F.frameMul t) :=
  leftProductLaw_successive _ _ _ (tailRho_leftProductLaw F s t) (leftProductLaw_framePassage F t Pc)

/-- **The rightward product law of `Φ_T`**:
`∑_{s′} Φ_T((h₃, k), (s′, h₂)) m(s′, (k′, u)) = ∑_{a, b, h₅} m(k, (a, b)) Φ_T((h₃, a), (k′, h₅)) Φ_T((h₅, b), (u, h₂))`. -/
theorem longPhi_rightProductLaw {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier Y) :
    ∀ (h₃ h₂ : F.Tup s × Y) (k k' u : F.Tup t),
      ∑ s', successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pc t) (h₃, k) (s', h₂) *
          F.frameMul t s' (k', u) =
        ∑ a, ∑ b, ∑ h₅, F.frameMul t k (a, b) *
          successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pc t) (h₃, a) (k', h₅) *
          successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pc t) (h₅, b) (u, h₂) :=
  rightProductLaw_of_leftProductLaw _ _ (longListPass_unitary F s t Pc) (longPhi_leftProductLaw F s t Pc)

end Tail

/-! ### The passage of the further lists through `X ⊗ (𝒩 ⊗ T)` -/

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  {N Pt : ℕ} {s : Fin N → Bool} (t : Fin Pt → Bool) {pc : (shoreFamily M).Tup s → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) s (shoreFineWires M d) pc (padded T)}
  {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) (CodeFamily.appendSort t s) (shoreFineWires M d)
    ((shoreFamily M).appendedConst t s pc) (padded T)}

/-- **The leftward product law for the passage of the further lists through `X ⊗ (𝒩 ⊗ Y)`** (Lemma 15.56, (v)):
`Φ_N` is the passage through an object `X` of grade zero after `Φ_Y`, the passage through `𝒩` and the string `Y`. -/
theorem objLongPassage_leftProductLaw (hpc : IsPlace M s pc)
    (hFP : ∀ (T : List Bool) (b : Bool), PassBeside (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
      (finePassOf (FP' T) b) (finePassOf (FP T) b) (listRhoPass (shoreFamily M) t (fineCarrier M d b)))
    (X : GradeZeroRange M d s pc FP) (hk' : (GradeZeroRange.longer M d t X FP').KeepsAll)
    (Y : List Bool) :
    LeftProductLaw (successiveCarrierPassage (objRhoOf M d X.word X.incl t)ᴴ
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier Y) t)))
      ((shoreFamily M).frameMul t) :=
  leftProductLaw_successive _ _ _ (objRho_leftProductLaw M d t hpc hFP X hk')
    (longPhi_leftProductLaw (shoreFamily M) s t ((shoreKindCharts M).strCarrier Y))

end SymPlGH.Paper.Section15Steps
