module

public import SymPlGH.Paper.Section15StepsBundlesLiftRight
public import SymPlGH.Paper.Section15StepsBundlesLongHost
public import SymPlGH.Paper.Section15StepsLiftsContractionColumnPlace
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyGradeZero

/-!
# Section 15.11, Lemma 15.56: the lift over the longer lists, at the passages of Lemma 15.39

For an object `X` of grade zero at a place of `𝒩`, at the passages of Lemma 15.39, and the list algebra
`𝒩' = 𝒩 ⊗ ℛ` with further numbers: the passage `Φ_N` of `ℛ` through `X ⊗ M` (`longerPassN`) is unitary, respects the
product of `ℛ`, carries its unit across and is natural for the right action of `𝒩`; the embedding `J` carries the
projection of the lift over `𝒩` onto that over `𝒩'` (`longHost_core`). Hence, for every isometry `i` onto the range
of the projection of the lift over `𝒩`:

* `longer_besidePass_comm`: the passage `Ψ` of `ℛ` through `X ⊗ H ⊗ M` commutes with the projection;
* `longer_tau_unitary`, `longer_tau_passage`: the passage `τ` of `ℛ` through the lift is unitary and satisfies
  (13.passage) for the product of `ℛ`.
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

section Longer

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
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin Pt → Bool) {pc : (shoreFamily M).Tup s → ℂ} (c : ℝ)

/-- **The passage of the further lists through `X ⊗ M`**: through `M = l(p_c)(𝒩 ⊗ V)` (the lists, then `V`), then
through the object `X` (the compression of the letterwise passage). -/
abbrev longerPassN (hpc : IsPlace M s pc) (X : GradeZeroRange M d s pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T))) :
    Matrix ((X.Xo × ((shoreFamily M).Tup s × strType q [true])) × (shoreFamily M).Tup t)
      ((shoreFamily M).Tup t × (X.Xo × ((shoreFamily M).Tup s × strType q [true]))) ℂ :=
  successiveCarrierPassage (objRhoOf M d X.word X.incl t)ᴴ
    (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))

/-- The fine classes pass the further lists beside the strings. -/
theorem longer_finePass (hpc : IsPlace M s pc) (T : List Bool) (b : Bool) :
    PassBeside (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
      (finePassOf (Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) b)
      (finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) b)
      (listRhoPass (shoreFamily M) t (fineCarrier M d b)) :=
  Corner.finePassOf_appended M xfer roots conj keep positive d t hpc (padded T) b

/-- **`Φ_N` is unitary.** -/
theorem longerPassN_unitary (hpc : IsPlace M s pc) (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
      positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll) :
    longerPassN M xfer roots conj keep positive d s t hpc X * (longerPassN M xfer roots conj keep positive d s t hpc X)ᴴ = 1 ∧ (longerPassN M xfer roots conj keep positive d s t hpc X)ᴴ * longerPassN M xfer roots conj keep positive d s t hpc X = 1 := by
  have uρ := objRho_unitary M d t hpc (longer_finePass M xfer roots conj keep positive d s t hpc) X hk'
  have ut := longStrPass_unitary (shoreKindCharts M) s t [true]
  exact successiveCarrierPassage_unitary' _ _
    ⟨by rw [conjTranspose_conjTranspose]; exact uρ.1, by rw [conjTranspose_conjTranspose]; exact uρ.2⟩ ut

/-- **`Φ_N` respects the product of `ℛ`**, read leftwards. -/
theorem longerPassN_leftProductLaw (hpc : IsPlace M s pc) (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
      positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll) :
    LeftProductLaw (longerPassN M xfer roots conj keep positive d s t hpc X) ((shoreFamily M).frameMul t) :=
  objLongPassage_leftProductLaw M d t hpc (longer_finePass M xfer roots conj keep positive d s t hpc) X hk' [true]

/-- **`Φ_N` carries the unit of `ℛ` across.** -/
theorem longerPassN_unitAcross (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T))) :
    UnitAcross (longerPassN M xfer roots conj keep positive d s t hpc X) := by
  refine successiveCarrierPassage_unitAcross _ _ ?_ (furtherPass_unitAcross _ s t _)
  have e : (objRhoOf M d X.word X.incl t)ᴴ = compressThrough ((shoreFamily M).framePassage (wordCarrier M d X.word) t)
      X.incl := by
    simp only [objRhoOf, compressThrough, listRhoPass, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e, unitAcross_iff]
  exact compressThrough_unit _ _ X.iso _ ((unitAcross_iff _).1 (framePassage_unitAcross _ t _))

/-- **`Φ_N^*` carries the right action of `𝒩` through the further lists to the right action.** -/
theorem longerPassN_passRight (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (η : (shoreFamily M).Tup s → ℂ) :
    (longerPassN M xfer roots conj keep positive d s t hpc X)ᴴ * passRightAct (shoreFamily M) s t
        (fun e => (1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ adjRight (shoreFamily M) s ((shoreKindCharts M).strCarrier [true]) e) η =
      ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ
          ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ adjRight (shoreFamily M) s ((shoreKindCharts M).strCarrier [true]) η)) *
        (longerPassN M xfer roots conj keep positive d s t hpc X)ᴴ :=
  objPassage_passRight (objRhoOf M d X.word X.incl t) η

/-- **The embedding carries the projection of the lift over `𝒩` onto that over `𝒩'`** (`longHost_core`). -/
theorem longer_core (hpc : IsPlace M s pc) (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
      positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll) :
    besideEmbed M s t (longerPassN M xfer roots conj keep positive d s t hpc X) * (hostPiFull pc c (X.pass []) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        (besideEmbed M s t (longerPassN M xfer roots conj keep positive d s t hpc X))ᴴ =
      hostPiFull (M := M) (n := Pt + n) ((shoreFamily M).appendedConst t s pc) c
        ((GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
          positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).pass []) :=
  longHost_core M xfer roots conj keep positive d s t c hpc X hk'

/-- **Lemma 15.56, (v): the passage of the further lists through `X ⊗ H ⊗ M` commutes with the projection of the
lift over `𝒩`.** -/
theorem longer_besidePass_comm (hpc : IsPlace M s pc) (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
      positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll) :
    (hostPiFull pc c (X.pass []) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        besidePass (shoreFamily M) t (legHPass M s t) (longerPassN M xfer roots conj keep positive d s t hpc X) =
      besidePass (shoreFamily M) t (legHPass M s t) (longerPassN M xfer roots conj keep positive d s t hpc X) *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ hostPiFull pc c (X.pass [])) :=
  hostPi_besidePass_comm _ (longerPassN_leftProductLaw M xfer roots conj keep positive d s t hpc X hk')
    (longerPassN_unitary M xfer roots conj keep positive d s t hpc X hk')
    (longer_core M xfer roots conj keep positive d s t c hpc X hk')

/-- **Lemma 15.56: the passage `τ` of the further lists through the lift is unitary.** -/
theorem longer_tau_unitary (hpc : IsPlace M s pc) (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
      positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll)
    {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c (X.pass [])) :
    longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i * (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i)ᴴ = 1 ∧ (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i)ᴴ * longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i = 1 :=
  longTau_unitary _ (longerPassN_leftProductLaw M xfer roots conj keep positive d s t hpc X hk')
    (longerPassN_unitary M xfer roots conj keep positive d s t hpc X hk') hi hii
    (longer_core M xfer roots conj keep positive d s t c hpc X hk')

/-- **Lemma 15.56: `τ` satisfies the conditions (13.passage) for the product of `ℛ`.** -/
theorem longer_tau_passage (hpc : IsPlace M s pc) (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
      positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll)
    {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c (X.pass [])) :
    MatrixPassNatural unitCarrierPassage (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i) (furtherUnitCol ((shoreFamily M).Tup t)) ∧
      MatrixPassNatural (successiveCablePassage (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i) (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i))
        (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i) ((shoreFamily M).frameMul t) :=
  longTau_passage _ (longerPassN_leftProductLaw M xfer roots conj keep positive d s t hpc X hk')
    (longerPassN_unitary M xfer roots conj keep positive d s t hpc X hk')
    (longerPassN_unitAcross M xfer roots conj keep positive d s t hpc X)
    (longPhi_leftProductLaw (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])) hi hii
    (longer_core M xfer roots conj keep positive d s t c hpc X hk')

end Longer

end SymPlGH.Paper.Section15Steps
