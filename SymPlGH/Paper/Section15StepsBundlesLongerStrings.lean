module

public import SymPlGH.Paper.Section15StepsBundlesLongHostOf
public import SymPlGH.Paper.Section15StepsBundlesLongerListsLemma
public import SymPlGH.Paper.Section15StepsLiftsExistShore
public import SymPlGH.Paper.Section15StepsBundlesFineRho

/-!
# Section 15.11, Lemma 15.56: the lift of a string of fine classes over the longer lists

For a string `L` of fine classes at a place of `𝒩`, at the passages of Lemma 15.39, and the list algebra
`𝒩' = 𝒩 ⊗ ℛ` with further numbers, the further lists pass `L` letter by letter, by `ρ_L`. With
`Φ_L = ρ_L^*` followed by the passage of `ℛ` through `M` (`longerStrPassN`), the embedding `J` carries the projection
of the lift of `L` over `𝒩` onto that over `𝒩'` (`longHost_core_string`). Hence, on the range of an isometry `i`
onto the projection of the lift over `𝒩`, the lift of `L` over `𝒩'` is the lift over `𝒩` with the factor `ℛ`
beside it (`stringBaseLift`, `longerStringLift`).

* `cutString_rho_braid`: the passage of `L` through `𝒩 ⊗ T⁺` commutes with the passages of `ℛ`;
* `longerStrPassN_unitary`, `longerStrPassN_leftProductLaw`, `longerStrPassN_unitAcross`, `longerStrPassN_passRight`;
* `stringHostHyps`, `stringStrPassHyps`: the hypotheses of Lemma 15.43(iv) for the passages of a string.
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

section Strings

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

/-- **The hypotheses of Lemma 15.43(iv) on the passage of a string through the host**, at a place. -/
theorem stringHostHyps {N : ℕ} (sort : Fin (N + 2) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (L : List FineLetter) :
    HostHyps pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) [] L) := by
  have FH := longerFineHost M xfer roots conj keep positive d sort hpc
  have hQ := fun T => (returning_proj_of_finePasses
    (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) T).2
  exact hostHyps_of_isPlace hpc (cutStringThrough_unitary [] L)
    (cutStringThrough_passesHostMap [] [] [] (hostMul M sort pc) FH.product
      (by unfold hostMul; exact cut_base (hQ []) (hQ []) (hQ []) _ _) L)

/-- **The hypotheses on the passages of a string through the padded strings**, at a place. -/
theorem stringStrPassHyps {N : ℕ} (sort : Fin (N + 2) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (L : List FineLetter) (T : List Bool) :
    StrPassHyps M sort pc
      (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) [] L)
      (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) T L) := by
  have FH := longerFineHost M xfer roots conj keep positive d sort hpc
  have hQ := fun T => (returning_proj_of_finePasses
    (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) T).2
  exact ⟨(cutStringThrough_unitary T L).1, (cutStringThrough_unitary T L).2,
    cutStringThrough_passesHostMap [] T T (hostLeft M sort pc T) (fun b => FH.left b T)
      (by unfold hostLeft; exact cut_base (hQ []) (hQ T) (hQ T) _ _) L,
    cutStringThrough_passesHostMap T [] T (hostRight M sort pc T) (fun b => FH.right b T)
      (by unfold hostRight; exact cut_base (hQ T) (hQ []) (hQ T) _ _) L,
    returning_herm_of hpc (padded T)⟩

/-- **The lift of a string at a place, on the range of `i`, with its passages.** -/
abbrev stringBaseLift {N : ℕ} (sort : Fin (N + 2) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (L : List FineLetter) {Lt : Type} [Fintype Lt] [DecidableEq Lt]
    (i : Matrix (stringWire d L × (((shoreFamily M).Tup sort × strType q [false]) ×
      ((shoreFamily M).Tup sort × strType q [true]))) Lt ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) [] L)) :
    LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) L :=
  isoPlaceLift (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) T L)
    (stringHostHyps M xfer roots conj keep positive d sort hpc L) i hi hii
    (strLiftLaws_of_isPlace hpc) (stringStrPassHyps M xfer roots conj keep positive d sort hpc L)

variable {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin Pt → Bool) {pc : (shoreFamily M).Tup s → ℂ}

include xfer roots conj keep positive in
/-- **A string of fine classes passes `𝒩 ⊗ T⁺` compatibly with the further lists**: the cut passage of `L` commutes
with the passages of `ℛ`, through `L` letter by letter and through `𝒩 ⊗ T⁺` by `ρ` and then the string. -/
theorem cutString_rho_braid (hpc : IsPlace M s pc) (T : List Bool) (L : List FineLetter) :
    CommutesPass
      (successiveCarrierPassage (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ
        (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T))))
      (successiveCarrierPassage (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
        (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) T L) := by
  have hΘ := returning_longListPass M s t hpc (padded T)
  have hC := stringThrough_rho_braid M xfer roots conj keep positive d t hpc T L
  have f1 := (CommutesPass.passOne (cX := (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ)).passKron hΘ
  exact f1.passComp hC

/-- **The passage of the further lists through `L ⊗ M`**: through `M` (the lists, then `V`), then through the string
letter by letter. -/
abbrev longerStrPassN (L : List FineLetter) :
    Matrix ((stringWire d L × ((shoreFamily M).Tup s × strType q [true])) × (shoreFamily M).Tup t)
      ((shoreFamily M).Tup t × (stringWire d L × ((shoreFamily M).Tup s × strType q [true]))) ℂ :=
  successiveCarrierPassage (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ
    (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))

theorem stringRho_unitary (L : List FineLetter) :
    ((listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ * listRhoPass (shoreFamily M) t (wordCarrier M d L) = 1 ∧
      listRhoPass (shoreFamily M) t (wordCarrier M d L) * (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ = 1) := by
  obtain ⟨u1, u2⟩ := framePassage_unitary (shoreFamily M) t (wordCarrier M d L)
  exact ⟨by rw [listRhoPass, conjTranspose_conjTranspose]; exact u1,
    by rw [listRhoPass, conjTranspose_conjTranspose]; exact u2⟩

/-- **`Φ_L` is unitary.** -/
theorem longerStrPassN_unitary (L : List FineLetter) :
    longerStrPassN M d s t L * (longerStrPassN M d s t L)ᴴ = 1 ∧ (longerStrPassN M d s t L)ᴴ * longerStrPassN M d s t L = 1 := by
  obtain ⟨u1, u2⟩ := framePassage_unitary (shoreFamily M) t (wordCarrier M d L)
  have ut := longStrPass_unitary (shoreKindCharts M) s t [true]
  exact successiveCarrierPassage_unitary' _ _
    ⟨by simpa only [listRhoPass, conjTranspose_conjTranspose] using u1,
      by simpa only [listRhoPass, conjTranspose_conjTranspose] using u2⟩ ut

/-- **`Φ_L` respects the product of `ℛ`**, read leftwards. -/
theorem longerStrPassN_leftProductLaw (L : List FineLetter) :
    LeftProductLaw (longerStrPassN M d s t L) ((shoreFamily M).frameMul t) :=
  leftProductLaw_successive _ _ _
    (by rw [listRhoPass, conjTranspose_conjTranspose]
        exact leftProductLaw_framePassage (shoreFamily M) t (wordCarrier M d L))
    (longPhi_leftProductLaw (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))

/-- **`Φ_L` carries the unit of `ℛ` across.** -/
theorem longerStrPassN_unitAcross (L : List FineLetter) : UnitAcross (longerStrPassN M d s t L) :=
  successiveCarrierPassage_unitAcross _ _
    (by rw [listRhoPass, conjTranspose_conjTranspose]; exact framePassage_unitAcross _ t _)
    (furtherPass_unitAcross _ s t _)

/-- **`Φ_L^*` carries the right action of `𝒩` through the further lists to the right action.** -/
theorem longerStrPassN_passRight (L : List FineLetter) (η : (shoreFamily M).Tup s → ℂ) :
    (longerStrPassN M d s t L)ᴴ * passRightAct (shoreFamily M) s t
        (fun e => (1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
          adjRight (shoreFamily M) s ((shoreKindCharts M).strCarrier [true]) e) η =
      ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ
          ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
            adjRight (shoreFamily M) s ((shoreKindCharts M).strCarrier [true]) η)) *
        (longerStrPassN M d s t L)ᴴ :=
  objPassage_passRight (listRhoPass (shoreFamily M) t (wordCarrier M d L)) η

include xfer roots conj keep positive in
/-- **The embedding carries the projection of the lift of a string over `𝒩` onto that over `𝒩'`** (Lemma 15.56, (v),
for a string of fine classes). -/
theorem longHost_core_string (c : ℝ) (hpc : IsPlace M s pc) (L : List FineLetter) :
    besideEmbed M s t (longerStrPassN M d s t L) *
        (hostPiFull pc c (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
          (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        (besideEmbed M s t (longerStrPassN M d s t L))ᴴ =
      hostPiFull (M := M) (n := Pt + n) ((shoreFamily M).appendedConst t s pc) c
        (cutStringThrough (M := M) (d := d) (sort := CodeFamily.appendSort t s)
          (pc := (shoreFamily M).appendedConst t s pc)
          (FP := fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
            (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) [] L) :=
  longHost_core_of M s t c hpc _ _ _
    (cutString_appended M d t hpc
      (fun T b => Corner.finePassOf_appended M xfer roots conj keep positive d t hpc (padded T) b) [] L)
    (stringRho_unitary M d t L) (cutString_rho_braid M xfer roots conj keep positive d s t hpc [] L)
    (longerStrPassN_leftProductLaw M d s t L)

/-- **The lift of a string over the longer lists, with its passages** (Lemma 15.56): on the range of
`i' = J (i ⊗ 1)`, the lift of `L` over `𝒩' = 𝒩 ⊗ ℛ`, whose space is that of the lift over `𝒩` times `ℛ`. -/
abbrev longerStringLift (hpc : IsPlace M s pc) (L : List FineLetter) {Lt : Type} [Fintype Lt] [DecidableEq Lt]
    (i : Matrix (stringWire d L × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
      Lt ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L)) :
    LiftedString (M := M) (d := d) (sort := CodeFamily.appendSort t s) (pc := (shoreFamily M).appendedConst t s pc)
      (FP := fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) L :=
  isoPlaceLift (fun T => cutStringThrough (M := M) (d := d) (sort := CodeFamily.appendSort t s)
      (pc := (shoreFamily M).appendedConst t s pc)
      (FP := fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) T L)
    (stringHostHyps M xfer roots conj keep positive d (N := Pt + n) (CodeFamily.appendSort t s)
      (isPlace_appended M s t hpc) L)
    (longLiftIso (besideEmbed M s t (longerStrPassN M d s t L)) i)
    (longLiftIso_iso (besideEmbed_isometry _ (longerStrPassN_unitary M d s t L).1) hi)
    (longLiftIso_range hii (longHost_core_string M xfer roots conj keep positive d s t _ hpc L))
    (strLiftLaws_of_isPlace (isPlace_appended M s t hpc))
    (stringStrPassHyps M xfer roots conj keep positive d (N := Pt + n) (CodeFamily.appendSort t s)
      (isPlace_appended M s t hpc) L)

/-- **Lemma 15.56 for a string, the actions on its lift over the longer lists**: an element `ρ` of `ℛ` acts from the
right by its product and from the left through the passage `τ` of `ℛ` through the lift; an element `η` of `𝒩` acts
from the left as on the lift over `𝒩` and from the right through the further lists. -/
theorem longerString_actions (hpc : IsPlace M s pc) (L : List FineLetter) {Lt : Type} [Fintype Lt] [DecidableEq Lt]
    (i : Matrix (stringWire d L × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
      Lt ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L)) :
    (∀ ρ : (shoreFamily M).Tup t → ℂ, (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii).Λ.bim.r
        (tailVec (shoreFamily M) s t ρ) = (1 : Matrix Lt Lt ℂ) ⊗ₖ listRight (shoreFamily M) t ρ) ∧
      (∀ ρ : (shoreFamily M).Tup t → ℂ, (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii).Λ.bim.l
        (tailVec (shoreFamily M) s t ρ) =
          passLeftAct ((shoreFamily M).frameMul t) (longTau M s t (longerStrPassN M d s t L) i) ρ) ∧
      (∀ η : (shoreFamily M).Tup s → ℂ, (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii).Λ.bim.l
        ((shoreFamily M).appendedConst t s η) =
          (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii).Λ.bim.l η ⊗ₖ
            (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) ∧
      (∀ η : (shoreFamily M).Tup s → ℂ, (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii).Λ.bim.r
        ((shoreFamily M).appendedConst t s η) =
          passRightAct (shoreFamily M) s t (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii).Λ.bim.r η) := by
  have uN := longerStrPassN_unitary M d s t L
  have hcore := longHost_core_string M xfer roots conj keep positive d s t
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc L
  have H' := stringHostHyps M xfer roots conj keep positive d (N := Pt + n) (CodeFamily.appendSort t s)
    (isPlace_appended M s t hpc) L
  have hq : ((longerStrPassN M d s t L)ᴴ)ᴴ * (longerStrPassN M d s t L)ᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact uN.1
  refine ⟨fun ρ => ?_, fun ρ => ?_, fun η => ?_, fun η => ?_⟩
  · exact longLift_r_tail H' (longerStrPassN M d s t L)ᴴ hq hi hii hcore _ rfl ρ
  · exact longLift_l_tail H' _ (longerStrPassN_leftProductLaw M d s t L) uN hi hii hcore _ rfl ρ
  · exact longLift_l_app H' (longerStrPassN M d s t L)ᴴ hq hi hii hcore _ rfl η
  · exact longLift_r_app H' _ uN (longerStrPassN_passRight M d s t L)
      (tailRho_leftProductLaw (shoreFamily M) s t) hi hii hcore _ rfl η

/-- **Lemma 15.56 for a string: the passage `τ` of the further lists through its lift is unitary and satisfies the
conditions (13.passage) for the product of `ℛ`.** -/
theorem longerString_tau (hpc : IsPlace M s pc) (L : List FineLetter) {Lt : Type} [Fintype Lt] [DecidableEq Lt]
    (i : Matrix (stringWire d L × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
      Lt ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L)) :
    (longTau M s t (longerStrPassN M d s t L) i * (longTau M s t (longerStrPassN M d s t L) i)ᴴ = 1 ∧
        (longTau M s t (longerStrPassN M d s t L) i)ᴴ * longTau M s t (longerStrPassN M d s t L) i = 1) ∧
      MatrixPassNatural unitCarrierPassage (longTau M s t (longerStrPassN M d s t L) i)
          (furtherUnitCol ((shoreFamily M).Tup t)) ∧
        MatrixPassNatural (successiveCablePassage (longTau M s t (longerStrPassN M d s t L) i)
            (longTau M s t (longerStrPassN M d s t L) i))
          (longTau M s t (longerStrPassN M d s t L) i) ((shoreFamily M).frameMul t) := by
  have hcore := longHost_core_string M xfer roots conj keep positive d s t
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc L
  exact ⟨longTau_unitary _ (longerStrPassN_leftProductLaw M d s t L) (longerStrPassN_unitary M d s t L) hi hii hcore,
    longTau_passage _ (longerStrPassN_leftProductLaw M d s t L) (longerStrPassN_unitary M d s t L)
      (longerStrPassN_unitAcross M d s t L)
      (longPhi_leftProductLaw (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])) hi hii hcore⟩

/-- **Lemma 15.56 (vi), the lifted maps of `𝔉₁`**: for a map `g` of `𝔉₁` from a string `L` to a string `L'`, the lift
of `g` over `𝒩` is `i₂^* (g ⊗ 1) i₁` and its lift over `𝒩' = 𝒩 ⊗ ℛ` is that lift beside the identity of `ℛ`. -/
theorem longerString_maps (hpc : IsPlace M s pc) {L L' : List FineLetter}
    {L₁ L₂ : Type} [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (i₁ : Matrix (stringWire d L × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
      L₁ ℂ)
    (hi₁ : i₁ᴴ * i₁ = 1)
    (hii₁ : i₁ * i₁ᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L))
    (i₂ : Matrix (stringWire d L' × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
      L₂ ℂ)
    (hi₂ : i₂ᴴ * i₂ = 1)
    (hii₂ : i₂ * i₂ᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L'))
    (g : Matrix (stringWire d L') (stringWire d L) ℂ)
    (hg : FineMap M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) L L' g) :
    IsLiftOf (stringBaseLift M xfer roots conj keep positive d s hpc L i₁ hi₁ hii₁)
        (stringBaseLift M xfer roots conj keep positive d s hpc L' i₂ hi₂ hii₂) g
        (i₂ᴴ * (g ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
          (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) * i₁) ∧
      IsLiftOf (longerStringLift M xfer roots conj keep positive d s t hpc L i₁ hi₁ hii₁)
        (longerStringLift M xfer roots conj keep positive d s t hpc L' i₂ hi₂ hii₂) g
        ((i₂ᴴ * (g ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
          (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) * i₁) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) := by
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  have hfh := FineMap.stringNatural (Corner.finePasses39_bothSides M xfer roots conj keep positive d hR hC s hpc) hg []
  have hfh' := FineMap.stringNatural (Corner.finePasses39_bothSides M xfer roots conj keep positive d hR hC
    (N := Pt + (n + 1)) (CodeFamily.appendSort t s) (isPlace_appended M s t hpc)) hg.transfer []
  have hρ := Corner.fineMap_rho_natural M xfer roots conj keep positive d t hpc hg
  have hq : (longerStrPassN M d s t L')ᴴ *
      ((g ⊗ₖ (1 : Matrix ((shoreFamily M).Tup s × strType q [true]) ((shoreFamily M).Tup s × strType q [true]) ℂ)) ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ
        (g ⊗ₖ (1 : Matrix ((shoreFamily M).Tup s × strType q [true]) ((shoreFamily M).Tup s × strType q [true]) ℂ))) *
        (longerStrPassN M d s t L)ᴴ := by
    simp only [longerStrPassN, successiveCarrierPassage_adjoint, conjTranspose_conjTranspose]
    exact successiveCable_natural _ _ _ g hρ
  have uN₁ := longerStrPassN_unitary M d s t L
  have uN₂ := longerStrPassN_unitary M d s t L'
  refine ⟨?_, ?_⟩
  · exact liftAtOfIso_isLiftOf _ _ i₁ hi₁ hii₁ i₂ hi₂ hii₂ _ rfl _ rfl _
      (stringBaseLift M xfer roots conj keep positive d s hpc L i₁ hi₁ hii₁).isPass _
      (stringBaseLift M xfer roots conj keep positive d s hpc L' i₂ hi₂ hii₂).isPass hfh
  · exact longLift_isLiftOf _ _ _ _ uN₁.1 uN₂.1 i₁ hi₁ hii₁ i₂ hi₂ hii₂
      (longHost_core_string M xfer roots conj keep positive d s t _ hpc L)
      (longHost_core_string M xfer roots conj keep positive d s t _ hpc L') _ rfl _ rfl _
      (longerStringLift M xfer roots conj keep positive d s t hpc L i₁ hi₁ hii₁).isPass _
      (longerStringLift M xfer roots conj keep positive d s t hpc L' i₂ hi₂ hii₂).isPass g hfh' hq

end Strings

end SymPlGH.Paper.Section15Steps
