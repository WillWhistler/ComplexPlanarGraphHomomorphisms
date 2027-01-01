module

public import SymPlGH.Paper.Section15StepsBundlesLongerLists
public import SymPlGH.Paper.Section15StepsBundlesLiftMapsLonger
public import SymPlGH.Paper.Section15StepsBundlesLiftPassageForms
public import SymPlGH.Paper.Section15StepsLiftsStringLift
public import SymPlGH.Paper.Section15StepsLiftsStringLiftLaws
public import SymPlGH.Paper.Section15StepsLiftsContractionRows

/-!
# Section 15.11, Lemma 15.56 ((11a) Longer lists), assembled

For an object `X` of grade zero at a place of `𝒩`, at the passages of Lemma 15.39, and the list algebra
`𝒩' = 𝒩 ⊗ ℛ` with further numbers: on the range of an isometry `i` onto the projection of the lift over `𝒩`, the lift
`X^♮` over `𝒩` with its passages (`isoPlaceLift`), and on the range of `i' = J (i ⊗ 1)` the lift over `𝒩'` with its
passages (`longerPlaceLift`), whose space is `X^♮ × ℛ`.

* `longerFineHost`, `longerHostHyps`, `longerStrPassHyps`: the hypotheses of Lemma 15.43(iv) at the passages of
  Lemma 15.39;
* `isoPlaceLift`: the lift on the range of `i` with the passages `(U ⊗ i^*) R̃ (i ⊗ U)`;
* `longer_actions`: `ℛ` acts on the lift over `𝒩'` from the right by its product and from the left through `τ`;
  `𝒩` acts from the left as on `X^♮` and from the right through the further lists.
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

section IsoLift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]

/-- **The lift on the range of an isometry, with its passages** (Lemma 15.43(iv)): `X^♮ = liftAtOfIso` on the range
of `i`, and `R_{X,T} = (U ⊗ i^*) R̃_{X,T} (i ⊗ U)` for every string `T`. -/
abbrev isoPlaceLift
    (cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ)
    (H : HostHyps pc c (cX [])) {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (Xo × ((CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ×
      (CodeFamily.Tup (shoreFamily M) sort × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c (cX []))
    (hL : ∀ T, StrLiftLaws M sort pc c T) (hX : ∀ T, StrPassHyps M sort pc (cX []) (cX T)) :
    PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX :=
  ⟨liftAtOfIso H i hi hii cX rfl, fun T => strLiftPass M sort pc c (cX T) i, fun T =>
    ⟨strLiftPass_adj_mul i H (hL T) (hX T) hi hii, strLiftPass_mul_adj i H (hL T) (hX T) hi hii,
      fun η => strLiftPass_left i H hi hii η, fun η => strLiftPass_right i H (hL T) (hX T) hi hii η,
      strLiftPass_pad H (hL T) (hX T) i hi hii⟩⟩

end IsoLift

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

/-- **Lemma 15.43(i) at the passages of Lemma 15.39**: the fine classes pass the host and its two actions. -/
theorem longerFineHost {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    FineHost M d sort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) :=
  Corner.finePasses39_host M xfer roots conj keep positive d
    (Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0))
    (Corner.colCut_capConcat_place M xfer roots conj keep positive) sort hpc

/-- **The hypotheses of Lemma 15.43(iv) on the passage through the host**, for an object of grade zero at a place. -/
theorem longerHostHyps {N : ℕ} (sort : Fin (N + 2) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc)
    (X : GradeZeroRange M d sort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))) :
    HostHyps pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass []) :=
  hostHyps_of_isPlace hpc (GradeZeroRange.passHostUnitary xfer conj keep X)
    (GradeZeroRange.passHostProduct xfer conj keep (longerFineHost M xfer roots conj keep positive d sort hpc) X)

/-- **The hypotheses on the passages through the padded strings**, for an object of grade zero at a place. -/
theorem longerStrPassHyps {N : ℕ} (sort : Fin (N + 2) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc)
    (X : GradeZeroRange M d sort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
    (T : List Bool) : StrPassHyps M sort pc (X.pass []) (X.pass T) :=
  ⟨(GradeZeroRange.passPaddedUnitary xfer conj keep X T).1, (GradeZeroRange.passPaddedUnitary xfer conj keep X T).2,
    GradeZeroRange.passHostLeft xfer conj keep (longerFineHost M xfer roots conj keep positive d sort hpc) X T,
    GradeZeroRange.passHostRight xfer conj keep (longerFineHost M xfer roots conj keep positive d sort hpc) X T,
    returning_herm_of hpc (padded T)⟩

/-- **The lift of an object of grade zero at a place, on the range of `i`, with its passages.** -/
abbrev longerBaseLift {N : ℕ} (sort : Fin (N + 2) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc)
    (X : GradeZeroRange M d sort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
    {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (X.Xo × ((CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ×
      (CodeFamily.Tup (shoreFamily M) sort × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass [])) :
    PlaceLift (M := M) (sort := sort) (pc := pc) X.Xo X.pass :=
  isoPlaceLift X.pass (longerHostHyps M xfer roots conj keep positive d sort hpc X) i hi hii
    (strLiftLaws_of_isPlace hpc) (longerStrPassHyps M xfer roots conj keep positive d sort hpc X)

variable {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin Pt → Bool) {pc : (shoreFamily M).Tup s → ℂ}

/-- **The lift over the longer lists, with its passages** (Lemma 15.56): on the range of `i' = J (i ⊗ 1)`, the lift of
the object over `𝒩' = 𝒩 ⊗ ℛ`, whose space is `X^♮ × ℛ`, with the passages `(U' ⊗ i'^*) R̃'_{X,T} (i' ⊗ U')`. -/
abbrev longerPlaceLift (hpc : IsPlace M s pc) (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
      positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll)
    {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass [])) :
    PlaceLift (M := M) (sort := CodeFamily.appendSort t s) (pc := (shoreFamily M).appendedConst t s pc) X.Xo
      (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).pass :=
  isoPlaceLift (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).pass
    (longerHostHyps M xfer roots conj keep positive d (N := Pt + n) (CodeFamily.appendSort t s)
      (isPlace_appended M s t hpc) (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))))
    (longLiftIso (besideEmbed M s t (longerPassN M xfer roots conj keep positive d s t hpc X)) i)
    (longLiftIso_iso (besideEmbed_isometry _ (longerPassN_unitary M xfer roots conj keep positive d s t hpc X hk').1) hi)
    (longLiftIso_range hii (longer_core M xfer roots conj keep positive d s t ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc X hk'))
    (strLiftLaws_of_isPlace (isPlace_appended M s t hpc))
    (longerStrPassHyps M xfer roots conj keep positive d (N := Pt + n) (CodeFamily.appendSort t s)
      (isPlace_appended M s t hpc) (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))))

/-- **Lemma 15.56, the actions on the lift over the longer lists**: on `X^♮ × ℛ`, an element `ρ` of `ℛ` acts from the
right by its product and from the left through the passage `τ` of `ℛ` through the lift (followed by the product); an
element `η` of `𝒩` acts from the left as on `X^♮` and from the right through the further lists. -/
theorem longer_actions (hpc : IsPlace M s pc) (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
      positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll)
    {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass [])) :
    (∀ ρ : (shoreFamily M).Tup t → ℂ, (longerPlaceLift M xfer roots conj keep positive d s t hpc X hk' i hi hii).Λ.bim.r (tailVec (shoreFamily M) s t ρ) =
        (1 : Matrix L L ℂ) ⊗ₖ listRight (shoreFamily M) t ρ) ∧
      (∀ ρ : (shoreFamily M).Tup t → ℂ, (longerPlaceLift M xfer roots conj keep positive d s t hpc X hk' i hi hii).Λ.bim.l (tailVec (shoreFamily M) s t ρ) =
        passLeftAct ((shoreFamily M).frameMul t) (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i) ρ) ∧
      (∀ η : (shoreFamily M).Tup s → ℂ, (longerPlaceLift M xfer roots conj keep positive d s t hpc X hk' i hi hii).Λ.bim.l ((shoreFamily M).appendedConst t s η) =
        (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii).Λ.bim.l η ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) ∧
      (∀ η : (shoreFamily M).Tup s → ℂ, (longerPlaceLift M xfer roots conj keep positive d s t hpc X hk' i hi hii).Λ.bim.r ((shoreFamily M).appendedConst t s η) =
        passRightAct (shoreFamily M) s t (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii).Λ.bim.r η) := by
  have uN := longerPassN_unitary M xfer roots conj keep positive d s t hpc X hk'
  have hcore := longer_core M xfer roots conj keep positive d s t ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc X hk'
  have H' := longerHostHyps M xfer roots conj keep positive d (N := Pt + n) (CodeFamily.appendSort t s)
      (isPlace_appended M s t hpc) (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M
        xfer roots conj keep positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)))
  have hq : ((longerPassN M xfer roots conj keep positive d s t hpc X)ᴴ)ᴴ * (longerPassN M xfer roots conj keep positive d s t hpc X)ᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact uN.1
  refine ⟨fun ρ => ?_, fun ρ => ?_, fun η => ?_, fun η => ?_⟩
  · exact longLift_r_tail H' (longerPassN M xfer roots conj keep positive d s t hpc X)ᴴ hq hi hii hcore _ rfl ρ
  · exact longLift_l_tail H' _ (longerPassN_leftProductLaw M xfer roots conj keep positive d s t hpc X hk') uN hi hii
      hcore _ rfl ρ
  · exact longLift_l_app H' (longerPassN M xfer roots conj keep positive d s t hpc X)ᴴ hq hi hii hcore _ rfl η
  · exact longLift_r_app H' _ uN (longerPassN_passRight M xfer roots conj keep positive d s t hpc X)
      (tailRho_leftProductLaw (shoreFamily M) s t) hi hii hcore _ rfl η

/-- **Lemma 15.56 (vi), the passages over the longer lists**: the passage `R'_{X,T}` of the lift over `𝒩'` through
every string `T` is the passage `R_{X,T}` over `𝒩` beside the identity of `ℛ`, the further list of the string
carried through the lift by `τ` at the end:
`longPassOut Γ_T τ m · R'_{X,T} = (R_{X,T} ⊗ 1) · longPassIn Γ_T Φ_T m`. -/
theorem longer_passages (hpc : IsPlace M s pc) (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
      positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll)
    {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass []))
    (hcoreT : ∀ T : List Bool,
      longPassOut (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
          (besidePass (shoreFamily M) t (legHPass M s t) (longerPassN M xfer roots conj keep positive d s t hpc X)) ((shoreFamily M).frameMul t) *
          ((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ) ⊗ₖ (besideEmbed M s t (longerPassN M xfer roots conj keep positive d s t hpc X))ᴴ) *
          strPassT (n := Pt + n) M (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (objPassAppended M d t (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) X T) *
          (besideEmbed M s t (longerPassN M xfer roots conj keep positive d s t hpc X) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ)) *
          ((hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass []) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ)) =
        (strPassT M s pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass T) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
          longPassIn (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
            (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) ((shoreFamily M).frameMul t) *
          ((hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass []) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ)))
    (T : List Bool) :
    longPassOut (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i)
        ((shoreFamily M).frameMul t) *
        strLiftPass (n := Pt + n) M (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
          (objPassAppended M d t (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) X T) (longLiftIso (besideEmbed M s t (longerPassN M xfer roots conj keep positive d s t hpc X)) i) =
      ((strLiftPass M s pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass T) i) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longPassIn (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
          (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) ((shoreFamily M).frameMul t) := by
  have hc := longer_besidePass_comm M xfer roots conj keep positive d s t ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc X hk'
  rw [← hii] at hc
  have hcT := hcoreT T
  rw [← hii] at hcT
  exact longPass_compress _ _ _ _ i hi hc _ _ _ hcT

end Longer

end SymPlGH.Paper.Section15Steps
