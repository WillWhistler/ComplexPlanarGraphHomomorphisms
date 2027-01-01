module

public import SymPlGH.Paper.Section15StepsBundlesLongStringCore
public import SymPlGH.Paper.Section15StepsBundlesLongStringCoreStrings
public import SymPlGH.Paper.Section15StepsBundlesTauRealIntertwineString
public import SymPlGH.Paper.Section15StepsBundlesLongerCross
public import SymPlGH.Paper.Section15StepsBundlesLongerStrings
public import SymPlGH.Paper.Section15StepsBundlesTauRealLists
public import SymPlGH.Paper.Section15StepsAssemblyConcreteRealisations
public import SymPlGH.Paper.Section15StepsLiftsInverseConcreteAssembly
public import SymPlGH.Paper.Section15StepsLiftsRealisationsRealisableStrings
public import SymPlGH.Paper.Section15StepsBundlesLongerRealisations
public import SymPlGH.Paper.Section15StepsBundlesCoarseWirePass
/-!
# Section 15.11, Lemma 15.56 (vi) for the strings of fine classes

For a string `L` of fine classes at a place of `𝒩`, at the passages of Lemma 15.39, and `𝒩' = 𝒩 ⊗ ℛ`: the passages of
the lift of `L` over `𝒩'` are those over `𝒩` beside the identity of `ℛ` (`longerString_passages`); the realisation
`ρ'_L = Γ^* (ρ_L ⊗ 1)` of the lift over `𝒩'` is a realisation with the same `ν`, and the passages read through it are
realisable (`longerString_realisations`); the passages `u_{X,L}` of a lift of grade zero through the lift of a string
and `c_{L,L'}` of the lift of one string through another, in particular those of the single wires, over `𝒩'` are those
over `𝒩` beside the identity of `ℛ`, the further list of the realised lift carried through the passing one at the end
(`longer_wirePass`, `longer_wireCross`).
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
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin (Pt + 1) → Bool) {pc : (shoreFamily M).Tup s → ℂ}

/-- **Lemma 15.56 (vi) for a string, the passages**: the passage of the lift of `L` over `𝒩'` through every string `T`
is the passage over `𝒩` beside the identity of `ℛ`, the further list of `T` carried through the lift by `τ_L`. -/
theorem longerString_passages (hpc : IsPlace M s pc) (L : List FineLetter) {Lt : Type} [Fintype Lt] [DecidableEq Lt]
    (i : Matrix (stringWire d L × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
      Lt ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L))
    (T : List Bool) :
    longPassOut (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
        (longTau M s t (longerStrPassN M d s t L) i) ((shoreFamily M).frameMul t) *
        (show Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) × (Lt × (shoreFamily M).Tup t))
            ((Lt × (shoreFamily M).Tup t) × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T)) ℂ from
          (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii).R T) =
      ((stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii).R T ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longPassIn (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
          (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) ((shoreFamily M).frameMul t) := by
  have hc := hostPi_besidePass_comm _ (longerStrPassN_leftProductLaw M d s t L) (longerStrPassN_unitary M d s t L)
    (longHost_core_string M xfer roots conj keep positive d s t
      ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc L)
  rw [← hii] at hc
  have hcT := strPassT_core_string M xfer roots conj keep positive d s t
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc L T
  rw [← hii] at hcT
  exact longPass_compress _ _ _ _ i hi hc _ _ _ hcT

/-- **The realisation of the lift of a string over `𝒩`**, read out of the string (Lemma 15.46). -/
abbrev stringBaseReal (hpc : IsPlace M s pc) (L : List FineLetter) {Lt : Type} [Fintype Lt] [DecidableEq Lt]
    (i : Matrix (stringWire d L × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
      Lt ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L)) :
    Matrix ((shoreFamily M).Tup s × strType q (realPow (wordLen L))) Lt ℂ :=
  realOfString (placeReadout M d s pc (Corner.bothSidesFP M xfer roots conj keep positive d s hpc))
    (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii)

/-- **The realisation of the lift of a string over `𝒩'`**: `ρ'_L = Γ^* (ρ_L ⊗ 1)`. -/
abbrev longerStringReal (hpc : IsPlace M s pc) (L : List FineLetter) {Lt : Type} [Fintype Lt] [DecidableEq Lt]
    (i : Matrix (stringWire d L × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
      Lt ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L)) :
    Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (realPow (wordLen L)))
      (Lt × (shoreFamily M).Tup t) ℂ :=
  (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (realPow (wordLen L))))ᴴ *
    (stringBaseReal M xfer roots conj keep positive d s hpc L i hi hii ⊗ₖ
      (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ))

/-- **Lemma 15.46 for the lift of a string over `𝒩`**: `ρ_L` is a realisation with `ν_L`, and the passages read
through it are realisable. -/
theorem stringBaseRealisation (hpc : IsPlace M s pc) (L : List FineLetter) {Lt : Type} [Fintype Lt] [DecidableEq Lt]
    (i : Matrix (stringWire d L × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
      Lt ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L)) :
    IsRealisation (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii) (wordLen L)
        (stringBaseReal M xfer roots conj keep positive d s hpc L i hi hii) (placeScale pair L) ∧
      PassagesRealised (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii) (wordLen L)
        (stringBaseReal M xfer roots conj keep positive d s hpc L i hi hii) (placeScale pair L) := by
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  have hex := Corner.bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc
  have hrd := Corner.bothSides_stringReadout M xfer roots conj keep positive d hpc hex.2
  exact ⟨(hrd.1.1 L (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii)).1,
    string_passagesRealised M xfer roots conj keep d s positive hpc L
      (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii)⟩

/-- **Lemma 15.56 (vi) for a string, the realisations**: `ρ'_L = Γ^* (ρ_L ⊗ 1)` is a realisation of the lift of `L`
over `𝒩'` with the same `ν`, and the passages over `𝒩'` read through it are realisable. -/
theorem longerString_realisations (hpc : IsPlace M s pc) (L : List FineLetter) {Lt : Type} [Fintype Lt] [DecidableEq Lt]
    (i : Matrix (stringWire d L × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
      Lt ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L)) :
    IsRealisation (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii) (wordLen L)
        (longerStringReal M xfer roots conj keep positive d s t hpc L i hi hii) (placeScale pair L) ∧
      PassagesRealised (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii) (wordLen L)
        (longerStringReal M xfer roots conj keep positive d s t hpc L i hi hii) (placeScale pair L) := by
  obtain ⟨hρ, hρp⟩ := stringBaseRealisation M xfer roots conj keep positive d s hpc L i hi hii
  have H := stringHostHyps M xfer roots conj keep positive d s hpc L
  have hint := longTau_intertwines_string M xfer roots conj keep positive d s t hpc L H
    (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii) i hi hii rfl
  have hR1 := realisable_through_longOut M xfer conj keep positive t s
  have uN := longerStrPassN_unitary M d s t L
  refine ⟨?_, fun T => ?_⟩
  · exact longLift_isRealisation H
      (stringHostHyps M xfer roots conj keep positive d (N := Pt + 1 + n) (CodeFamily.appendSort t s)
        (isPlace_appended M s t hpc) L)
      (longerStrPassN M d s t L) (longerStrPassN_leftProductLaw M d s t L) uN
      (longerStrPassN_passRight M d s t L) (tailRho_leftProductLaw (shoreFamily M) s t) hi hii
      (longHost_core_string M xfer roots conj keep positive d s t _ hpc L) _ rfl _
      (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii).isPass _ rfl _
      (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii).isPass
      _ _ hρ hint (hR1 _ _)
  · exact passagesRealised_beside (shoreKindCharts M) s t (realPow (wordLen L))
      (stringBaseReal M xfer roots conj keep positive d s hpc L i hi hii) (placeScale pair L)
      (longTau M s t (longerStrPassN M d s t L) i) hint
      (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii).R
      (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii).R
      (longerString_passages M xfer roots conj keep positive d s t hpc L i hi hii) hR1 hρp T

/-- **Lemma 15.56 (vi), the passage of a lift of grade zero through the lift of a string**: for an object `X` of
grade zero at a place `c` and a string `L` (a single wire, for instance) at a place `c'`, the passage `u_{X,L}` over
`𝒩'`, read through the realisation `ρ'_L`, is the passage over `𝒩` beside the identity of `ℛ`, the further list of the
lift of `L` carried through `X^♮` by `τ_X` at the end. -/
theorem longer_wirePass (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    {L₁ : Type} [Fintype L₁] [DecidableEq L₁]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L₁ ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass []))
    {pc' : (shoreFamily M).Tup s → ℂ} (hpc' : IsPlace M s pc') (L : List FineLetter)
    {Lt : Type} [Fintype Lt] [DecidableEq Lt]
    (j : Matrix (stringWire d L × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
      Lt ℂ)
    (hj : jᴴ * j = 1)
    (hjj : j * jᴴ = hostPiFull pc' ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc')
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc' (padded T)) [] L)) :
    longPassOut (1 : Matrix (Lt × (shoreFamily M).Tup t) (Lt × (shoreFamily M).Tup t) ℂ)
        (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i) ((shoreFamily M).frameMul t) *
        (show Matrix ((Lt × (shoreFamily M).Tup t) × (L₁ × (shoreFamily M).Tup t))
            ((L₁ × (shoreFamily M).Tup t) × (Lt × (shoreFamily M).Tup t)) ℂ from
          liftCross (longerPlaceLift M xfer roots conj keep positive d s t hpc X
              (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X) i hi hii)
            (longerStringLift M xfer roots conj keep positive d s t hpc' L j hj hjj) (wordLen L)
            (longerStringReal M xfer roots conj keep positive d s t hpc' L j hj hjj) (placeScale pair L)) =
      ((show Matrix (Lt × L₁) (L₁ × Lt) ℂ from
          liftCross (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii)
            (stringBaseLift M xfer roots conj keep positive d s hpc' L j hj hjj) (wordLen L)
            (stringBaseReal M xfer roots conj keep positive d s hpc' L j hj hjj) (placeScale pair L)) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longPassIn (V := L₁) (1 : Matrix (Lt × (shoreFamily M).Tup t) (Lt × (shoreFamily M).Tup t) ℂ)
          (longTau M s t (longerStrPassN M d s t L) j) ((shoreFamily M).frameMul t) := by
  have hk' := GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X
  have hint := longTau_intertwines_string M xfer roots conj keep positive d s t hpc' L
    (stringHostHyps M xfer roots conj keep positive d s hpc' L)
    (stringBaseLift M xfer roots conj keep positive d s hpc' L j hj hjj) j hj hjj rfl
  exact liftCross_beside (shoreKindCharts M) s t (realPow (wordLen L))
    (stringBaseReal M xfer roots conj keep positive d s hpc' L j hj hjj) (placeScale pair L)
    (longTau M s t (longerStrPassN M d s t L) j) hint
    (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i) _ _
    (longer_passages M xfer roots conj keep positive d s t hpc X hk' i hi hii
      (fun T => strPassT_core M xfer roots conj keep positive d s t _ hpc X hk' T) (realPow (wordLen L)))

/-- **Lemma 15.56 (vi), the passage of the lift of one string through that of another**: for strings `L` at a place
`c` and `L'` at a place `c'` (two single wires, for instance), the passage `c_{L,L'}` over `𝒩'`, read through the
realisation `ρ'_{L'}`, is the passage over `𝒩` beside the identity of `ℛ`, the further list of the lift of `L'`
carried through the lift of `L` by `τ_L` at the end. -/
theorem longer_wireCross (hpc : IsPlace M s pc) (L : List FineLetter) {L₁ : Type} [Fintype L₁] [DecidableEq L₁]
    (i : Matrix (stringWire d L × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
      L₁ ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L))
    {pc' : (shoreFamily M).Tup s → ℂ} (hpc' : IsPlace M s pc') (L' : List FineLetter)
    {Lt : Type} [Fintype Lt] [DecidableEq Lt]
    (j : Matrix (stringWire d L' × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
      Lt ℂ)
    (hj : jᴴ * j = 1)
    (hjj : j * jᴴ = hostPiFull pc' ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc')
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc' (padded T)) [] L')) :
    longPassOut (1 : Matrix (Lt × (shoreFamily M).Tup t) (Lt × (shoreFamily M).Tup t) ℂ)
        (longTau M s t (longerStrPassN M d s t L) i) ((shoreFamily M).frameMul t) *
        (show Matrix ((Lt × (shoreFamily M).Tup t) × (L₁ × (shoreFamily M).Tup t))
            ((L₁ × (shoreFamily M).Tup t) × (Lt × (shoreFamily M).Tup t)) ℂ from
          liftCross (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii)
            (longerStringLift M xfer roots conj keep positive d s t hpc' L' j hj hjj) (wordLen L')
            (longerStringReal M xfer roots conj keep positive d s t hpc' L' j hj hjj) (placeScale pair L')) =
      ((show Matrix (Lt × L₁) (L₁ × Lt) ℂ from
          liftCross (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii)
            (stringBaseLift M xfer roots conj keep positive d s hpc' L' j hj hjj) (wordLen L')
            (stringBaseReal M xfer roots conj keep positive d s hpc' L' j hj hjj) (placeScale pair L')) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longPassIn (V := L₁) (1 : Matrix (Lt × (shoreFamily M).Tup t) (Lt × (shoreFamily M).Tup t) ℂ)
          (longTau M s t (longerStrPassN M d s t L') j) ((shoreFamily M).frameMul t) := by
  have hint := longTau_intertwines_string M xfer roots conj keep positive d s t hpc' L'
    (stringHostHyps M xfer roots conj keep positive d s hpc' L')
    (stringBaseLift M xfer roots conj keep positive d s hpc' L' j hj hjj) j hj hjj rfl
  exact liftCross_beside (shoreKindCharts M) s t (realPow (wordLen L'))
    (stringBaseReal M xfer roots conj keep positive d s hpc' L' j hj hjj) (placeScale pair L')
    (longTau M s t (longerStrPassN M d s t L') j) hint
    (longTau M s t (longerStrPassN M d s t L) i) _ _
    (longerString_passages M xfer roots conj keep positive d s t hpc L i hi hii (realPow (wordLen L')))

/-- **Lemma 15.56 ((11a) Longer lists), for the lifts of the strings of fine classes** (the single wires among them):
for a string `L` at a place of `𝒩`, on the range of an isometry `i` onto the projection of its lift over `𝒩`,
(a) `ℛ` acts on the lift over `𝒩'` from the right by its product and from the left through `τ_L`, and `𝒩` as on the lift
over `𝒩` beside `ℛ`; (b) `τ_L` is unitary and satisfies (13.passage); (c) the passages over `𝒩'` are those over `𝒩`
beside the identity of `ℛ`; (d) the realisations `ρ_L` and `ρ'_L = Γ^* (ρ_L ⊗ 1)` are realisations with the same `ν`
and the passages read through them are realisable; (e) the lifts of the maps of `𝔉₁` over `𝒩'` are those over `𝒩`
beside the identity of `ℛ`; (f) the passage `c_{L,L'}` of the lift of `L` through that of a string `L'` at any place,
over `𝒩'`, is the passage over `𝒩` beside the identity of `ℛ`. -/
theorem longer_lists_strings (hpc : IsPlace M s pc) (L : List FineLetter) {L₁ : Type} [Fintype L₁] [DecidableEq L₁]
    (i : Matrix (stringWire d L × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
      L₁ ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L)) :
    -- (a) the actions
    (    (∀ ρ : (shoreFamily M).Tup t → ℂ, (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii).Λ.bim.r
        (tailVec (shoreFamily M) s t ρ) = (1 : Matrix L₁ L₁ ℂ) ⊗ₖ listRight (shoreFamily M) t ρ) ∧
      (∀ ρ : (shoreFamily M).Tup t → ℂ, (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii).Λ.bim.l
        (tailVec (shoreFamily M) s t ρ) =
          passLeftAct ((shoreFamily M).frameMul t) (longTau M s t (longerStrPassN M d s t L) i) ρ) ∧
      (∀ η : (shoreFamily M).Tup s → ℂ, (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii).Λ.bim.l
        ((shoreFamily M).appendedConst t s η) =
          (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii).Λ.bim.l η ⊗ₖ
            (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) ∧
      (∀ η : (shoreFamily M).Tup s → ℂ, (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii).Λ.bim.r
        ((shoreFamily M).appendedConst t s η) =
          passRightAct (shoreFamily M) s t (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii).Λ.bim.r η)) ∧
    -- (b) the passage `τ_L`
    (    (longTau M s t (longerStrPassN M d s t L) i * (longTau M s t (longerStrPassN M d s t L) i)ᴴ = 1 ∧
        (longTau M s t (longerStrPassN M d s t L) i)ᴴ * longTau M s t (longerStrPassN M d s t L) i = 1) ∧
      MatrixPassNatural unitCarrierPassage (longTau M s t (longerStrPassN M d s t L) i)
          (furtherUnitCol ((shoreFamily M).Tup t)) ∧
        MatrixPassNatural (successiveCablePassage (longTau M s t (longerStrPassN M d s t L) i)
            (longTau M s t (longerStrPassN M d s t L) i))
          (longTau M s t (longerStrPassN M d s t L) i) ((shoreFamily M).frameMul t)) ∧
    -- (c) the passages
    (∀ T : List Bool,
    longPassOut (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
        (longTau M s t (longerStrPassN M d s t L) i) ((shoreFamily M).frameMul t) *
        (show Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) × (L₁ × (shoreFamily M).Tup t))
            ((L₁ × (shoreFamily M).Tup t) × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T)) ℂ from
          (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii).R T) =
      ((stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii).R T ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longPassIn (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
          (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) ((shoreFamily M).frameMul t)) ∧
    -- (d) the realisations
    ((    IsRealisation (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii) (wordLen L)
        (stringBaseReal M xfer roots conj keep positive d s hpc L i hi hii) (placeScale pair L) ∧
      PassagesRealised (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii) (wordLen L)
        (stringBaseReal M xfer roots conj keep positive d s hpc L i hi hii) (placeScale pair L)) ∧
      (    IsRealisation (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii) (wordLen L)
        (longerStringReal M xfer roots conj keep positive d s t hpc L i hi hii) (placeScale pair L) ∧
      PassagesRealised (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii) (wordLen L)
        (longerStringReal M xfer roots conj keep positive d s t hpc L i hi hii) (placeScale pair L))) ∧
    -- (e) the lifted maps of `𝔉₁`
    (∀ (L' : List FineLetter) {L₂ : Type} [Fintype L₂] [DecidableEq L₂]
      (i₂ : Matrix (stringWire d L' × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
        L₂ ℂ)
      (hi₂ : i₂ᴴ * i₂ = 1)
      (hii₂ : i₂ * i₂ᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
        (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
          (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L'))
      (g : Matrix (stringWire d L') (stringWire d L) ℂ),
      FineMap M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) L L' g →
    IsLiftOf (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii)
        (stringBaseLift M xfer roots conj keep positive d s hpc L' i₂ hi₂ hii₂) g
        (i₂ᴴ * (g ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
          (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) * i) ∧
      IsLiftOf (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii)
        (longerStringLift M xfer roots conj keep positive d s t hpc L' i₂ hi₂ hii₂) g
        ((i₂ᴴ * (g ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
          (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) * i) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ))) ∧
    -- (f) the passages of one string lift through another
    (∀ {pc' : (shoreFamily M).Tup s → ℂ} (hpc' : IsPlace M s pc') (L' : List FineLetter)
      {Lt : Type} [Fintype Lt] [DecidableEq Lt]
      (j : Matrix (stringWire d L' × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
        Lt ℂ)
      (hj : jᴴ * j = 1)
      (hjj : j * jᴴ = hostPiFull pc' ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
        (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc')
          (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc' (padded T)) [] L')),
    longPassOut (1 : Matrix (Lt × (shoreFamily M).Tup t) (Lt × (shoreFamily M).Tup t) ℂ)
        (longTau M s t (longerStrPassN M d s t L) i) ((shoreFamily M).frameMul t) *
        (show Matrix ((Lt × (shoreFamily M).Tup t) × (L₁ × (shoreFamily M).Tup t))
            ((L₁ × (shoreFamily M).Tup t) × (Lt × (shoreFamily M).Tup t)) ℂ from
          liftCross (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii)
            (longerStringLift M xfer roots conj keep positive d s t hpc' L' j hj hjj) (wordLen L')
            (longerStringReal M xfer roots conj keep positive d s t hpc' L' j hj hjj) (placeScale pair L')) =
      ((show Matrix (Lt × L₁) (L₁ × Lt) ℂ from
          liftCross (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii)
            (stringBaseLift M xfer roots conj keep positive d s hpc' L' j hj hjj) (wordLen L')
            (stringBaseReal M xfer roots conj keep positive d s hpc' L' j hj hjj) (placeScale pair L')) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longPassIn (V := L₁) (1 : Matrix (Lt × (shoreFamily M).Tup t) (Lt × (shoreFamily M).Tup t) ℂ)
          (longTau M s t (longerStrPassN M d s t L') j) ((shoreFamily M).frameMul t)) :=
  ⟨longerString_actions M xfer roots conj keep positive d s t hpc L i hi hii,
    longerString_tau M xfer roots conj keep positive d s t hpc L i hi hii,
    longerString_passages M xfer roots conj keep positive d s t hpc L i hi hii,
    ⟨stringBaseRealisation M xfer roots conj keep positive d s hpc L i hi hii,
      longerString_realisations M xfer roots conj keep positive d s t hpc L i hi hii⟩,
    fun L' L₂ _ _ i₂ hi₂ hii₂ g hg => longerString_maps M xfer roots conj keep positive d s t hpc i hi hii i₂ hi₂ hii₂ g hg,
    fun hpc' L' Lt _ _ j hj hjj =>
      longer_wireCross M xfer roots conj keep positive d s t hpc L i hi hii hpc' L' j hj hjj⟩

end Strings

end SymPlGH.Paper.Section15Steps
