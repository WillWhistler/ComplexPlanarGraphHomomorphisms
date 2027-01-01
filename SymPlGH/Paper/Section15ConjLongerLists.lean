module

public import SymPlGH.Paper.Section15ConjLongerMaps
public import SymPlGH.Paper.Section15StepsBundlesLongerListsAssembled

/-!
# Section 15.11, Lemmas 15.56 and 15.66: longer lists, for the maps with the conjugate passages

Lemma 15.56 ((11a) Longer lists) with the lifted maps of `𝔉₁` and `𝔉₀` read for the maps of `FineMapC` and `F0MapC`
(with the conjugate passages `ū` of Step 1, Lemma 15.66):

* `longer_lists_stringsC`: for a string of fine classes;
* `longer_listsC`: for an object of grade zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin (Pt + 1) → Bool) {pc : (shoreFamily M).Tup s → ℂ}

/-- **Lemma 15.56 ((11a) Longer lists), for the lifts of the strings of fine classes** (the single wires among them):
for a string `L` at a place of `𝒩`, on the range of an isometry `i` onto the projection of its lift over `𝒩`,
(a) `ℛ` acts on the lift over `𝒩'` from the right by its product and from the left through `τ_L`, and `𝒩` as on the lift
over `𝒩` beside `ℛ`; (b) `τ_L` is unitary and satisfies (13.passage); (c) the passages over `𝒩'` are those over `𝒩`
beside the identity of `ℛ`; (d) the realisations `ρ_L` and `ρ'_L = Γ^* (ρ_L ⊗ 1)` are realisations with the same `ν`
and the passages read through them are realisable; (e) the lifts of the maps of `𝔉₁` over `𝒩'` are those over `𝒩`
beside the identity of `ℛ`; (f) the passage `c_{L,L'}` of the lift of `L` through that of a string `L'` at any place,
over `𝒩'`, is the passage over `𝒩` beside the identity of `ℛ`. -/
theorem longer_lists_stringsC (hpc : IsPlace M s pc) (L : List FineLetter) {L₁ : Type} [Fintype L₁] [DecidableEq L₁]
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
      FineMapC M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) L L' g →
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
          (longTau M s t (longerStrPassN M d s t L') j) ((shoreFamily M).frameMul t)) := by
  have h := longer_lists_strings M xfer roots conj keep positive d s t hpc L i hi hii
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun L' L₂ _ _ i₂ hi₂ hii₂ g hg => longerString_mapsC M xfer roots conj keep positive d s t hpc i hi hii i₂ hi₂ hii₂ g hg,
    h.2.2.2.2.2⟩

/-- **Lemma 15.56 ((11a) Longer lists).** Let `𝒩' = 𝒩 ⊗ ℛ` be a list algebra with further numbers, `X` an object of
grade zero at a place of `𝒩` (at the passages of Lemma 15.39) and `i` an isometry onto the projection of its lift
`X^♮` over `𝒩`. Then the lift of `X` over `𝒩'` is `X^♮` with the factor `ℛ` beside it (on the range of
`i' = J (i ⊗ 1)`, with space `X^♮ × ℛ`):
(a) `ℛ` acts from the right by its product and from the left through the passage `τ : ℛ ⊗ X^♮ → X^♮ ⊗ ℛ` of the further
lists through the lift; `𝒩` acts from the left as on `X^♮` beside `ℛ`, and from the right through the further lists;
(b) `τ` is unitary, satisfies the conditions (13.passage) for the product of `ℛ`, and is realisable (read through the
realisation `ρ_X` of the lift);
(c) the passages `R'_{X,T}` over `𝒩'` are the passages `R_{X,T}` over `𝒩` beside the identity of `ℛ`, the further list
of the string carried through the lift by `τ`;
(d) for every map `f` of `𝔉₀` with the conjugate passages (Lemma 15.66) from `X` to an object `X₂` of grade zero, the lift of `f` over `𝒩'` is its lift over `𝒩`
beside the identity of `ℛ`;
(e) the realisation of the lift over `𝒩'` is `ρ'_X = Γ^* (ρ_X ⊗ 1)`, with the same `ν`, and the passages over `𝒩'` read
through it are realisable, as those over `𝒩` read through `ρ_X` are;
(f) for every object `Y` of grade zero at a place `c'`, the passage `c_{X,Y}` over `𝒩'` is the passage over `𝒩` beside
the identity of `ℛ`, the further list of `Y^♮` carried through `X^♮` at the end;
(g) for every string `L` of fine classes at a place `c'` (a single wire, for instance), the passage `u_{X,L}` over `𝒩'`
is the passage over `𝒩` beside the identity of `ℛ`, the further list of the lift of `L` carried through `X^♮` at the
end. The lifts of the strings themselves are treated in `longer_lists_strings`. -/
theorem longer_listsC (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass [])) :
    -- (a) the actions
    ((∀ ρ : (shoreFamily M).Tup t → ℂ, (longerPlaceLift M xfer roots conj keep positive d s t hpc X
          (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X) i hi hii).Λ.bim.r
          (tailVec (shoreFamily M) s t ρ) = (1 : Matrix L L ℂ) ⊗ₖ listRight (shoreFamily M) t ρ) ∧
      (∀ ρ : (shoreFamily M).Tup t → ℂ, (longerPlaceLift M xfer roots conj keep positive d s t hpc X
          (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X) i hi hii).Λ.bim.l
          (tailVec (shoreFamily M) s t ρ) =
        passLeftAct ((shoreFamily M).frameMul t) (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i) ρ) ∧
      (∀ η : (shoreFamily M).Tup s → ℂ, (longerPlaceLift M xfer roots conj keep positive d s t hpc X
          (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X) i hi hii).Λ.bim.l
          ((shoreFamily M).appendedConst t s η) =
        (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii).Λ.bim.l η ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) ∧
      (∀ η : (shoreFamily M).Tup s → ℂ, (longerPlaceLift M xfer roots conj keep positive d s t hpc X
          (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X) i hi hii).Λ.bim.r
          ((shoreFamily M).appendedConst t s η) =
        passRightAct (shoreFamily M) s t (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii).Λ.bim.r η)) ∧
    -- (b) the passage `τ` of the further lists through the lift
    ((longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i *
          (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i)ᴴ = 1 ∧
        (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i)ᴴ *
          longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i = 1) ∧
      (MatrixPassNatural unitCarrierPassage (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i)
          (furtherUnitCol ((shoreFamily M).Tup t)) ∧
        MatrixPassNatural (successiveCablePassage (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i)
            (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i))
          (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i) ((shoreFamily M).frameMul t)) ∧
      ((((shoreKindCharts M).listChart t).tensor (((shoreKindCharts M).listChart s).tensor
          ((shoreKindCharts M).legString (realPow (wordLen X.word))))).Realisable
        ((((shoreKindCharts M).listChart s).tensor ((shoreKindCharts M).legString (realPow (wordLen X.word)))).tensor
          ((shoreKindCharts M).listChart t))
        ((longerBaseReal M xfer roots conj keep positive d s hpc X i hi hii ⊗ₖ
            (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
          longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i *
          ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ
            (longerBaseReal M xfer roots conj keep positive d s hpc X i hi hii)ᴴ)))) ∧
    -- (c) the passages
    (∀ T : List Bool,
      longPassOut (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
          (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i) ((shoreFamily M).frameMul t) *
          (show Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) × (L × (shoreFamily M).Tup t))
              ((L × (shoreFamily M).Tup t) × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T)) ℂ from
            (longerPlaceLift M xfer roots conj keep positive d s t hpc X
              (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X) i hi hii).R T) =
        ((longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii).R T ⊗ₖ
            (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
          longPassIn (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
            (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) ((shoreFamily M).frameMul t)) ∧
    -- (d) the lifted maps
    (∀ (X₂ : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
      {L₂ : Type} [Fintype L₂] [DecidableEq L₂]
      (i₂ : Matrix (X₂.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L₂ ℂ)
      (hi₂ : i₂ᴴ * i₂ = 1)
      (hii₂ : i₂ * i₂ᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X₂.pass []))
      (f : Matrix X₂.Xo X.Xo ℂ), F0MapC X X₂ f →
      IsLiftOf (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii)
          (longerBaseLift M xfer roots conj keep positive d s hpc X₂ i₂ hi₂ hii₂) f
          (i₂ᴴ * (f ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
            (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) * i) ∧
        IsLiftOf (longerPlaceLift M xfer roots conj keep positive d s t hpc X
            (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X) i hi hii)
          (longerPlaceLift M xfer roots conj keep positive d s t hpc X₂
            (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X₂) i₂ hi₂ hii₂) f
          ((i₂ᴴ * (f ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
            (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) * i) ⊗ₖ
            (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ))) ∧
    -- (e) the realisations
    ((IsRealisation (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii) (wordLen X.word)
          (longerBaseReal M xfer roots conj keep positive d s hpc X i hi hii) (placeScale pair X.word) ∧
        PassagesRealised (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii) (wordLen X.word)
          (longerBaseReal M xfer roots conj keep positive d s hpc X i hi hii) (placeScale pair X.word)) ∧
      (IsRealisation (longerPlaceLift M xfer roots conj keep positive d s t hpc X
            (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X) i hi hii) (wordLen X.word)
          (longerReal M xfer roots conj keep positive d s t hpc X i hi hii) (placeScale pair X.word) ∧
        PassagesRealised (longerPlaceLift M xfer roots conj keep positive d s t hpc X
            (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X) i hi hii) (wordLen X.word)
          (longerReal M xfer roots conj keep positive d s t hpc X i hi hii) (placeScale pair X.word))) ∧
    -- (f) the passages of one lift through another
    (∀ {pc' : (shoreFamily M).Tup s → ℂ} (hpc' : IsPlace M s pc')
      (Y : GradeZeroRange M d s pc' (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc' (padded T)))
      {L₂ : Type} [Fintype L₂] [DecidableEq L₂]
      (i₂ : Matrix (Y.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L₂ ℂ)
      (hi₂ : i₂ᴴ * i₂ = 1)
      (hii₂ : i₂ * i₂ᴴ = hostPiFull pc' ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (Y.pass [])),
      longPassOut (1 : Matrix (L₂ × (shoreFamily M).Tup t) (L₂ × (shoreFamily M).Tup t) ℂ)
          (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i) ((shoreFamily M).frameMul t) *
          (show Matrix ((L₂ × (shoreFamily M).Tup t) × (L × (shoreFamily M).Tup t))
              ((L × (shoreFamily M).Tup t) × (L₂ × (shoreFamily M).Tup t)) ℂ from
            liftCross (longerPlaceLift M xfer roots conj keep positive d s t hpc X
                (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X) i hi hii)
              (longerPlaceLift M xfer roots conj keep positive d s t hpc' Y
                (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc' Y) i₂ hi₂ hii₂)
              (wordLen Y.word) (longerReal M xfer roots conj keep positive d s t hpc' Y i₂ hi₂ hii₂)
              (placeScale pair Y.word)) =
        ((show Matrix (L₂ × L) (L × L₂) ℂ from
            liftCross (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii)
              (longerBaseLift M xfer roots conj keep positive d s hpc' Y i₂ hi₂ hii₂) (wordLen Y.word)
              (longerBaseReal M xfer roots conj keep positive d s hpc' Y i₂ hi₂ hii₂) (placeScale pair Y.word)) ⊗ₖ
            (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
          longPassIn (V := L) (1 : Matrix (L₂ × (shoreFamily M).Tup t) (L₂ × (shoreFamily M).Tup t) ℂ)
            (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc' Y) i₂) ((shoreFamily M).frameMul t)) ∧
    -- (g) the passages of the lift through the lifts of the strings of fine classes (the single wires among them)
    (∀ {pc' : (shoreFamily M).Tup s → ℂ} (hpc' : IsPlace M s pc') (L₃ : List FineLetter)
      {Lt : Type} [Fintype Lt] [DecidableEq Lt]
      (j : Matrix (stringWire d L₃ × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
        Lt ℂ)
      (hj : jᴴ * j = 1)
      (hjj : j * jᴴ = hostPiFull pc' ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
        (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc')
          (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc' (padded T)) [] L₃)),
    longPassOut (1 : Matrix (Lt × (shoreFamily M).Tup t) (Lt × (shoreFamily M).Tup t) ℂ)
        (longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i) ((shoreFamily M).frameMul t) *
        (show Matrix ((Lt × (shoreFamily M).Tup t) × (L × (shoreFamily M).Tup t))
            ((L × (shoreFamily M).Tup t) × (Lt × (shoreFamily M).Tup t)) ℂ from
          liftCross (longerPlaceLift M xfer roots conj keep positive d s t hpc X
              (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X) i hi hii)
            (longerStringLift M xfer roots conj keep positive d s t hpc' L₃ j hj hjj) (wordLen L₃)
            (longerStringReal M xfer roots conj keep positive d s t hpc' L₃ j hj hjj) (placeScale pair L₃)) =
      ((show Matrix (Lt × L) (L × Lt) ℂ from
          liftCross (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii)
            (stringBaseLift M xfer roots conj keep positive d s hpc' L₃ j hj hjj) (wordLen L₃)
            (stringBaseReal M xfer roots conj keep positive d s hpc' L₃ j hj hjj) (placeScale pair L₃)) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longPassIn (V := L) (1 : Matrix (Lt × (shoreFamily M).Tup t) (Lt × (shoreFamily M).Tup t) ℂ)
          (longTau M s t (longerStrPassN M d s t L₃) j) ((shoreFamily M).frameMul t)) := by
  have hk' := GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X
  have h := longer_lists M xfer roots conj keep positive d s t hpc X i hi hii
  exact ⟨h.1, h.2.1, h.2.2.1,
    fun X₂ L₂ _ _ i₂ hi₂ hii₂ f hf => longer_mapsC M xfer roots conj keep positive d s t hpc X X₂ hk'
      (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X₂) i hi hii i₂ hi₂ hii₂ f
      (Corner.F0MapC.to_longerC M xfer roots conj keep positive d t hpc hf),
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

end Longer

end SymPlGH.Paper.Section15Steps
