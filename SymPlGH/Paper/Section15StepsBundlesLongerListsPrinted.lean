module

public import SymPlGH.Paper.Section15StepsBundlesLongerJoinStringRealisation

/-!
# Section 15.11, Lemma 15.56 ((11a) Longer lists), with the realisation as printed

Let `𝒩' = 𝒩 ⊗ ℛ` be a list algebra with further numbers and `X` an object of grade zero at a place of `𝒩`, at the
passages of Lemma 15.39, whose lift over `𝒩` lies on the range of an isometry `i`. Lemma 15.56 with its clause (e) as
printed: the realisation of the lift over `𝒩'`, read out of the string of `X` by the readouts over `𝒩'`, is
`ρ'_X = Γ^* (ρ_X ⊗ 1)` (`realOf_longer`), and it is a realisation with the same `ν`, through which the passages over
`𝒩'` are realisable; likewise for the strings of fine classes (`realOfString_longer`).

* `longer_lists_printed`: **Lemma 15.56** for the objects of grade zero, clauses (a) to (g), (e) as printed;
* `longer_lists_strings_printed`: **Lemma 15.56** for the strings of fine classes, (d) as printed;
* `longer_lists_lemma_printed`: **Lemma 15.56**, for the objects of grade zero and the strings of fine classes.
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
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin (Pt + 1) → Bool) {pc : (shoreFamily M).Tup s → ℂ}

/-- **Lemma 15.56 ((11a) Longer lists), with (e) as printed.** Let `𝒩' = 𝒩 ⊗ ℛ` be a list algebra with further
numbers, `X` an object of grade zero at a place of `𝒩` (at the passages of Lemma 15.39) and `i` an isometry onto the
projection of its lift `X^♮` over `𝒩`. Then the lift of `X` over `𝒩'` is `X^♮` with the factor `ℛ` beside it (on the
range of `i' = J (i ⊗ 1)`, with space `X^♮ × ℛ`):
(a) `ℛ` acts from the right by its product and from the left through the passage `τ : ℛ ⊗ X^♮ → X^♮ ⊗ ℛ` of the further
lists through the lift; `𝒩` acts from the left as on `X^♮` beside `ℛ`, and from the right through the further lists;
(b) `τ` is unitary, satisfies the conditions (13.passage) for the product of `ℛ`, and is realisable;
(c) the passages `R'_{X,T}` over `𝒩'` are the passages `R_{X,T}` over `𝒩` beside the identity of `ℛ`, the further list
of the string carried through the lift by `τ`;
(d) for every map `f` of `𝔉₀` from `X` to an object `X₂` of grade zero, the lift of `f` over `𝒩'` is its lift over `𝒩`
beside the identity of `ℛ`;
(e) the realisation of the lift over `𝒩'` (Lemma 15.46) is `ρ'_X = Γ^* (ρ_X ⊗ 1)`, `ρ_X` the realisation of the lift
over `𝒩`; both are realisations with the same `ν`, and the passages read through them are realisable;
(f) for every object `Y` of grade zero at a place `c'`, the passage `c_{X,Y}` over `𝒩'` is the passage over `𝒩` beside
the identity of `ℛ`, the further list of `Y^♮` carried through `X^♮` at the end;
(g) for every string `L` of fine classes at a place `c'`, the passage `u_{X,L}` over `𝒩'` is the passage over `𝒩`
beside the identity of `ℛ`, the further list of the lift of `L` carried through `X^♮` at the end. -/
theorem longer_lists_printed (hpc : IsPlace M s pc)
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
      (f : Matrix X₂.Xo X.Xo ℂ), F0Map X X₂ f →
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
    -- (e) the realisation `ρ'_X = Γ^* (ρ_X ⊗ 1)` of the lift over `𝒩'`, and the realisations
    ((IsRealisation (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii) (wordLen X.word)
          (longerBaseReal M xfer roots conj keep positive d s hpc X i hi hii) (placeScale pair X.word) ∧
        PassagesRealised (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii) (wordLen X.word)
          (longerBaseReal M xfer roots conj keep positive d s hpc X i hi hii) (placeScale pair X.word)) ∧
      (realOf (placeReadout (N := Pt + 1 + (n + 1)) M d (CodeFamily.appendSort t s)
          ((shoreFamily M).appendedConst t s pc)
          (Corner.bothSidesFP (N := Pt + 1 + (n + 1)) M xfer roots conj keep positive d (CodeFamily.appendSort t s)
            (isPlace_appended M s t hpc)))
        (X := GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + 1 + (n + 1)) M xfer roots conj
          keep positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)))
        (longerPlaceLift M xfer roots conj keep positive d s t hpc X
          (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X) i hi hii) =
        longerReal M xfer roots conj keep positive d s t hpc X i hi hii ∧
      IsRealisation (longerPlaceLift M xfer roots conj keep positive d s t hpc X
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
  obtain ⟨ha, hb, hc, hd, ⟨he₁, he₂⟩, hf, hg⟩ :=
    longer_lists M xfer roots conj keep positive d s t hpc X i hi hii
  exact ⟨ha, hb, hc, hd, ⟨he₁, realOf_longer M xfer roots conj keep positive d s t hpc X i hi hii, he₂⟩, hf, hg⟩

/-- **Lemma 15.56 for a string of fine classes, with the realisation as printed**: (a) `ℛ` acts on the lift over `𝒩'`
from the right by its product and from the left through `τ_L`, and `𝒩` as on the lift over `𝒩` beside `ℛ`; (b) `τ_L` is
unitary and satisfies (13.passage); (c) the passages over `𝒩'` are those over `𝒩` beside the identity of `ℛ`; (d) the
realisation of the lift over `𝒩'` (Lemma 15.46) is `ρ'_L = Γ^* (ρ_L ⊗ 1)`, `ρ_L` the realisation of the lift over `𝒩`;
both are realisations with the same `ν` and the passages read through them are realisable; (e) the lifts of the maps
of `𝔉₁` over `𝒩'` are those over `𝒩` beside the identity of `ℛ`; (f) the passage `c_{L,L'}` of the lift of `L` through
that of a string `L'` at any place, over `𝒩'`, is the passage over `𝒩` beside the identity of `ℛ`. -/
theorem longer_lists_strings_printed (hpc : IsPlace M s pc) (L : List FineLetter) {L₁ : Type} [Fintype L₁] [DecidableEq L₁]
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
    -- (d) the realisation `ρ'_L = Γ^* (ρ_L ⊗ 1)` of the lift over `𝒩'`, and the realisations
    ((    IsRealisation (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii) (wordLen L)
        (stringBaseReal M xfer roots conj keep positive d s hpc L i hi hii) (placeScale pair L) ∧
      PassagesRealised (stringBaseLift M xfer roots conj keep positive d s hpc L i hi hii) (wordLen L)
        (stringBaseReal M xfer roots conj keep positive d s hpc L i hi hii) (placeScale pair L)) ∧
      (realOfString (placeReadout (N := Pt + 1 + (n + 1)) M d (CodeFamily.appendSort t s)
          ((shoreFamily M).appendedConst t s pc)
          (Corner.bothSidesFP (N := Pt + 1 + (n + 1)) M xfer roots conj keep positive d (CodeFamily.appendSort t s)
            (isPlace_appended M s t hpc)))
        (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii) =
        longerStringReal M xfer roots conj keep positive d s t hpc L i hi hii ∧
        IsRealisation (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii) (wordLen L)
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
          (longTau M s t (longerStrPassN M d s t L') j) ((shoreFamily M).frameMul t)) := by
  obtain ⟨ha, hb, hc, ⟨hd₁, hd₂⟩, he, hf⟩ :=
    longer_lists_strings M xfer roots conj keep positive d s t hpc L i hi hii
  exact ⟨ha, hb, hc, ⟨hd₁, realOfString_longer M xfer roots conj keep positive d s t hpc L i hi hii, hd₂⟩, he, hf⟩

/-- **Lemma 15.56 ((11a) Longer lists), as printed**: for a list algebra `𝒩' = 𝒩 ⊗ ℛ` with further numbers, the lift
over `𝒩'` of an object of grade zero (`longer_lists_printed`) and of a string of fine classes, the single wires among
them (`longer_lists_strings_printed`), at a place of `𝒩`, is the lift over `𝒩` with the factor `ℛ` beside it, on which `ℛ` acts
from the right by its product and from the left through a unitary passage `τ` satisfying (13.passage), realisable for
the objects of grade zero; the realisation of the lift of an object or a string over `𝒩'` is `Γ^* (ρ ⊗ 1)`; and the passages,
the lifted maps of `𝔉₀` and `𝔉₁`, the realisations and the passages `c_{X,Y}`, `u_{X,L}` and `c_{L,L'}` over `𝒩'` are
those over `𝒩` beside the identity of `ℛ`. -/
theorem longer_lists_lemma_printed :
    (∀ (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass [])),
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
      (f : Matrix X₂.Xo X.Xo ℂ), F0Map X X₂ f →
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
    -- (e) the realisation `ρ'_X = Γ^* (ρ_X ⊗ 1)` of the lift over `𝒩'`, and the realisations
    ((IsRealisation (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii) (wordLen X.word)
          (longerBaseReal M xfer roots conj keep positive d s hpc X i hi hii) (placeScale pair X.word) ∧
        PassagesRealised (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii) (wordLen X.word)
          (longerBaseReal M xfer roots conj keep positive d s hpc X i hi hii) (placeScale pair X.word)) ∧
      (realOf (placeReadout (N := Pt + 1 + (n + 1)) M d (CodeFamily.appendSort t s)
          ((shoreFamily M).appendedConst t s pc)
          (Corner.bothSidesFP (N := Pt + 1 + (n + 1)) M xfer roots conj keep positive d (CodeFamily.appendSort t s)
            (isPlace_appended M s t hpc)))
        (X := GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + 1 + (n + 1)) M xfer roots conj
          keep positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)))
        (longerPlaceLift M xfer roots conj keep positive d s t hpc X
          (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X) i hi hii) =
        longerReal M xfer roots conj keep positive d s t hpc X i hi hii ∧
      IsRealisation (longerPlaceLift M xfer roots conj keep positive d s t hpc X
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
          (longTau M s t (longerStrPassN M d s t L₃) j) ((shoreFamily M).frameMul t))) ∧
    (∀ (hpc : IsPlace M s pc) (L : List FineLetter) {L₁ : Type} [Fintype L₁] [DecidableEq L₁]
    (i : Matrix (stringWire d L × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
      L₁ ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L)),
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
      (realOfString (placeReadout (N := Pt + 1 + (n + 1)) M d (CodeFamily.appendSort t s)
          ((shoreFamily M).appendedConst t s pc)
          (Corner.bothSidesFP (N := Pt + 1 + (n + 1)) M xfer roots conj keep positive d (CodeFamily.appendSort t s)
            (isPlace_appended M s t hpc)))
        (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii) =
        longerStringReal M xfer roots conj keep positive d s t hpc L i hi hii ∧
        IsRealisation (longerStringLift M xfer roots conj keep positive d s t hpc L i hi hii) (wordLen L)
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
          (longTau M s t (longerStrPassN M d s t L') j) ((shoreFamily M).frameMul t))) :=
  ⟨fun hpc X _ _ _ i hi hii => longer_lists_printed M xfer roots conj keep positive d s t hpc X i hi hii,
    fun hpc L _ _ _ i hi hii => longer_lists_strings_printed M xfer roots conj keep positive d s t hpc L i hi hii⟩

end Longer

end SymPlGH.Paper.Section15Steps
