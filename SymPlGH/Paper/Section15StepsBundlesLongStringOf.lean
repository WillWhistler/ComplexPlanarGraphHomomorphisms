module

public import SymPlGH.Paper.Section15StepsBundlesLongStringCore

/-!
# Section 15.11, Lemma 15.56 (vi): the passages through the strings over the longer lists, for any wire

The identity `strPassT_core_full` for a wire `X` passing the padded strings by `c_T` over `𝒩` and `c'_T` over `𝒩'`,
with the passage `c'_T` read through `Γ` equal to `c_T` followed by a unitary `ρ` (the passage of the further lists
through `X`, read backwards), natural for the passages of `ℛ` and respecting the product of `ℛ`.

* `strPassT_core_of`: the identity for such a wire;
* `strPassT_core_string_of`: for a string of fine classes, cut to the range of `Π ⊗ 1`.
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Of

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

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.56, (vi), for a wire passing the padded strings beside `ℛ`**: the passage `R̃'_{X,T}` over `𝒩'`, read
through `J` and `Γ_T`, is `R̃_{X,T}` beside the identity of `ℛ`. -/
theorem strPassT_core_of (hpc : IsPlace M s pc) {Xo : Type} [Fintype Xo] [DecidableEq Xo] (T : List Bool)
    (cT : Matrix (((shoreFamily M).Tup s × strType q (padded T)) × Xo) (Xo × ((shoreFamily M).Tup s × strType q (padded T))) ℂ)
    (cT' : Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded T)) × Xo)
      (Xo × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded T))) ℂ)
    (ρ : Matrix ((shoreFamily M).Tup t × Xo) (Xo × (shoreFamily M).Tup t) ℂ)
    (hS : PassBeside (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T))) cT' cT ρ) (uρ : ρᴴ * ρ = 1 ∧ ρ * ρᴴ = 1)
    (hbr : CommutesPass (successiveCarrierPassage ρᴴ (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T))))
      (successiveCarrierPassage (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T))) ρᴴ) cT)
    (hLaw : LeftProductLaw (successiveCarrierPassage ρᴴ (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))) ((shoreFamily M).frameMul t)) :
    longPassOut (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) (besidePass (shoreFamily M) t (legHPass M s t) (successiveCarrierPassage ρᴴ (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))) ((shoreFamily M).frameMul t) *
        ((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ) ⊗ₖ (besideEmbed M s t (successiveCarrierPassage ρᴴ (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))))ᴴ) *
        strPassT (n := Pt + n) M (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c cT' *
        (besideEmbed M s t (successiveCarrierPassage ρᴴ (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ)) =
      (strPassT M s pc c cT ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longPassIn (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) ((shoreFamily M).frameMul t) := by
  set Γh := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]) with hΓh
  set Γm := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]) with hΓm
  set ΓE := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)) with hΓE
  set ΓU := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T) with hΓU
  set mR := (shoreFamily M).frameMul t with hmR
  have ut := longStrPass_unitary (shoreKindCharts M) s t [true]
  have uN := successiveCarrierPassage_unitary ρᴴ (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
    (by rw [conjTranspose_conjTranspose]; exact uρ.2) (by rw [conjTranspose_conjTranspose]; exact uρ.1) ut.2 ut.1
  have hRN : RightProductLaw (successiveCarrierPassage ρᴴ (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))) mR :=
    rightProductLaw_of_leftProductLaw _ _ ⟨uN.2, uN.1⟩ hLaw
  have hK := insPassS_natural cT (strIns M s pc c T) ρᴴ (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T))) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
    hbr (strIns_natural M s pc c t hpc T)
  have habs := longMul_absPiS (strCon M s pc c T) (insPassS cT (strIns M s pc c T)) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
    (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T))) (successiveCarrierPassage ρᴴ (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) mR (fun r a b t' => (shoreFamily M).frameMul_assoc t r a b t')
    (listMul_coisometry (shoreFamily M) t) (longStrPass_unitary (shoreKindCharts M) s t [false]).1 uN.2 hRN
    (longPhi_rightProductLaw (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) hK
  have hβ := strCon_long M s pc c t hpc T
  have hι := strIns_long M s pc c t hpc T
  have hKt := insPassS_tilde ΓE Γm ΓU cT'
    (strIns M (n := Pt + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c T) cT
    (strIns M s pc c T) ρ _ _ mR hS hι
  have uE := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T))
  have uU := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)
  have hconj := absPiS_conj ΓU Γh (longBesideX Xo Γm) ΓE uE.2
    (strCon M (n := Pt + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c T)
    (insPassS cT'
      (strIns M (n := Pt + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c T))
  rw [hβ, hKt] at hconj
  have hJ := longEmbed_eq_absJ (shoreFamily M) t (successiveCarrierPassage ρᴴ (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))) Γh Γm
  rw [longPassOut_eq, longPassIn_eq]
  refine longString_transport (c2 := Equiv.prodCongr (Equiv.refl _) (longIdx1 Xo ((shoreFamily M).Tup s × strType q [false])
      ((shoreFamily M).Tup s × strType q [true]) ((shoreFamily M).Tup t)))
    (c3 := Equiv.prodCongr (longIdx1 Xo ((shoreFamily M).Tup s × strType q [false])
      ((shoreFamily M).Tup s × strType q [true]) ((shoreFamily M).Tup t)) (Equiv.refl _))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hJ uU.2
    (longMul_besidePass (shoreFamily M) t (legHPass M s t) (successiveCarrierPassage ρᴴ (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))) mR) ?_ ?_ ?_ ?_
    (longMul_reindexW (shoreFamily M) t _ mR) habs
  · rw [conjTranspose_submatrix, absJ_eq_longMul, conjTranspose_conjTranspose, kron_submatrix_right]
  · rw [legsBeside_eq (shoreFamily M) t Γh Γm,
      strPassT_eq_absPiS M (n := Pt + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c T,
      kron_submatrix_right, kron_submatrix_left, conjTranspose_submatrix]
    exact (submatrix_mul3 _ _ _ _ _ _ _).trans (congrArg (fun Z => Matrix.submatrix Z _ _) hconj)
  · rw [absJ_eq_longMul, kron_submatrix_left]
  · rw [strPassT_eq_absPiS M s pc c T, kron_submatrix_left]


/-- **Lemma 15.56, (vi), for a string of fine classes**: the passage `R̃'_{L,T}` of a string `L` over `𝒩'`, read
through `J` and `Γ_T` and cut to the range of `Π ⊗ 1`, is `R̃_{L,T}` beside the identity of `ℛ`; the further lists
pass `L` letter by letter. -/
theorem strPassT_core_string_of (hpc : IsPlace M s pc) (L : List FineLetter) (T : List Bool) :
      longPassOut (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
          (besidePass (shoreFamily M) t (legHPass M s t) (successiveCarrierPassage (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ
            (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))) ((shoreFamily M).frameMul t) *
          ((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ) ⊗ₖ (besideEmbed M s t (successiveCarrierPassage (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ
            (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))))ᴴ) *
          strPassT (n := Pt + n) M (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c (cutStringThrough (M := M) (d := d) (sort := CodeFamily.appendSort t s) (pc := (shoreFamily M).appendedConst t s pc) (FP := fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) T L) *
          (besideEmbed M s t (successiveCarrierPassage (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ
            (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ)) *
          ((hostPiFull pc c (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc) (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ)) =
        (strPassT M s pc c (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc) (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) T L) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
          longPassIn (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
            (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) ((shoreFamily M).frameMul t) *
          ((hostPiFull pc c (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc) (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ)) := by
  have hFP : ∀ (T : List Bool) (b : Bool), PassBeside
      (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
      (finePassOf (Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) b)
      (finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) b)
      (listRhoPass (shoreFamily M) t (fineCarrier M d b)) :=
    fun T b => Corner.finePassOf_appended M xfer roots conj keep positive d t hpc (padded T) b
  obtain ⟨u1, u2⟩ := framePassage_unitary (shoreFamily M) t (wordCarrier M d L)
  have uρ : (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ * listRhoPass (shoreFamily M) t (wordCarrier M d L) = 1 ∧
      listRhoPass (shoreFamily M) t (wordCarrier M d L) * (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ = 1 :=
    ⟨by rw [listRhoPass, conjTranspose_conjTranspose]; exact u1, by rw [listRhoPass, conjTranspose_conjTranspose]; exact u2⟩
  have hbr := ((CommutesPass.passOne (cX := (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ)).passKron
    (returning_longListPass M s t hpc (padded T))).passComp
      (stringThrough_rho_braid M xfer roots conj keep positive d t hpc T L)
  have hLaw : LeftProductLaw (successiveCarrierPassage (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ
      (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))) ((shoreFamily M).frameMul t) :=
    leftProductLaw_successive _ _ _
    (by rw [listRhoPass, conjTranspose_conjTranspose]
        exact leftProductLaw_framePassage (shoreFamily M) t (wordCarrier M d L))
    (longPhi_leftProductLaw (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
  rw [strPassT_core_of M s t c hpc T _ _ _ (cutString_appended M d t hpc hFP T L) uρ hbr hLaw]

end Of

end SymPlGH.Paper.Section15Steps
