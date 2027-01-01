module

public import SymPlGH.Paper.Section15StepsBundlesLongStringOf
public import SymPlGH.Paper.Section15StepsBundlesLongerStrings

/-!
# Section 15.11, Lemma 15.56 (vi): the passages of a string of fine classes through the strings over the longer lists

Over `𝒩' = 𝒩 ⊗ ℛ`, at a place of `𝒩`, for a string `L` of fine classes and a string `T`, the cut passage `R̃'_{L,T}`
of `L` through the padded string `T` over `𝒩'`, read through the embedding `J` of `L ⊗ H ⊗ M ⊗ ℛ` (`besideEmbed`, with
the further lists passing `L` letter by letter and then `M`) and through `Γ_T`, is the cut passage `R̃_{L,T}` over `𝒩`
beside the identity of `ℛ`.

* `strPassT_core_string`: **`m_{U,W}(1 ⊗ J^*) R̃' (J ⊗ 1) = (R̃ ⊗ 1) m_{W,U}`** through `Γ_T`, cut by `(Π ⊗ 1) ⊗ 1`,
  `Π` the projection of the lift of `L` over `𝒩`, with `Φ_L` written `longerStrPassN`.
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

section CoreStrings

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

/-- **Lemma 15.56, (vi): the passage of a string of fine classes through a string over the longer lists** (the form
used for the passages of the lift of the string over `𝒩'`): `R̃'_{L,T}` read through `J` and `Γ_T` and cut to the
range of `Π ⊗ 1` is `R̃_{L,T}` beside the identity of `ℛ`, the further lists passing `L` letter by letter and then
`H ⊗ M`. -/
theorem strPassT_core_string (hpc : IsPlace M s pc) (L : List FineLetter) (T : List Bool) :
    longPassOut (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
        (besidePass (shoreFamily M) t (legHPass M s t) (longerStrPassN M d s t L)) ((shoreFamily M).frameMul t) *
        ((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T)
          ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ) ⊗ₖ
          (besideEmbed M s t (longerStrPassN M d s t L))ᴴ) *
        strPassT (n := Pt + n) M (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c
          (cutStringThrough (M := M) (d := d) (sort := CodeFamily.appendSort t s)
            (pc := (shoreFamily M).appendedConst t s pc)
            (FP := fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
              (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) T L) *
        (besideEmbed M s t (longerStrPassN M d s t L) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T)
            ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ)) *
        ((hostPiFull pc c
            (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
              (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L) ⊗ₖ
            (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T)
            ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ)) =
      (strPassT M s pc c
          (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
            (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) T L) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longPassIn (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
          (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) ((shoreFamily M).frameMul t) *
        ((hostPiFull pc c
            (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
              (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L) ⊗ₖ
            (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T)
            ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ℂ)) :=
  strPassT_core_string_of M xfer roots conj keep positive d s t c hpc L T

end CoreStrings

end SymPlGH.Paper.Section15Steps
