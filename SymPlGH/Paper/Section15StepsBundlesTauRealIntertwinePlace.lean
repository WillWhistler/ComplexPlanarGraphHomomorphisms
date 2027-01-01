module

public import SymPlGH.Paper.Section15StepsBundlesTauRealIntertwine
public import SymPlGH.Paper.Section15StepsBundlesTauRealHost
public import SymPlGH.Paper.Section15StepsBundlesTauRealReadout

/-!
# Section 15.11, Lemma 15.56 (v), as printed: `τ` is the compression by `ρ_X` of the passage of `ℛ` through `𝒩 ⊗ T_X`

For the realisation `ρ_X` of the lift read out by the readouts of Lemma 15.46 (`placeReadout`), at the passages of
Lemma 15.39: `(ρ_X ⊗ 1) τ = Φ_{T_X} (1 ⊗ ρ_X)`.

* `longTau_intertwines`.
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
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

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
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin (Pt + 1) → Bool) {pc : (shoreFamily M).Tup s → ℂ} {c : ℝ}

local notation "Gm" => CodeFamily.Tup (shoreFamily M) s × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) s × strType q [false]

include xfer roots conj keep positive in
/-- **Lemma 15.56 (v), as printed: `τ` is the compression by the realisation `ρ_X` of the passage of `ℛ` through
`𝒩 ⊗ T_X`**: at a place, for the passages of Lemma 15.39 and the realisation read out by the readouts of Lemma 15.46,
`(ρ_X ⊗ 1) τ = Φ_{T_X} (1 ⊗ ρ_X)`. -/
theorem longTau_intertwines (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (H : HostHyps pc c (X.pass [])) (Y : Lifted X)
    (i : Matrix (X.Xo × (Gh × Gm)) Y.Λ.L ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c (X.pass []))
    (hψ : Y.Λ.ψ = liftPsi pc c (X.pass []) i) :
    (realOf (placeReadout M d s pc (Corner.bothSidesFP M xfer roots conj keep positive d s hpc)) Y ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i =
      longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (realPow (wordLen X.word))) *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ
          realOf (placeReadout M d s pc (Corner.bothSidesFP M xfer roots conj keep positive d s hpc)) Y) :=
  longTau_intertwines_of M xfer roots conj keep positive d s t hpc X H Y i hi hii hψ _
    (placeReadout_natural M xfer roots conj keep positive d s t hpc)
    (frameUnit_transparent_rho (shoreFamily M) s t)

end Shores

end SymPlGH.Paper.Section15Steps
