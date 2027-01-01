module

public import SymPlGH.Paper.Section15PiecesCentreSeparability
public import SymPlGH.Paper.Section15PiecesChartSummandDimCentre

/-!
# The bundled separability diagram is the lifted centre projection (Lemma 15.63, Lemma 15.72 Step 8)

The separability diagram `D₀` of the grade-zero algebra `𝔄` is its centre projection, `D₀ = Z_𝔄` with the factor
`κ = 1` in the normalisation of Lemma 15.67 (`zeroAlgSepD₀_eq_centreProj`). So `D₀` is a map of `𝔉₀`
(`zeroAlgSepD₀_realisable`), and by the uniqueness of lifts (rule (L2)) its lift `D̲` is the lift
`Ẑ = |s|² ι̲ ι̲^*` of `Z_𝔄` (`zeroAlgSepL_eq_centreProjL`); in particular `D̲` fixes the lifted inclusion of the centre,
`D̲ ι̲ = ι̲` (`zeroAlgSepL_inclL`), and is a self-adjoint idempotent.

Paper: Lemma 15.63 (Step 3, *The centre*); Lemma 15.72 (Step 8, the calculus of the lifts: the bundle of `Z` is read as
the projection onto the span of the units of the summands); rule (L2).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZW" => centreWithProduct M xfer roots conj keep positive d hpc

/-- **The centre projection read on `𝔄` is a map of `𝔉₀`**: `Z_𝔄 = ι_𝔄^* (ι_Z ι_Z^*) ι_𝔄`, the projection onto the
centre being a map of `𝔉₁` on the doubled wire. -/
theorem zeroAlgCentreProj_F0 :
    F0Map (BA).X (BA).X (zeroAlgCentreProj M xfer roots conj keep positive d hpc) := by
  have h := F0Map.of_raw xfer conj keep (BA).X (BA).X ((ZW).B.X.fineMap_proj xfer conj keep)
  have e : zeroAlgCentreProj M xfer roots conj keep positive d hpc =
      (zeroAlgIota M xfer roots conj keep positive d hpc)ᴴ * (centreIota M xfer roots conj keep positive d hpc *
        (centreIota M xfer roots conj keep positive d hpc)ᴴ) * zeroAlgIota M xfer roots conj keep positive d hpc := by
    unfold zeroAlgCentreProj
    rw [centreIota_range]
  rw [e]
  exact h

/-- **The separability diagram of `𝔄` is realisable**: `D₀ = Z_𝔄` is a map of `𝔉₀`. -/
theorem zeroAlgSepD₀_realisable : ZeroAlgSepRealisable M xfer roots conj keep positive d hpc := by
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_smul, zeroAlgSepD₀_eq_centreProj]
  exact zeroAlgCentreProj_F0 M xfer roots conj keep positive d hpc

/-- **The bundled separability diagram is the lifted centre projection** (`κ = 1`): `D̲ = Ẑ = |s|² ι̲ ι̲^*`, the lifts of
`D₀ = Z_𝔄` being unique (rule (L2)). -/
theorem zeroAlgSepL_eq_centreProjL (h : ZeroAlgSepRealisable M xfer roots conj keep positive d hpc) :
    zeroAlgSepL M xfer roots conj keep positive d hpc h = zeroAlgCentreProjL M xfer roots conj keep positive d hpc := by
  have hD := zeroAlgSepL_spec M xfer roots conj keep positive d hpc h
  rw [zeroAlgSepD₀_eq_centreProj] at hD
  exact isLiftOf_unique hpc hD (zeroAlgCentreProjL_spec M xfer roots conj keep positive d hpc)

/-- **The bundled separability diagram fixes the lifted inclusion of the centre**: `D̲ ι̲ = ι̲` (`κ = 1`). -/
theorem zeroAlgSepL_inclL (h : ZeroAlgSepRealisable M xfer roots conj keep positive d hpc) :
    HMul.hMul (zeroAlgSepL M xfer roots conj keep positive d hpc h) (zeroAlgInclL M xfer roots conj keep positive d hpc) =
      zeroAlgInclL M xfer roots conj keep positive d hpc := by
  rw [zeroAlgSepL_eq_centreProjL]
  exact zeroAlgCentreProjL_inclL M xfer roots conj keep positive d hpc

/-- The bundled separability diagram is self-adjoint. -/
theorem zeroAlgSepL_herm (h : ZeroAlgSepRealisable M xfer roots conj keep positive d hpc) :
    (zeroAlgSepL M xfer roots conj keep positive d hpc h)ᴴ = zeroAlgSepL M xfer roots conj keep positive d hpc h := by
  rw [zeroAlgSepL_eq_centreProjL]
  exact zeroAlgCentreProjL_herm M xfer roots conj keep positive d hpc

/-- The bundled separability diagram is idempotent. -/
theorem zeroAlgSepL_idem (h : ZeroAlgSepRealisable M xfer roots conj keep positive d hpc) :
    zeroAlgSepL M xfer roots conj keep positive d hpc h * zeroAlgSepL M xfer roots conj keep positive d hpc h =
      zeroAlgSepL M xfer roots conj keep positive d hpc h := by
  rw [zeroAlgSepL_eq_centreProjL]
  exact zeroAlgCentreProjL_idem M xfer roots conj keep positive d hpc

end SymPlGH.Paper.Section15Steps
