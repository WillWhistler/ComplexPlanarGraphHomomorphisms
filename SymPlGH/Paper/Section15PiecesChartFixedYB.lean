module

public import SymPlGH.Paper.Section15PiecesPassages1572
public import SymPlGH.Paper.Section15PiecesT2_1572Calc
public import SymPlGH.Paper.Section15StepsBundlesObjectBraid
public import SymPlGH.Paper.Section13StepsDualYB
public import SymPlGH.Core.ProbeHalfBraidCableNaturality

/-!
# Yang–Baxter for the numbering, a bundle, and the doubled wire

The bundle passage is a map of carriers. Naturality of the numbering
passage for this map gives the half-braid. Unitarity of the numbering
passage through the bundle gives the reverse crossing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

/-- Naturality of a crossing for the carrier system gives its half-braid with the numbering. -/
theorem chart_fixed_yb_of_hom {σ U Y : Type} [Fintype σ] [DecidableEq σ] [Fintype U]
    [DecidableEq U] [Fintype Y] [DecidableEq Y] {F : FrobCodeFamily σ} {Cs : F.Coords} {k : ℕ}
    (R : Cs.FrameResolution k) {V : F.Carrier Y} {W : F.Carrier U}
    {P : Matrix (Y × U) (U × Y) ℂ} (h : FrobCodeFamily.Carrier.Hom (W.tensor V) (V.tensor W) P) :
    MatrixPassNatural (successiveCablePassage (R.carrierPass V) P)
      (successiveCablePassage P (R.carrierPass V)) (R.carrierPass W) := by
  have hhom := carrierPass_mul_of_hom R h
  rw [R.carrierPass_tensor, R.carrierPass_tensor] at hhom
  exact (probeHalfBraid_iff_cableNatural _ _ _).mp (probeHalfBraid_of_commutesPass hhom)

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
  {k : ℕ} (R : Cs.FrameResolution k)

local notation "Vc" => doubledCarrier M xfer roots conj keep positive d lxfer hpc
local notation "Uc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)
local notation "Pd" B:max => bundlePassB M xfer roots conj keep positive d B [false, true]

/-- The numbering crossing of a bundle is natural for passage through the doubled wire. -/
theorem chart_fixed_yb (B : LiftObj M xfer roots conj keep positive d hpc) :
    MatrixPassNatural (successiveCablePassage (R.carrierPass Vc) (Pd B))
      (successiveCablePassage (Pd B) (R.carrierPass Vc)) (R.carrierPass (Uc B)) :=
  chart_fixed_yb_of_hom R (bundlePassB_jointHom M xfer roots conj keep positive d lxfer hpc B)

/-- The adjoint numbering crossing takes the two passages in the opposite order. -/
theorem chart_fixed_yb_adj (B : LiftObj M xfer roots conj keep positive d hpc) :
    MatrixPassNatural (successiveCablePassage (Pd B) (R.carrierPass Vc))
      (successiveCablePassage (R.carrierPass Vc) (Pd B)) (R.carrierPass (Uc B))ᴴ := by
  have h := (probeHalfBraid_iff_cableNatural _ _ _).mpr
    (chart_fixed_yb M xfer roots conj keep positive d lxfer hpc R B)
  have hu := R.carrierPass_unitary (Uc B)
  exact (probeHalfBraid_iff_cableNatural _ _ _).mp (StepsDualYB.probeHalfBraid_adjoint hu.1 hu.2 h)

end SymPlGH.Paper.Section15Steps

