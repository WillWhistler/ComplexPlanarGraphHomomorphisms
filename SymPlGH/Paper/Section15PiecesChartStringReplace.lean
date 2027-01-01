module

public import SymPlGH.Paper.Section15PiecesChartStringFactor
public import SymPlGH.Paper.Section15PiecesDual1572

/-!
# Replacing the first operator in a cut string by an element of the chart

The operator coming from the first doubled wire commutes with the right
action of the numbering algebra. The two descriptions of the cut let us
sandwich it by the cut projection, where surjectivity of the piece chart
applies. The same right-linearity then removes the extra cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

private theorem chartString_factor_comm {Λ Y : Type}
    [Fintype Λ] [Fintype Y] [DecidableEq Λ] [DecidableEq Y]
    (c : Matrix (Y × Λ) (Λ × Y) ℂ) (hc : c * cᴴ = 1)
    (A : Matrix Y Y ℂ) (L Z : Matrix Λ Λ ℂ) (hz : L * Z = Z * L) :
    chartRightFactor c A L * (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Z) * c) =
      (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Z) * c) * chartRightFactor c A L := by
  have h (F G : Matrix (Y × Λ) (Y × Λ) ℂ) :
      (cᴴ * F * c) * (cᴴ * G * c) = cᴴ * (F * G) * c := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc c cᴴ, hc, Matrix.one_mul]
  rw [chartRightFactor, h, h, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, hz]

private theorem chartString_replace_cut {Y : Type} [Fintype Y]
    {g G N : Matrix Y Y ℂ} (h : g = G * N) (hid : N * N = N) (hG : G * N = N * G)
    (X : Matrix Y Y ℂ) (hX : X * N = N * X) : g * X * G = g * X * g := by
  have hfix : g * N = g := by rw [h, Matrix.mul_assoc, hid]
  calc
    _ = (g * N) * X * G := by rw [hfix]
    _ = _ := by rw [Matrix.mul_assoc g N X, ← hX, ← Matrix.mul_assoc g X N,
      Matrix.mul_assoc, ← hG, ← h]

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

local notation "PP" => pieceProj M xfer roots conj keep positive d lxfer hpc R
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R
local notation "RC" => rightCut M xfer roots conj keep positive d lxfer hpc R
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
local notation "DW" => strType q [false, true]
local notation "X₀" => liftChart (frobRegAlg R) (frobRefPass R V₀) B₀

/-- Surjectivity on the first cut piece replaces a right-linear first factor by a lift chart. -/
theorem chart_string_replace (x : Cs.X pieceSort)
    {e f : Fin k → ℂ} (hc : Cp e) (hf : Cp f) (hee : LC e (PP x) = RC f (PP x))
    (hon : ∀ T ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e (PP x),
      ∃ a, pieceChartN M xfer roots conj keep positive d lxfer hpc R e (PP x) a = T)
    (A : Matrix DW DW ℂ) (i : Fin k) :
    ∃ a : Fin k × (Z₀).L → ℂ,
      LC e (PP x) * chartRightFactor (R.carrierPass V₀) A
        (leftMulR (frobRegAlg R) (Pi.single i 1)) * PP x = LC e (PP x) * X₀ a * PP x := by
  let g := LC e (PP x)
  let U := chartRightFactor (R.carrierPass V₀) A (leftMulR (frobRegAlg R) (Pi.single i 1))
  have hG := pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x
  have hg : g * g = g := leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R hc x
  have hgr (z) : g * NR z = NR z * g :=
    leftCut_rightLinear_of M xfer roots conj keep positive d lxfer hpc R e hG z
  have hu (z) : U * NR z = NR z * U := by
    rw [numRight_eq_carrierConj]
    exact chartString_factor_comm (R.carrierPass V₀) (R.carrierPass_unitary _).2 A _ _
      (leftMulR_rightMulR_comm_dual (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _ z)
  have hm : g * U * g ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e (PP x) := by
    refine ⟨?_, ?_, ?_⟩
    · change g * (g * U * g) = _
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hg]
    · change (g * U * g) * g = _
      rw [Matrix.mul_assoc, hg]
    · intro z
      rw [Matrix.mul_assoc, hgr, ← Matrix.mul_assoc, Matrix.mul_assoc g U, hu,
        ← Matrix.mul_assoc g, hgr]
      simp only [Matrix.mul_assoc]
  obtain ⟨a, ha⟩ := hon _ hm
  have hfn : NR f * NR f = NR f := by rw [← numRight_prod, hf.2.1]
  have hright : g = PP x * NR f := hee
  refine ⟨a, ?_⟩
  calc
    g * U * PP x = g * U * g := chartString_replace_cut hright hfn (hG f) U (hu f)
    _ = g * X₀ a * g := ha.symm
    _ = g * X₀ a * PP x := (chartString_replace_cut hright hfn (hG f) (X₀ a)
      (balancedCore_chartCore_comm_numRight M xfer roots conj keep positive d lxfer hpc R a f)).symm

end SymPlGH.Paper.Section15Steps

