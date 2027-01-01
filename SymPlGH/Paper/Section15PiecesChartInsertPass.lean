module

public import SymPlGH.Paper.Section15PiecesT3_1572GapBase
public import SymPlGH.Paper.Section15PiecesT3_1572GapUncut
public import SymPlGH.Paper.Section15PiecesChartUncutSucc

/-!
# Passing an inserted unit through the doubled wire

The gap weights reduce the long passage to the passage of the shorter
word. Applying the same weights to the uncut chart inserts the unit on
the removed letters.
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


open SymPlGH.Evaluation.Odd.Codes (sum_kronecker_place kronecker_sum_place)

private theorem chart_afterP_drop {Y Λ T V W : Type}
    [Fintype Y] [Fintype Λ] [Fintype T] [DecidableEq T]
    [Fintype V] [Fintype W] [DecidableEq W]
    (c : Matrix (Y × Λ) (Λ × Y) ℂ)
    (P : Matrix (Y × V) (V × Y) ℂ) (Q : Matrix (Y × W) (W × Y) ℂ)
    (drop : V → W) (g : V → ℂ) (w : W)
    (K : V → Matrix (Λ × T) (Λ × T) ℂ) (L : W → Matrix (Λ × T) (Λ × T) ℂ)
    (hp : ∀ b, ∑ a, (if drop a = w then g a else 0) • passageBlock P b a =
        g b • passageBlock Q (drop b) w)
    (hk : ∀ h, L h = ∑ b, (if drop b = h then g b else 0) • K b) :
    ∑ a, (if drop a = w then g a else 0) • afterP c P a K = afterP c Q w L := by
  have hm :
      (∑ a, (if drop a = w then g a else 0) • ∑ b, passageBlock P b a ⊗ₖ K b) =
      ∑ h, passageBlock Q h w ⊗ₖ L h := by
    simp only [hk, kronecker_sum_place, Finset.smul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [← Matrix.smul_kronecker, ← sum_kronecker_place, hp]
    simp only [Matrix.smul_kronecker, Matrix.kronecker_smul]
    simp only [ite_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  conv_rhs => rw [afterP, ← hm, submatrix_finsum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [afterP, ← Matrix.smul_mul, ← Matrix.mul_smul]
  rfl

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc


variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
local notation "WL" => wordL M xfer roots conj keep positive d hpc
local notation "UC" => stringChartU M xfer roots conj keep positive d lxfer hpc R
local notation "Uw" => unitVecW M xfer roots conj keep positive d lxfer hpc R
local notation "Pw" => liftWordPassDW M xfer roots conj keep positive d hpc
local notation "Idrop" => gapDropI M xfer roots conj keep positive d hpc
local notation "Iw" => gapWeightI M xfer roots conj keep positive d hpc
local notation "Ins" => insUnit M xfer roots conj keep positive d hpc

variable {u : (Z₀).L → ℂ}
  (hu : ∀ (y y'' : strType q [false, true]) (l'' : (Z₀).L),
    ∑ l, u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') =
      if y = y'' then u l'' else 0)


include hu in
/-- The weighted long passage acts by inserting the unit after the short passage. -/
theorem chart_insert_pass (xs ys : List (Cs.X pieceSort)) (w : WL (zw ys.length)) :
    ∑ V, (if Idrop ys xs V = w then Iw u ys xs V else 0) •
      afterP (cP) (Pw (zw (xs ++ ys).length)) V
        (fun W => UC (xs ++ ys).length (Uw (zw (xs ++ ys).length) W)) =
    afterP (cP) (Pw (zw ys.length)) w
      (fun h => UC (xs ++ ys).length (Ins u [] xs ys (Uw (zw ys.length) h))) := by
  refine chart_afterP_drop (cP) (Pw (zw (xs ++ ys).length)) (Pw (zw ys.length))
    (Idrop ys xs) (Iw u ys xs) w
    (fun W => UC (xs ++ ys).length (Uw (zw (xs ++ ys).length) W))
    (fun h => UC (xs ++ ys).length (Ins u [] xs ys (Uw (zw ys.length) h)))
    (passBlockDW_gapI_mat M xfer roots conj keep positive d hpc hu ys xs w) ?_
  intro h
  have hi : Ins u [] xs ys (Uw (zw ys.length) h) =
      ∑ V, (if Idrop ys xs V = h then Iw u ys xs V else 0) • Uw (zw (xs ++ ys).length) V :=
    insUnit_unitVecW' M xfer roots conj keep positive d lxfer hpc R (u := u) [] xs ys h
  simp only [hi, map_sum, map_smul]

end SymPlGH.Paper.Section15Steps
