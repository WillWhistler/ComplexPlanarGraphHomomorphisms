module

public import SymPlGH.Paper.Section15PiecesChartInsertStepBlocks
public import SymPlGH.Paper.Section15PiecesChartInsertStepColumns

/-!
# Insertion through one piece of a string

Read a map from the empty word on the unit, carry each coefficient through
the doubled wire, and extend by right linearity. The result is the transported
coefficient acting by left multiplication in the passed coordinates.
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

local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
local notation "LL" => liftL M xfer roots conj keep positive d hpc k
local notation "WL" => wordL M xfer roots conj keep positive d hpc
local notation "PD" => PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R
local notation "NL" => numLeft M xfer roots conj keep positive d lxfer hpc R
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R
local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R
local notation "wL" => wordLeft M xfer roots conj keep positive d lxfer hpc R
local notation "cp" => carriedPast M xfer roots conj keep positive d lxfer hpc R
local notation "LWD" => liftWordPassDW M xfer roots conj keep positive d hpc
local notation "UV" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R


private theorem chart_insert_move_cut (x : Cs.X pieceSort)
    (X : PassDatum M xfer roots conj keep positive d lxfer hpc R) (e : Fin k → ℂ) :
    datumPiecePass X x *
      ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
    (LC e (Pr x) ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) * liftStrandPass (k := k) X.ρ := by
  rw [datumPiecePass_intertwine_left, datumPiecePass, X.rel x, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rfl

/-- The transport rule with the output label fixed, prior to extension at the unit columns. -/
theorem chart_insert_step_blocks (x : Cs.X pieceSort) (n : ℕ)
    (g : Matrix (LL (zw n)) (LL []) ℂ) (n1 : WL (zw n) → WL [] → Fin k → ℂ) {e : Fin k → ℂ}
    (hgl : ∀ z, g * wL [] z = wL (zw n) z * g)
    (h1 : datumPiecePass (PD (zw n)) x * (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      cp (V₀) (rightMulMat (frobRegAlg R) n1) * datumPiecePass (PD []) x *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)))
    (w' : WL (zw n)) :
    ∑ w, LC e (Pr x) * (sliceBlock g w () ⊗ₖ passageBlock (LWD (zw n)) w' w) =
      LC e (Pr x) * NR (n1 w' ()) := by
  have hg : (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (WL (zw n)) (WL (zw n)) ℂ)) ⊗ₖ
        (1 : Matrix DW DW ℂ)) * (g ⊗ₖ (1 : Matrix DW DW ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    exact congrArg (fun m => m ⊗ₖ ((1 : Matrix DW DW ℂ) * (1 : Matrix DW DW ℂ))) (hgl e)
  rw [Matrix.mul_assoc, hg, ← Matrix.mul_assoc, chart_insert_move_cut,
    Matrix.mul_assoc (cp (V₀) _), chart_insert_move_cut] at h1
  have hb := chart_insert_blocks (PD (zw n)).ρ g (LC e (Pr x))
    (cp (V₀) (rightMulMat (frobRegAlg R) n1)) h1 w'
  have hρ : (PD (zw n)).ρ = LWD (zw n) := wordDWPass_eq_liftWordPassDW _ _ _ _ _ _ _ _ _
  rw [hρ, carriedPast_rightMulMat, sliceBlock_sum_single] at hb
  exact hb.trans (leftCut_comm_numRight M xfer roots conj keep positive d lxfer hpc R
    (pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x) (e := e) _).symm

/-- The coefficients of a map from the unit are its blocks read on the unit vector. -/
theorem chart_insert_mapUnit (n : ℕ) (g : Matrix (LL (zw n)) (LL []) ℂ) (w : WL (zw n)) :
    sliceBlock g w () *ᵥ (frobRegAlg R).unit = fun i => UV g (i,w) := by
  funext i
  change (sliceBlock g w () *ᵥ (frobRegAlg R).unit) i =
    ((g : Matrix (LL (zw n)) (Fin k × Unit) ℂ) *ᵥ fun p => (frobRegAlg R).unit p.1) (i,w)
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sliceBlock]
  let : Unique (WL []) := inferInstanceAs (Unique Unit)
  exact Finset.sum_congr rfl fun j _ =>
    (Fintype.sum_unique (f := fun u : WL [] => g (i,w) (j,u) * (frobRegAlg R).unit j)).symm

/-- Insertion of a map read at the unit through the cut of a single piece. -/
theorem chart_insert_step (x : Cs.X pieceSort) (n : ℕ)
    (g : Matrix (LL (zw n)) (LL []) ℂ) (n1 : WL (zw n) → WL [] → Fin k → ℂ) {e : Fin k → ℂ}
    (_he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hgl : ∀ z, g * wL [] z = wL (zw n) z * g)
    (h1 : datumPiecePass (PD (zw n)) x * (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      cp (V₀) (rightMulMat (frobRegAlg R) n1) * datumPiecePass (PD []) x *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)))
    (w' : WL (zw n)) :
    ∑ w, LC e (Pr x) * NL (fun i => UV g (i,w)) *
        passedSlice (frobRefPass R (V₀)) (passageBlock (LWD (zw n)) w' w) =
      LC e (Pr x) * ((R.carrierPass (V₀))ᴴ * ((1 : Matrix DW DW ℂ) ⊗ₖ
        leftMulR (frobRegAlg R) (n1 w' ())) * R.carrierPass (V₀)) := by
  have hL := passLeft_of_passMul (frobRegAlg R) _ (frobRefPass_productLaw R (V₀))
  have hU := frobRefPass_unit R (V₀)
  have hE := leftCut_comm_numRight M xfer roots conj keep positive d lxfer hpc R
    (pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x) (e := e)
  have hb := chart_insert_step_blocks M xfer roots conj keep positive d lxfer hpc R x n g n1 hgl h1 w'
  have hr := chart_insert_extend (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    (frobRefPass R (V₀)) hL hU (LC e (Pr x)) hE
    (fun w => sliceBlock g w ()) (passageBlock (LWD (zw n)) w') (n1 w' ()) hb
  simp only [chart_insert_mapUnit M xfer roots conj keep positive d lxfer hpc R n g] at hr
  exact hr

end SymPlGH.Paper.Section15Steps
