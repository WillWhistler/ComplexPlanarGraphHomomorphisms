module
public import SymPlGH.Paper.Section15PiecesChartAppendVector
public import SymPlGH.Paper.Section15PiecesChartAppendSplit
public import SymPlGH.Paper.Section15PiecesChartAppendLeft

public import SymPlGH.Paper.Section15PiecesT3_1572InsProduct
public import SymPlGH.Paper.Section15PiecesT3_1572ArcProduct
public import SymPlGH.Paper.Section15PiecesChartLeft

/-!
# Lemma 15.76. Replacing the chart unit under an appended vector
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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc


variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SC" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => letterChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UC" => stringChartU M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PBw" => passBlockDW M xfer roots conj keep positive d hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "σw" => wsplit M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "W3" => wsplit3 M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "SP" => stringNumPass M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc u

set_option quotPrecheck false in
set_option hygiene false in
local notation "TV" => tailUnitVec M xfer roots conj keep positive d hpc u

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lk " n:max z:max => leftMulR (frobRegAlg R) z ⊗ₖ
  (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)

variable {u : (Z₀).L → ℂ}
  (hu : ∀ (y y'' : strType q [false, true]) (l'' : (Z₀).L),
    ∑ l, u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') =
      if y = y'' then u l'' else 0)

variable (hB : ∑ l, u l • B₀ l = 1)


set_option quotPrecheck false in
set_option hygiene false in
local notation "CH" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "MU" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "vc" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Zc" => fun (A B : List (Cs.X pieceSort)) => Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc A B))


/-- The cut chart read with the piece projector on the left. -/
private theorem chart_append_form (e : Fin k → ℂ) (A : List (Cs.X pieceSort))
    (v : LL k (zw A.length) → ℂ) :
    CH e A v = ((Lk A.length e) * PS A) * UC A.length v := by
  rw [chart_eq_cut_uncut_pieces, Matrix.mul_assoc, Matrix.mul_assoc,
    chart_uncut_piece_comm]

include hu hB in
/-- On adjoining a second vector, evaluate its coefficients by the
left action, with the unit on its remaining wires. -/
theorem chart_append_expand (e : Fin k → ℂ) (A B : List (Cs.X pieceSort))
    (v : LL k (zw A.length) → ℂ) (X : Matrix (LL k (zw B.length)) (LL k []) ℂ) :
    CH e (A ++ B) (MU ((LWP (vc (zw A.length) v) X).submatrix ((Zc) A B) id)) =
      ∑ b, CH e (A ++ B) (TV A B (Lf (zw A.length) (fun j => MU X (j,b)) *ᵥ v)) *
        passedSlice (SP (A ++ B).length)
          (∑ a, Su A.length a • Sl (A ++ B).length ((σw A B).symm (a,b))) := by
  rw [chart_append_form,
    chart_append_split M xfer roots conj keep positive d lxfer hpc R hu hB A B _
      (fun b => Lf (zw A.length) (fun j => MU X (j,b)) *ᵥ v)
      (chart_append_vector M xfer roots conj keep positive d lxfer hpc R A B v X), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [chart_append_form, ← Matrix.mul_assoc]

include hu hB in
/-- Equality in the cut chart remains true after adjoining any map
out of the unit. Only centrality of the cut is required. -/
theorem chart_append_congr {e : Fin k → ℂ} (he : RegAlgCentral (frobRegAlg R) e)
    (A B : List (Cs.X pieceSort)) {v v' : LL k (zw A.length) → ℂ}
    (h : CH e A v = CH e A v') (X : Matrix (LL k (zw B.length)) (LL k []) ℂ) :
    CH e (A ++ B) (MU ((LWP (vc (zw A.length) v) X).submatrix ((Zc) A B) id)) =
    CH e (A ++ B) (MU ((LWP (vc (zw A.length) v') X).submatrix ((Zc) A B) id)) := by
  rw [chart_append_expand M xfer roots conj keep positive d lxfer hpc R hu hB, chart_append_expand M xfer roots conj keep positive d lxfer hpc R hu hB]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pieceStringChart_tailUnit M xfer roots conj keep positive d lxfer hpc R hu hB, pieceStringChart_tailUnit M xfer roots conj keep positive d lxfer hpc R hu hB,
    chart_append_left M xfer roots conj keep positive d lxfer hpc R A he, chart_append_left M xfer roots conj keep positive d lxfer hpc R A he, h]

end SymPlGH.Paper.Section15Steps

