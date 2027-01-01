module
public import SymPlGH.Paper.Section15PiecesT3_1572OmegaGap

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


/-- One left column evaluated against an arbitrary coefficient. -/
theorem chart_append_column (U : List (LiftObj M xfer roots conj keep positive d hpc)) (v : LL k U → ℂ)
    (z : Fin k → ℂ) (p : LL k U) :
    ∑ b, (vc U v) p (b, ()) * z b = (Lf U z *ᵥ v) p := by
  have hcol (N : Matrix (Fin k) (Fin k) ℂ) :
      ((N ⊗ₖ (1 : Matrix (WL U) (WL U) ℂ)) *ᵥ v) p =
        ∑ i, N p.1 i * v (i, p.2) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold vecCol wordLeft
  simp only [Matrix.of_apply, hcol]
  rw [leftMulR_eq_sum_single M xfer roots conj keep positive d lxfer hpc R z]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

/-- Each tail coordinate acts on the first vector by the left action
of the corresponding coefficient of the second vector. -/
theorem chart_append_vector (A B : List (Cs.X pieceSort)) (v : LL k (zw A.length) → ℂ)
    (X : Matrix (LL k (zw B.length)) (LL k []) ℂ)
    (i : Fin k) (a : WL (zw A.length)) (b : WL (zw B.length)) :
    MU ((LWP (vc (zw A.length) v) X).submatrix ((Zc) A B) id)
      (i, (σw A B).symm (a,b)) =
    (Lf (zw A.length) (fun j => MU X (j,b)) *ᵥ v) (i,a) := by
  let w := (σw A B).symm (a,b)
  change MU (LWP (vc (zw A.length) v) X) ((Zc) A B (i,w)) = _
  rw [show (Zc) A B (i,w) = (i, cast (congrArg (fun U => WL U) (zw_append M xfer roots conj keep positive d lxfer hpc A B)) w)
        from liftL_cast_apply M xfer roots conj keep positive d hpc (zw_append M xfer roots conj keep positive d lxfer hpc A B) i w,
    arcProduct_unitVec_lwp_apply, arcProduct_wordAppend_cast,
    show σw A B w = (a,b) from Equiv.apply_symm_apply _ _]
  exact chart_append_column M xfer roots conj keep positive d lxfer hpc R _ v (fun j => MU X (j,b)) (i,a)

end SymPlGH.Paper.Section15Steps

