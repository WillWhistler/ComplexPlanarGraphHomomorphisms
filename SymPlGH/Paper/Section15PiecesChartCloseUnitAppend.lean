module

public import SymPlGH.Paper.Section15PiecesChartDomainAppend
public import SymPlGH.Paper.Section15PiecesChartStringUnitCol
public import SymPlGH.Paper.Section15PiecesChartFixedProj

/-!
# The unit column of a concatenated string

At a common cut the domain projections multiply by the balanced product.
The unprojected unit factors by the same product. The interchange law combines
the two factorizations for the projected unit.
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "sL" => chartSingleLift M xfer roots conj keep positive d hpc k

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "DP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Qd" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Za" => zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj)
  (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ka" => fun xs ys : List (Cs.X pieceSort) => Equiv.cast (congrArg (LL k) (Za xs ys))

open SymPlGH.Evaluation.Odd.Codes

set_option quotPrecheck false in
set_option hygiene false in
local notation "VC" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UN" => (frobRegAlg R).unit

set_option quotPrecheck false in
set_option hygiene false in
local notation "Raw" => fun (u : (Z₀).L → ℂ) (n : ℕ) => VC (zw n) (chartPure UN (Su u n))

set_option quotPrecheck false in
set_option hygiene false in
local notation "UnitCol" => fun (u : (Z₀).L → ℂ) (e : Fin k → ℂ) (n : ℕ) (p : Fin n → PA) =>
  VC (zw n) (DP e n p *ᵥ chartPure UN (Su u n))

private theorem chart_close_unit_cons {V W T : List Obj}
    (h : T = V ++ W) (h' : [Z₀] ++ T = ([Z₀] ++ V) ++ W)
    (F : Matrix (LL k [Z₀]) (LL k []) ℂ)
    (G : Matrix (LL k V) (LL k []) ℂ) (H : Matrix (LL k W) (LL k []) ℂ)
    (A : Matrix (LL k T) (LL k []) ℂ)
    (ha : A.submatrix (Equiv.cast (congrArg (LL k) h)).symm id = LP G H) :
    (LP F A).submatrix (Equiv.cast (congrArg (LL k) h')).symm id = LP (LP F G) H := by
  subst T
  change A = LP G H at ha
  rw [ha, liftWordProd_assoc]
  ext ⟨a,b,w⟩ ⟨j,⟨⟩⟩
  rfl

/-- The unprojected unit factors in the split coordinates, for any letter vector. -/
theorem chart_close_unit_raw_append (u : (Z₀).L → ℂ) (xs ys : List (Cs.X pieceSort)) :
    ((Raw) u (xs ++ ys).length).submatrix ((Ka) xs ys).symm id =
      LP ((Raw) u xs.length) ((Raw) u ys.length) := by
  induction xs with
  | nil =>
    change (Raw) u ys.length = LP (VC [] (chartPure UN (Su u 0))) ((Raw) u ys.length)
    rw [chart_regular_unit_col_nil, liftWordProd_nil_left]
  | cons x xs ih =>
    change ((Raw) u ((xs ++ ys).length + 1)).submatrix ((Ka) (x :: xs) ys).symm id =
      LP ((Raw) u (xs.length + 1)) ((Raw) u ys.length)
    dsimp only
    rw [chart_string_unit_col_succ M xfer roots conj keep positive d lxfer hpc R u (xs ++ ys).length,
      chart_string_unit_col_succ M xfer roots conj keep positive d lxfer hpc R u xs.length]
    exact chart_close_unit_cons M xfer roots conj keep positive d lxfer hpc R
      (Za xs ys) (Za (x :: xs) ys) _ _ _ _ ih

include hper in
/-- The projection acts on the unit column by postcomposition. -/
theorem chart_close_unit_factor (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (u : (Z₀).L → ℂ) (n : ℕ) (p : Fin n → PA) :
    (UnitCol) u e n p = DP e n p * (Raw) u n := by
  let E : SignedCoordsAt.LiftCut M xfer roots conj keep positive d lxfer hpc R :=
    ⟨e, hc, chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC⟩
  have hp := stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC n p
  exact chart_vecCol_mulVec M xfer roots conj keep positive d lxfer hpc R
    (SignedCoordsAt.isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hp).1 _

include hper in
/-- On the empty word the projected unit column is the cut identity. -/
theorem chart_close_unit_nil (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (u : (Z₀).L → ℂ) (p : Fin 0 → PA) :
    (UnitCol) u e 0 p = WL [] e := by
  rw [chart_close_unit_factor M xfer roots conj keep positive d lxfer hpc hper R O hc hC u 0 p]
  change WL [] e * VC [] (chartPure UN (Su u 0)) = WL [] e
  rw [chart_regular_unit_col_nil, Matrix.mul_one]

include hper in
/-- On one letter the projected column uses just the selected pair projection. -/
theorem chart_close_unit_single (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (u : (Z₀).L → ℂ) (i j : Cs.X centreSortJ) :
    (UnitCol) u e 1 (fun _ => (i,j)) =
      (Qd e i j).submatrix (sL Z₀) (sL Z₀) *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ singleCol M xfer roots conj keep positive d hpc Z₀ u) := by
  rw [chart_close_unit_factor M xfer roots conj keep positive d lxfer hpc hper R O hc hC,
    chart_string_domain_single M xfer roots conj keep positive d lxfer hpc R O hc hC i j]
  exact congrArg (fun A : Matrix (LL k [Z₀]) (LL k []) ℂ => (Qd e i j).submatrix (sL Z₀) (sL Z₀) * A)
    (chart_regular_unit_col_eq M xfer roots conj keep positive d lxfer hpc R u)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZUnit" => unitBundle M xfer roots conj keep positive d hpc

variable {fl : Matrix (Z₀).L (ZUnit).L ℂ}
    (hfl : IsLiftOf (ZUnit).base (Z₀).base (pairsUnit₀ d true (Z₀).X.incl) fl)

set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl y ()

include hper hfl in
/-- The projected unit of a concatenation is the product of the two projected
units at the same cut, in the split coordinates. -/
theorem chart_close_unit_append (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (xs ys : List (Cs.X pieceSort))
    (p : Fin xs.length → PA) (p' : Fin ys.length → PA) :
    ((UnitCol) (uF) e (xs ++ ys).length (chartAppendPairs xs ys p p')).submatrix ((Ka) xs ys).symm id =
      LP ((UnitCol) (uF) e xs.length p) ((UnitCol) (uF) e ys.length p') := by
  let E : SignedCoordsAt.LiftCut M xfer roots conj keep positive d lxfer hpc R :=
    ⟨e, hc, chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC⟩
  have hp := stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC ys.length p'
  have hgl := (SignedCoordsAt.isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hp).1
  have hur := (chart_string_unit_col_lift M xfer roots conj keep positive d lxfer hpc hper R hfl xs.length).2.2.1
  have hfac := chart_close_unit_factor M xfer roots conj keep positive d lxfer hpc hper R O hc hC (uF)
  rw [hfac, hfac, hfac, ← Matrix.submatrix_mul_equiv _ _ _ ((Ka) xs ys).symm,
    chart_domain_append M xfer roots conj keep positive d lxfer hpc hper R O hc hC xs ys p p',
    chart_close_unit_raw_append M xfer roots conj keep positive d lxfer hpc R (uF) xs ys]
  exact (liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R
    _ _ _ _ hur hgl).symm

include hper hfl in
/-- The same product formula in the coordinates of the concatenated word. -/
theorem chart_close_unit_append_cast (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (xs ys : List (Cs.X pieceSort))
    (p : Fin xs.length → PA) (p' : Fin ys.length → PA) :
    (UnitCol) (uF) e (xs ++ ys).length (chartAppendPairs xs ys p p') =
      (LP ((UnitCol) (uF) e xs.length p) ((UnitCol) (uF) e ys.length p')).submatrix ((Ka) xs ys) id := by
  rw [← chart_close_unit_append M xfer roots conj keep positive d lxfer hpc hper R hfl O hc hC xs ys p p',
    Matrix.submatrix_submatrix, Equiv.symm_comp_self, Function.id_comp, Matrix.submatrix_id_id]

end SymPlGH.Paper.Section15Steps
