module

public import SymPlGH.Paper.Section15PiecesChartCloseUnitRelation
public import SymPlGH.Paper.Section15PiecesChartDomainTransportCore
public import SymPlGH.Paper.Section15Lemma1575KoszulGlue

/-!
# The signed unit of a concatenated string

The projected unit at the final cut reads back as the projected unit at
the initial cut. Its balanced product with the first unit therefore gives
the tensor of the two signed columns in the split coordinates.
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

/-- Summation over all columns factors through any splitting of the column indices. -/
theorem chart_stringColOf_kron {A B C I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (r : C ≃ A × B) (t : K ≃ I × J) (U : Matrix A I ℂ) (V : Matrix B J ℂ) :
    stringColOf ((U ⊗ₖ V).submatrix r t) = tensV r (stringColOf U) (stringColOf V) := by
  funext x
  simp only [stringColOf, tensV, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [← t.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Equiv.apply_symm_apply, Finset.mul_sum]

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
local notation "UnitCol" => fun (u : (Z₀).L → ℂ) (e : Fin k → ℂ) (n : ℕ) (p : Fin n → PA) =>
  VC (zw n) (DP e n p *ᵥ chartPure UN (Su u n))



set_option quotPrecheck false in
set_option hygiene false in
local notation "ZUnit" => unitBundle M xfer roots conj keep positive d hpc

variable {fl : Matrix (Z₀).L (ZUnit).L ℂ}
    (hfl : IsLiftOf (ZUnit).base (Z₀).base (pairsUnit₀ d true (Z₀).X.incl) fl)

set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl y ()

local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R
local notation "WC" => WordChain M xfer roots conj keep positive d lxfer hpc R
local notation "InvT" => InvTransport M xfer roots conj keep positive d lxfer hpc hper R
local notation "InvW" => InvTransportW M xfer roots conj keep positive d lxfer hpc hper R

include hfl in
/-- Membership of a projected unit column at a central cut in the numbered centre. -/
theorem chart_string_unit_col_mem_central (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (n : ℕ) (p : Fin n → PA) :
    (UnitCol) (uF) e n p ∈ (Kc e).maps [] (zw n) :=
  chart_string_unit_col_mem M xfer roots conj keep positive d lxfer hpc hper R hfl hc.1 n p
    (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC n p)

include hfl in
/-- The inverse reading transports a projected unit with its pair labels unchanged. -/
theorem chart_unit_transport (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (τ : CalcReading (Kc e) (Kc f)) (xs : List (Cs.X pieceSort)) (hch : WC O xs e f)
    (hinv : InvT xs e f τ.τ) (hiw : InvW xs e f τ.τ) (n : ℕ) (p : Fin n → PA) :
    τ.τ [] (zw n) ((UnitCol) (uF) f n p) = (UnitCol) (uF) e n p :=
  chart_transport_eq_of_rule M xfer roots conj keep positive d lxfer hpc hper R O hc τ xs hch hinv hiw
    (chart_string_unit_col_mem_central M xfer roots conj keep positive d lxfer hpc hper R hfl O hc hC n p)
    (chart_string_unit_col_mem_central M xfer roots conj keep positive d lxfer hpc hper R hfl O hf hF n p)
    (chart_transport_rel_of_one M xfer roots conj keep positive d lxfer hpc hper R O
      (U := []) (V := zw n) (fun a => (UnitCol) (uF) a n p)
      (fun {_} ha hA => chart_string_unit_col_mem_central M xfer roots conj keep positive d lxfer hpc hper R
        hfl O ha hA n p)
      (fun x {_ _} ha hA hb hB hr => chart_close_unit_relation_word M xfer roots conj keep positive d lxfer
        hpc hper R hfl O x ha hA hb hB hr n p) xs hc hC hch)

/-- In signed coordinates a balanced product of columns becomes an ordinary tensor. -/
theorem chart_signed_prod_col {e : Fin k → ℂ} (ω : CutSignedCoords (Kc e))
    {U V T : List Obj} (h : T = U ++ V)
    (u : Matrix (LL k U) (LL k []) ℂ) (v : Matrix (LL k V) (LL k []) ℂ)
    (hu : u ∈ (Kc e).maps [] U) (hv : v ∈ (Kc e).maps [] V) :
    stringColOf (ω.ω [] T ((LP u v).submatrix (Equiv.cast (congrArg (LL k) h)) id)) =
      tensV ((Equiv.cast (congrArg ω.S h)).trans (ω.split U V))
        (stringColOf (ω.ω [] U u)) (stringColOf (ω.ω [] V v)) := by
  subst T
  change stringColOf (ω.ω [] (U ++ V) (LP u v)) =
    tensV (ω.split U V) (stringColOf (ω.ω [] U u)) (stringColOf (ω.ω [] V v))
  exact (congrArg stringColOf (ω.prod u v hu hv)).trans
    (chart_stringColOf_kron (ω.split U V) (ω.split [] []) (ω.ω [] U u) (ω.ω [] V v))

include hfl in
/-- The signed unit of an appended word factors into the first and carried units. -/
theorem chart_signed_append_unit (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (ω : CutSignedCoords (Kc e)) (τ : CalcReading (Kc e) (Kc f))
    (xs ys : List (Cs.X pieceSort)) (hch : WC O xs e f)
    (hinv : InvT xs e f τ.τ) (hiw : InvW xs e f τ.τ)
    (p : Fin xs.length → PA) (p' : Fin ys.length → PA) :
    stringColOf (ω.ω [] (zw (xs ++ ys).length)
      ((UnitCol) (uF) e (xs ++ ys).length (chartAppendPairs xs ys p p'))) =
    tensV ((Equiv.cast (congrArg ω.S (Za xs ys))).trans (ω.split (zw xs.length) (zw ys.length)))
      (stringColOf (ω.ω [] (zw xs.length) ((UnitCol) (uF) e xs.length p)))
      (stringColOf ((ω.carried τ).ω [] (zw ys.length) ((UnitCol) (uF) f ys.length p'))) := by
  rw [chart_close_unit_append_cast M xfer roots conj keep positive d lxfer hpc hper R hfl O hc hC xs ys p p',
    carried_omega, chart_unit_transport M xfer roots conj keep positive d lxfer hpc hper R
      hfl O hc hC hf hF τ xs hch hinv hiw ys.length p']
  exact chart_signed_prod_col M xfer roots conj keep positive d lxfer hpc hper R ω (Za xs ys) _ _
    (chart_string_unit_col_mem_central M xfer roots conj keep positive d lxfer hpc hper R hfl O hc hC xs.length p)
    (chart_string_unit_col_mem_central M xfer roots conj keep positive d lxfer hpc hper R hfl O hc hC ys.length p')

end SymPlGH.Paper.Section15Steps
