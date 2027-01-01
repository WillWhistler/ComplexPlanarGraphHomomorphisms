module

public import SymPlGH.Paper.Section15PiecesChartCloseProduct
public import SymPlGH.Paper.Section15PiecesChartSignedPointParity

/-!
# Support of the signed column on the two parts of a string

Splitting a column at the prefix boundary puts it in the product of the
two signed domains. The unit is even, so only pairs of equal parity occur.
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

private theorem close_column_fixed {I J : Type} [Fintype I] [Fintype J]
    (P : Matrix I I ℂ) (Z : Matrix I J ℂ) (h : P * Z = Z) :
    P *ᵥ stringColOf Z = stringColOf Z := by
  have hv : stringColOf Z = Z *ᵥ fun _ => 1 := by
    ext i
    simp [stringColOf, Matrix.mulVec, dotProduct]
  rw [hv, Matrix.mulVec_mulVec, h]

private theorem close_column_zero_odd {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (p : I → ZMod 2) (Z : Matrix I J ℂ) (h : Z = parityOpS p * Z)
    (i : I) (hi : p i = 1) : stringColOf Z i = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have hz := congrFun (congrFun h i) j
  simp only [parityOpS, Matrix.diagonal_mul, hi, ZMod.val_one, pow_one, neg_one_mul] at hz
  have hs : (2 : ℂ) * Z i j = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hz
  exact (mul_eq_zero.mp hs).resolve_left (by norm_num)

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
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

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
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

/-- The signed projection of a domain commutes with parity, also in carried coordinates. -/
theorem chart_close_even (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (ω : CutSignedCoords (Kc e))
    (n : ℕ) (p : Fin n → PA) :
    ω.ω (zw n) (zw n) (DP e n p) * parityOpS (ω.par (zw n)) =
      parityOpS (ω.par (zw n)) * ω.ω (zw n) (zw n) (DP e n p) :=
  ω.even _ (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC n p)

private theorem close_support_cast {e f : Fin k → ℂ}
    (τ : CalcReading (Kc e) (Kc f)) (ω : CutSignedCoords (Kc e))
    {U V T : List Obj} (h : T = U ++ V)
    {A : Matrix (LL k T) (LL k T) ℂ}
    {F : Matrix (LL k U) (LL k U) ℂ} {G : Matrix (LL k V) (LL k V) ℂ}
    (ha : A.submatrix (Equiv.cast (congrArg (LL k) h)).symm
      (Equiv.cast (congrArg (LL k) h)).symm = LP F (τ.τ V V G))
    (hA : A ∈ (Kc e).maps T T) (hF : F ∈ (Kc e).maps U U) (hG : G ∈ (Kc f).maps V V)
    (z : Matrix (LL k T) (LL k []) ℂ) (hz : z ∈ (Kc e).maps [] T) (hfz : A * z = z) :
    let split := (Equiv.cast (congrArg ω.S h)).trans (ω.split U V)
    let v := stringColOf (ω.ω [] T z)
    let P := ω.ω U U F
    let Q := (ω.carried τ).ω V V G
    (P ⊗ₖ Q).submatrix split split *ᵥ v = v ∧
      ∀ t, ω.par U (split t).1 ≠ (ω.carried τ).par V (split t).2 → v t = 0 := by
  subst T
  change A = LP F (τ.τ V V G) at ha
  have hp : ω.ω (U ++ V) (U ++ V) A =
      (ω.ω U U F ⊗ₖ ω.ω V V (τ.τ V V G)).submatrix (ω.split U V) (ω.split U V) := by
    rw [ha]
    exact ω.prod (X := U) (X' := U) (Y := V) (Y' := V) _ _ hF (τ.maps _ hG)
  refine ⟨?_, fun t ht => ?_⟩
  · have hc := ω.comp _ _ hz hA
    rw [hfz, hp] at hc
    exact close_column_fixed _ _ hc.symm
  · have hn : parityOpS (ω.par []) = 1 :=
      chart_signed_nil_even (ω.par []) (ω.split [] []) (ω.par_split [] [])
    have he := ω.even _ hz
    rw [hn, Matrix.mul_one] at he
    refine close_column_zero_odd _ _ he t ?_
    rw [ω.par_split U V]
    exact (show ∀ a b : ZMod 2, a ≠ b → a + b = 1 by decide) _ _ ht

set_option quotPrecheck false in
set_option hygiene false in
local notation "W₁" => zw xs.length
set_option quotPrecheck false in
set_option hygiene false in
local notation "V₁" => zw ys.length
set_option quotPrecheck false in
set_option hygiene false in
local notation "T₁" => zw (xs ++ ys).length

/-- A fixed column for the full domain lies in the product of the two domains
and vanishes on pairs of opposite parity. -/
theorem chart_close_support (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (τ : CalcReading (Kc e) (Kc f)) (ω : CutSignedCoords (Kc e)) (xs ys : List (Cs.X pieceSort))
    (p : Fin xs.length → PA) (p' : Fin ys.length → PA) (pT : Fin (xs ++ ys).length → PA)
    (happ : (DP e (xs ++ ys).length pT).submatrix ((Ka) xs ys).symm ((Ka) xs ys).symm =
      LP (DP e xs.length p) (τ.τ V₁ V₁ (DP f ys.length p')))
    (z : Matrix (LL k T₁) (LL k []) ℂ) (hz : z ∈ (Kc e).maps [] T₁)
    (hfz : DP e (xs ++ ys).length pT * z = z) :
    let split := (Equiv.cast (congrArg ω.S (Za xs ys))).trans (ω.split W₁ V₁)
    let v := stringColOf (ω.ω [] T₁ z)
    let P := ω.ω W₁ W₁ (DP e xs.length p)
    let Q := (ω.carried τ).ω V₁ V₁ (DP f ys.length p')
    (P ⊗ₖ Q).submatrix split split *ᵥ v = v ∧
      ∀ t, ω.par W₁ (split t).1 ≠ (ω.carried τ).par V₁ (split t).2 → v t = 0 :=
  close_support_cast M xfer roots conj keep positive d lxfer hpc hper R τ ω (Za xs ys) happ
    (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC _ pT)
    (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC _ p)
    (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hf hF _ p')
    z hz hfz

end SymPlGH.Paper.Section15Steps
