module

public import SymPlGH.Paper.Section15PiecesChartDomainAppendRead
public import SymPlGH.Paper.Section15PiecesCalcAdjoint

/-!
# Contracting a domain column against the first unit

A column fixed by the product of a projection and a transported map is
fixed by the first projection alone, hence also by the transported map
on the second factor. This allows the contraction to use a map of the
cut calculus on the second factor.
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "VC" => vecCol M xfer roots conj keep positive d lxfer hpc R

local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

private theorem chart_close_product_cast (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) {U V T : List Obj} (h : T = U ++ V)
    (A : Matrix (LL k T) (LL k T) ℂ)
    (F : Matrix (LL k U) (LL k U) ℂ) (G : Matrix (LL k V) (LL k V) ℂ)
    (ha : A.submatrix (Equiv.cast (congrArg (LL k) h)).symm
      (Equiv.cast (congrArg (LL k) h)).symm = LP F G)
    (hF : F ∈ (Kc e).maps U U) (hG : G ∈ (Kc e).maps V V) (hi : F * F = F)
    (u : Matrix (LL k U) (LL k []) ℂ) (hu : u ∈ (Kc e).maps [] U)
    (z : Matrix (LL k T) (LL k []) ℂ) (hz : z ∈ (Kc e).maps [] T) (hfz : A * z = z) :
    let t : Matrix (LL k V) (LL k []) ℂ := LP uᴴ (1 : Matrix (LL k V) (LL k V) ℂ) *
      z.submatrix (Equiv.cast (congrArg (LL k) h)).symm id
    t ∈ (Kc e).maps [] V ∧ G * t = t := by
  subst T
  change A = LP F G at ha
  rw [ha] at hfz
  let E : SignedCoordsAt.LiftCut M xfer roots conj keep positive d lxfer hpc R :=
    ⟨e, hc, chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC⟩
  have hu' := cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.2 hu
  have hur := (SignedCoordsAt.isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hu').2
  have hfr := (SignedCoordsAt.isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hF).2
  have hgl := (SignedCoordsAt.isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hG).1
  have hfirst : LP F (1 : Matrix (LL k V) (LL k V) ℂ) * z = z := by
    have hmul := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R
      F F (1 : Matrix (LL k V) (LL k V) ℂ) G hfr (fun _ => by rw [Matrix.one_mul, Matrix.mul_one])
    rw [hi, Matrix.one_mul] at hmul
    have hh := congrArg (fun B => B * z) hmul
    rw [Matrix.mul_assoc, hfz] at hh
    exact hh.symm
  have hsecond : LP (1 : Matrix (LL k U) (LL k U) ℂ) G * z = z := by
    have hmul := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R
      (1 : Matrix (LL k U) (LL k U) ℂ) F G (1 : Matrix (LL k V) (LL k V) ℂ) hfr hgl
    rw [Matrix.one_mul, Matrix.mul_one] at hmul
    rw [hmul, Matrix.mul_assoc, hfirst] at hfz
    exact hfz
  have ht : LP uᴴ G * z = LP uᴴ (1 : Matrix (LL k V) (LL k V) ℂ) * z := by
    rw [liftWordProd_split, Matrix.mul_assoc, hsecond]
  change let t : Matrix (LL k V) (LL k []) ℂ := LP uᴴ (1 : Matrix (LL k V) (LL k V) ℂ) * z
         t ∈ (Kc e).maps [] V ∧ G * t = t
  dsimp only
  constructor
  · rw [← ht]
    have hm := cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.1
      (chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC) hu' hG
    exact cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hz hm
  · have hmul := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R
      (1 : Matrix (LL k []) (LL k []) ℂ) uᴴ G (1 : Matrix (LL k V) (LL k V) ℂ) hur hgl
    rw [Matrix.one_mul, Matrix.mul_one, liftWordProd_nil_left] at hmul
    rw [← Matrix.mul_assoc, ← hmul, ht]

private theorem chart_close_pair_cast {U V T : List Obj} (h : T = U ++ V)
    (u : Matrix (LL k U) (LL k []) ℂ) (v : Matrix (LL k V) (LL k []) ℂ)
    (z : Matrix (LL k T) (LL k []) ℂ) :
    let t : Matrix (LL k V) (LL k []) ℂ := LP uᴴ (1 : Matrix (LL k V) (LL k V) ℂ) *
      z.submatrix (Equiv.cast (congrArg (LL k) h)).symm id
    ((LP u v).submatrix (Equiv.cast (congrArg (LL k) h)) id)ᴴ * z = vᴴ * t := by
  subst T
  change let t : Matrix (LL k V) (LL k []) ℂ := LP uᴴ (1 : Matrix (LL k V) (LL k V) ℂ) * z
         (LP u v)ᴴ * z = vᴴ * t
  dsimp only
  rw [liftWordProd_split, liftWordProd_nil_left, Matrix.conjTranspose_mul,
    liftWordProd_one_right_conjTranspose, Matrix.mul_assoc]

set_option quotPrecheck false in
set_option hygiene false in
local notation "W₁" => zw xs.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₁" => zw ys.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "T₁" => zw (xs ++ ys).length

/-- The column obtained by closing the first unit belongs to the calculus at
the initial cut and is fixed by the transported domain of the remaining string. -/
theorem chart_close_product_mem (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (τ : CalcReading (Kc e) (Kc f)) (xs ys : List (Cs.X pieceSort))
    (p : Fin xs.length → PA) (p' : Fin ys.length → PA) (pT : Fin (xs ++ ys).length → PA)
    (happ : (DP e (xs ++ ys).length pT).submatrix ((Ka) xs ys).symm ((Ka) xs ys).symm =
      LP (DP e xs.length p) (τ.τ V₁ V₁ (DP f ys.length p')))
    (one₁ : LL k W₁ → ℂ)
    (hP : DP e xs.length p * DP e xs.length p = DP e xs.length p)
    (hcol : VC W₁ one₁ ∈ (Kc e).maps [] W₁)
    (z : Matrix (LL k T₁) (LL k []) ℂ) (hz : z ∈ (Kc e).maps [] T₁)
    (hfz : DP e (xs ++ ys).length pT * z = z) :
    let t : Matrix (LL k V₁) (LL k []) ℂ := LP (VC W₁ one₁)ᴴ (1 : Matrix (LL k V₁) (LL k V₁) ℂ) * z.submatrix ((Ka) xs ys).symm id
    t ∈ (Kc e).maps [] V₁ ∧ τ.τ V₁ V₁ (DP f ys.length p') * t = t :=
  chart_close_product_cast M xfer roots conj keep positive d lxfer hpc hper R O hc hC (Za xs ys)
    _ _ _ happ
    (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC xs.length p)
    (τ.maps _ (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hf hF
      ys.length p')) hP _ hcol z hz hfz

/-- Pairing with a product column is pairing with the remaining column after closure. -/
theorem chart_close_product_pair (xs ys : List (Cs.X pieceSort)) (one₁ : LL k W₁ → ℂ)
    (v : Matrix (LL k V₁) (LL k []) ℂ) (z : Matrix (LL k T₁) (LL k []) ℂ) :
    let t : Matrix (LL k V₁) (LL k []) ℂ := LP (VC W₁ one₁)ᴴ (1 : Matrix (LL k V₁) (LL k V₁) ℂ) *
      z.submatrix ((Ka) xs ys).symm id
    ((LP (VC W₁ one₁) v).submatrix ((Ka) xs ys) id)ᴴ * z = vᴴ * t :=
  chart_close_pair_cast M xfer roots conj keep positive d lxfer hpc R (Za xs ys) _ v z

end SymPlGH.Paper.Section15Steps
