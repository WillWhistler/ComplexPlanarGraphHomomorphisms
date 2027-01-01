module

public import SymPlGH.Paper.Section15PiecesChartColumnForm
public import SymPlGH.Paper.Section15PiecesChartDomainAppend
public import SymPlGH.Paper.Section15PiecesLiftDualsCut

/-!
# The signed coordinates of the left contraction

On a column in the calculus, the identity on the remaining word may be
replaced by the cut identity. Its signed reading is the ordinary identity.
Splitting the two words then gives contraction with the conjugate of
the first column.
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

private theorem chart_close_split_columns
    {I A B C : Type} [Fintype I] [Fintype A] [Fintype B] [DecidableEq B] [Fintype C]
    (hI : Fintype.card I = 1) (s : B ≃ I × B) (hs : ∀ j, (s j).2 = j)
    (r : C ≃ A × B) (u : Matrix A I ℂ) (z : Matrix C I ℂ) :
    stringColOf (((uᴴ ⊗ₖ (1 : Matrix B B ℂ)).submatrix s r) * z) =
      fun j => ∑ i, star (stringColOf u i) * stringColOf z (r.symm (i,j)) := by
  let : Unique I := Fintype.card_eq_one_iff_nonempty_unique.mp hI |>.some
  funext j
  simp only [stringColOf, Fintype.sum_unique, Matrix.mul_apply]
  rw [← r.symm.sum_comp, Fintype.sum_prod_type]
  simp [Matrix.kroneckerMap_apply, hs, Subsingleton.elim (s j).1 default, Matrix.one_apply]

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
local notation "WL" => wordLeft M xfer roots conj keep positive d lxfer hpc R

private theorem chart_close_contraction_cast (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (ω : CutSignedCoords (Kc e)) (τ : CalcReading (Kc e) (Kc f))
    {U V T : List Obj} (h : T = U ++ V)
    (hL : ∀ j : ω.S V, (ω.split [] V j).2 = j)
    (u : Matrix (LL k U) (LL k []) ℂ)
    (z : Matrix (LL k T) (LL k []) ℂ) (n : Matrix (LL k V) (LL k []) ℂ)
    (hu : u ∈ (Kc e).maps [] U) (hz : z ∈ (Kc e).maps [] T)
    (hτn : τ.τ [] V n = LP uᴴ (1 : Matrix (LL k V) (LL k V) ℂ) *
      z.submatrix (Equiv.cast (congrArg (LL k) h)).symm id) :
    stringColOf ((ω.carried τ).ω [] V n) =
      fun j => ∑ i, star (stringColOf (ω.ω [] U u) i) * stringColOf (ω.ω [] T z)
        (((Equiv.cast (congrArg ω.S h)).trans (ω.split U V)).symm (i,j)) := by
  subst T
  change τ.τ [] V n = LP uᴴ (1 : Matrix (LL k V) (LL k V) ℂ) * z at hτn
  have hcW := chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC
  have hu' := cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.2 hu
  have hi := cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e V
  have hm := cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R
    hc.2.1 hc.1 hcW hu' hi
  have he : τ.τ [] V n = LP uᴴ ((Kc e).idm V) * z := by
    change τ.τ [] V n = LP uᴴ (WL V e) * z
    rw [liftWordProd_wordLeft_right M xfer roots conj keep positive d lxfer hpc R hcW,
      Matrix.mul_assoc, cutLiftCalc_cut_mul M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hz]
    exact hτn
  have hread : ω.ω [] V (τ.τ [] V n) =
      (((ω.ω [] U u)ᴴ ⊗ₖ (1 : Matrix (ω.S V) (ω.S V) ℂ)).submatrix (ω.split [] V) (ω.split U V)) *
        ω.ω [] (U ++ V) z := by
    rw [he]
    refine (ω.comp z _ hz hm).trans ?_
    rw [ω.prod _ _ hu' hi, ω.adj _ hu, ω.id]
  rw [carried_omega, hread]
  exact chart_close_split_columns (chart_signed_nil_card M xfer roots conj keep positive d lxfer hpc hper R ω)
    (ω.split [] V) hL (ω.split U V) (ω.ω [] U u) (ω.ω [] (U ++ V) z)

set_option quotPrecheck false in
set_option hygiene false in
local notation "W₁" => zw xs.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₁" => zw ys.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "T₁" => zw (xs ++ ys).length

/-- Closing a product column against the first unit contracts the first
signed coordinate of the split word by the adjoint of that unit. -/
theorem chart_close_contraction (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (ω : CutSignedCoords (Kc e)) (τ : CalcReading (Kc e) (Kc f))
    (xs ys : List (Cs.X pieceSort)) (hL : ∀ j : ω.S V₁, (ω.split [] V₁ j).2 = j)
    (u : Matrix (LL k W₁) (LL k []) ℂ)
    (z : Matrix (LL k T₁) (LL k []) ℂ) (n : Matrix (LL k V₁) (LL k []) ℂ)
    (hu : u ∈ (Kc e).maps [] W₁) (hz : z ∈ (Kc e).maps [] T₁)
    (hτn : τ.τ [] V₁ n = LP uᴴ (1 : Matrix (LL k V₁) (LL k V₁) ℂ) *
      z.submatrix ((Ka) xs ys).symm id) :
    stringColOf ((ω.carried τ).ω [] V₁ n) =
      fun j => ∑ i, star (stringColOf (ω.ω [] W₁ u) i) * stringColOf (ω.ω [] T₁ z)
        (((Equiv.cast (congrArg ω.S (Za xs ys))).trans (ω.split W₁ V₁)).symm (i,j)) :=
  chart_close_contraction_cast M xfer roots conj keep positive d lxfer hpc hper R O hc hC
    ω τ (Za xs ys) hL u z n hu hz hτn

end SymPlGH.Paper.Section15Steps
