module

public import SymPlGH.Paper.Section15PiecesChartColumnForm
public import SymPlGH.Paper.Section15PiecesChartDomainAppend
public import SymPlGH.Paper.Section15PiecesLiftDualsCut
public import SymPlGH.Paper.Section15PiecesChartCloseContraction

/-!
# The signed coordinates of the right contraction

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

private theorem split_columns_right
    {I A A' B C : Type} [Fintype I] [Fintype A] [DecidableEq A] [Fintype A'] [Fintype B] [Fintype C]
    (hI : Fintype.card I = 1) (s : A' ≃ A × I) (ε : A' ≃ A) (hs : ∀ a, (s a).1 = ε a)
    (r : C ≃ A × B) (u : Matrix B I ℂ) (z : Matrix C I ℂ) (i : A) :
    stringColOf ((((1 : Matrix A A ℂ) ⊗ₖ uᴴ).submatrix s r) * z) (ε.symm i) =
      ∑ j, star (stringColOf u j) * stringColOf z (r.symm (i,j)) := by
  let : Unique I := Fintype.card_eq_one_iff_nonempty_unique.mp hI |>.some
  have h1 : (s (ε.symm i)).1 = i := by rw [hs, Equiv.apply_symm_apply]
  simp only [stringColOf, Fintype.sum_unique, Matrix.mul_apply]
  rw [← r.symm.sum_comp, Fintype.sum_prod_type]
  simp [Matrix.kroneckerMap_apply, h1, Subsingleton.elim (s (ε.symm i)).2 default, Matrix.one_apply]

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


/-- **A map of the calculus at a central cut commutes with the left actions.** -/
theorem cutLiftCalc_map_comm_wordLeft {e : Fin k → ℂ} (hc : RegAlgCentral (frobRegAlg R) e)
    {U U' : List Obj} {f : Matrix (LL k U') (LL k U) ℂ} (hf : f ∈ (Kc e).maps U U') (z : Fin k → ℂ) :
    f * WL U z = WL U' z * f := by
  have hcomm : ∀ W : List Obj, WL W e * WL W z = WL W z * WL W e := fun W => by
    unfold wordLeft
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      leftMulR_comm_of_central (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R) hc]
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    rw [Matrix.mul_assoc, hg.2.1 z, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  | zero => rw [Matrix.zero_mul, Matrix.mul_zero]
  | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
  | smul a x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]

private theorem omega_cast_nil {e : Fin k → ℂ} (ω : CutSignedCoords (Kc e)) {X X' : List Obj} (h : X = X')
    (A : Matrix (LL k X) (LL k []) ℂ) :
    ω.ω [] X' (A.submatrix (Equiv.cast (congrArg (LL k) h)).symm id) =
      (ω.ω [] X A).submatrix (Equiv.cast (congrArg ω.S h)).symm id := by
  subst h; rfl

private theorem chart_close_contraction_right_cast (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (ω : CutSignedCoords (Kc e))
    {U V T : List Obj} (h : T = U ++ V)
    (u : Matrix (LL k V) (LL k []) ℂ) (z : Matrix (LL k T) (LL k []) ℂ)
    (hu : u ∈ (Kc e).maps [] V) (hz : z ∈ (Kc e).maps [] T) :
    stringColOf (ω.ω [] U ((LP (1 : Matrix (LL k U) (LL k U) ℂ) uᴴ *
        z.submatrix (Equiv.cast (congrArg (LL k) h)).symm id).submatrix
          (Equiv.cast (congrArg (LL k) (List.append_nil U))).symm id)) =
      fun i => ∑ j, star (stringColOf (ω.ω [] V u) j) * stringColOf (ω.ω [] T z)
        (((Equiv.cast (congrArg ω.S h)).trans (ω.split U V)).symm (i,j)) := by
  subst T
  change stringColOf (ω.ω [] U ((LP (1 : Matrix (LL k U) (LL k U) ℂ) uᴴ * z).submatrix
    (Equiv.cast (congrArg (LL k) (List.append_nil U))).symm id)) = _
  have hcW := chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC
  have hu' := cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.2 hu
  have hi := cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e U
  have hm := cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R
    hc.2.1 hc.1 hcW hi hu'
  have he : LP (1 : Matrix (LL k U) (LL k U) ℂ) uᴴ * z = LP ((Kc e).idm U) uᴴ * z := by
    change _ = LP (WL U e) uᴴ * z
    rw [liftWordProd_wordLeft_left M xfer roots conj keep positive d lxfer hpc R U uᴴ
      (cutLiftCalc_map_comm_wordLeft M xfer roots conj keep positive d lxfer hpc hper R hc.1 hu'),
      Matrix.mul_assoc, cutLiftCalc_cut_mul M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hz]
  have hread : ω.ω [] (U ++ []) (LP ((Kc e).idm U) uᴴ * z) =
      (((1 : Matrix (ω.S U) (ω.S U) ℂ) ⊗ₖ (ω.ω [] V u)ᴴ).submatrix (ω.split U []) (ω.split U V)) *
        ω.ω [] (U ++ V) z := by
    refine (ω.comp z _ hz hm).trans ?_
    rw [ω.prod _ _ hi hu', ω.adj _ hu, ω.id]
  rw [he, omega_cast_nil M xfer roots conj keep positive d lxfer hpc hper R ω (List.append_nil U), hread]
  funext i
  have hs : ∀ a, (ω.split U [] a).1 = Equiv.cast (congrArg ω.S (List.append_nil U)) a := fun a =>
    ω.split_unitR U [] (List.append_nil U) a
  have := split_columns_right (chart_signed_nil_card M xfer roots conj keep positive d lxfer hpc hper R ω)
    (ω.split U []) (Equiv.cast (congrArg ω.S (List.append_nil U))) hs (ω.split U V) (ω.ω [] V u)
    (ω.ω [] (U ++ V) z) i
  simpa [stringColOf] using this

set_option quotPrecheck false in
set_option hygiene false in
local notation "W₁" => zw xs.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₁" => zw ys.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "T₁" => zw (xs ++ ys).length

/-- **Closing a product column from the right against a column of the suffix** contracts the second signed coordinate
of the split word by the adjoint of that column. -/
theorem chart_close_contraction_right (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (ω : CutSignedCoords (Kc e))
    (xs ys : List (Cs.X pieceSort))
    (u : Matrix (LL k V₁) (LL k []) ℂ) (z : Matrix (LL k T₁) (LL k []) ℂ)
    (hu : u ∈ (Kc e).maps [] V₁) (hz : z ∈ (Kc e).maps [] T₁) :
    stringColOf (ω.ω [] W₁ ((LP (1 : Matrix (LL k W₁) (LL k W₁) ℂ) uᴴ * z.submatrix ((Ka) xs ys).symm id).submatrix
      (Equiv.cast (congrArg (LL k) (List.append_nil W₁))).symm id)) =
      fun i => ∑ j, star (stringColOf (ω.ω [] V₁ u) j) * stringColOf (ω.ω [] T₁ z)
        (((Equiv.cast (congrArg ω.S (Za xs ys))).trans (ω.split W₁ V₁)).symm (i,j)) :=
  chart_close_contraction_right_cast M xfer roots conj keep positive d lxfer hpc hper R O hc hC
    ω (Za xs ys) u z hu hz

end SymPlGH.Paper.Section15Steps
