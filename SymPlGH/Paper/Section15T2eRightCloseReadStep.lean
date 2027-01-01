module

public import SymPlGH.Paper.Section15T2eRightContraction
public import SymPlGH.Paper.Section15PiecesChartCloseRead
public import SymPlGH.Paper.Section15KoszulReadIsometry
public import SymPlGH.Paper.Section15Lemma1575SignedGlue
public import SymPlGH.Paper.Section15Lemma1575PrintedT2eDefs

/-!
# The closure from the right read as the partial trace of the Koszul reading

Lemma 15.75 (T2e), *the rest of a string*: if the operator left on `eT₁` by the closure of the letters of `T′` from
the right is `δ′` times the contraction of the operator on `eT` with the unit of `T′` carried to `e`, where `δ′` is the
trace factor of the reading `Ξ′` of `T′`, then its matrix in the reading `Ξ₁` of `T₁` is the partial trace over the
second factor of the Koszul reading of the matrix on `eT` (`chart_close_read_right`).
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

local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc
local notation "WL" => wordLeft M xfer roots conj keep positive d lxfer hpc R



set_option quotPrecheck false in
set_option hygiene false in
local notation "W₁" => zw xs.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₁" => zw ys.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "T₁" => zw (xs ++ ys).length

set_option quotPrecheck false in
set_option hygiene false in
local notation "VC" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option maxHeartbeats 1600000 in
/-- **The closure from the right is read as the partial trace** (Lemma 15.75 (T2e)): for `n` the contraction of `z`
with the unit `one′` of `T′` carried to `e`, scaled by the trace factor `δ₂` of the reading `Ξ′`, the reading `Ξ₁` of
`n` is the partial trace over `S′` of the Koszul reading of `z`. -/
theorem chart_close_read_right (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (ω : CutSignedCoords (Kc e)) (τ : CalcReading (Kc e) (Kc f)) (xs ys : List (Cs.X pieceSort))
    (p : Fin xs.length → PA) (p' : Fin ys.length → PA) (pT : Fin (xs ++ ys).length → PA)
    (happ : (DP e (xs ++ ys).length pT).submatrix ((Ka) xs ys).symm ((Ka) xs ys).symm =
      LP (DP e xs.length p) (τ.τ V₁ V₁ (DP f ys.length p')))
    (one' : LL k V₁ → ℂ) (hcol' : VC V₁ one' ∈ (Kc f).maps [] V₁)
    {S₁ S' : Type} [Fintype S₁] [DecidableEq S₁] [Fintype S'] [DecidableEq S']
    (par₁ : S₁ → ZMod 2) (par' : S' → ZMod 2)
    (Ξ₁ : (ω.S W₁ → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ) (Ξ' : ((ω.carried τ).S V₁ → ℂ) →ₗ[ℂ] Matrix S' S' ℂ)
    (hpar' : ∀ c, Ξ' (parityOpS ((ω.carried τ).par V₁) *ᵥ c) = parityOpS par' * Ξ' c * parityOpS par')
    {δ₂ : ℂ}
    (htrace' : ∀ a ∈ LinearMap.range (Matrix.toLin' ((ω.carried τ).ω V₁ V₁ (DP f ys.length p'))),
      parityOpS ((ω.carried τ).par V₁) *ᵥ a = a →
        δ₂ * (star (stringColOf ((ω.carried τ).ω [] V₁ (VC V₁ one'))) ⬝ᵥ a) = Matrix.trace (Ξ' a))
    (z : Matrix (LL k T₁) (LL k []) ℂ) (hz : z ∈ (Kc e).maps [] T₁)
    (hfz : DP e (xs ++ ys).length pT * z = z)
    (n : Matrix (LL k W₁) (LL k []) ℂ)
    (hn : n = δ₂ • (LP (1 : Matrix (LL k W₁) (LL k W₁) ℂ) (τ.τ [] V₁ (VC V₁ one'))ᴴ *
        z.submatrix ((Ka) xs ys).symm id).submatrix (Equiv.cast (congrArg (LL k) (List.append_nil W₁))).symm id) :
    Ξ₁ (stringColOf (ω.ω [] W₁ n)) =
      ptrRightOf (Equiv.refl (S₁ × S'))
        (koszulRead (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys) (ω.par V₁) par₁ Ξ₁ Ξ'
          (stringColOf (ω.ω [] T₁ z))) := by
  set sp := splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys
  have hQm := stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hf hF
    ys.length p'
  -- the column lies in the span of the tensors of the two coordinate spaces
  obtain ⟨hv₀, -⟩ := chart_close_support M xfer roots conj keep positive d lxfer hpc hper R O
    hc hC hf hF τ ω xs ys p p' pT happ z hz hfz
  have hv : stringColOf (ω.ω [] T₁ z) ∈ tensSpan sp (LinearMap.range (Matrix.toLin' (ω.ω W₁ W₁ (DP e xs.length p))))
      (LinearMap.range (Matrix.toLin' ((ω.carried τ).ω V₁ V₁ (DP f ys.length p')))) := by
    have h2 := tensSpan_range_kron sp (ω.ω W₁ W₁ (DP e xs.length p)) ((ω.carried τ).ω V₁ V₁ (DP f ys.length p'))
    exact (SetLike.ext_iff.mp h2 _).mpr ⟨_, by rw [Matrix.toLin'_apply]; exact hv₀⟩
  have hev : ∀ c ∈ LinearMap.range (Matrix.toLin' ((ω.carried τ).ω V₁ V₁ (DP f ys.length p'))), evV ((ω.carried τ).par V₁) c ∈
      LinearMap.range (Matrix.toLin' ((ω.carried τ).ω V₁ V₁ (DP f ys.length p'))) := omega_range_evV (ω.carried τ) hQm
  -- the dual of the carried unit, scaled by the trace factor
  set u : (ω.carried τ).S V₁ → ℂ := star δ₂ • stringColOf ((ω.carried τ).ω [] V₁ (VC V₁ one'))
  have hu' : IsHomV ((ω.carried τ).par V₁) 0 (stringColOf ((ω.carried τ).ω [] V₁ (VC V₁ one'))) :=
    omega_col_even (ω.carried τ) (omega_nil_par M xfer roots conj keep positive d lxfer hpc hper R f (ω.carried τ))
      hcol'
  have hu : IsHomV ((ω.carried τ).par V₁) 0 u := by
    unfold IsHomV at hu' ⊢
    rw [Matrix.mulVec_smul, hu', smul_comm]
  have htr : ∀ a ∈ LinearMap.range (Matrix.toLin' ((ω.carried τ).ω V₁ V₁ (DP f ys.length p'))), IsHomV ((ω.carried τ).par V₁) 0 a →
      (Ξ' a).trace = star u ⬝ᵥ a := by
    intro a ha hha
    have he : parityOpS ((ω.carried τ).par V₁) *ᵥ a = a := by
      unfold IsHomV at hha; rw [hha]; simp [zSign]
    rw [← htrace' a ha he]
    simp only [u, star_smul, star_star, smul_dotProduct, smul_eq_mul]
  have hk := koszulRead_ptrRight sp ((ω.carried τ).par V₁) par₁ par' (Ξ₁ := Ξ₁) hpar' hev hu htr hv
  -- the reading of the closed operator
  have hz' : stringColOf (ω.ω [] W₁ n) = fun i => ∑ j, star (u j) * stringColOf (ω.ω [] T₁ z) (sp.symm (i, j)) := by
    have hcon := chart_close_contraction_right M xfer roots conj keep positive d lxfer hpc hper R O hc hC ω xs ys
      (τ.τ [] V₁ (VC V₁ one')) z (τ.maps _ hcol') hz
    rw [hn, map_smul]
    funext i
    have := congrFun hcon i
    simp only [stringColOf, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum] at this ⊢
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [u, Pi.smul_apply, smul_eq_mul, star_mul', star_star, stringColOf]
    rw [← mul_assoc]
    rfl
  rw [hz']
  exact hk.symm.trans rfl

end SymPlGH.Paper.Section15Steps
