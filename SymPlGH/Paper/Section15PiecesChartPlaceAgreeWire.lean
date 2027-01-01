module

public import SymPlGH.Paper.Section15PiecesChartPlaceAgree
public import SymPlGH.Paper.Section15PiecesCentreAct
public import SymPlGH.Paper.Section15CentreInPairsCentral
public import SymPlGH.Paper.Section15Lemma1572BundlePairActions
public import SymPlGH.Paper.Section15PiecesChartDomainDagger
public import SymPlGH.Paper.Section15StepsLiftsWireCross

/-!
# The two places are one place, on the doubled wire (Lemma 15.72, Step 8; part (5d))

The label of the centre numbered `i` acts on the doubled wire through the lift of the insertion of the centre into `J`
at the first letter (`centreLabelFirst`), the label numbered `j` through the insertion at the second letter
(`centreLabelSecond`). When, under `e`, the summand numbered `i` lies in the lift at the point `g` of `𝒪` and the
summand numbered `j` in the lift at `g′`, the element `α · u̲` of the bundle of `J` acts on the cut of the doubled wire
by either label as the multiplication by `α g`, respectively `α g′`; both labels acting as the identity on the cut
piece `eY ≠ 0`, `g = g′`.

* `coeff_eq_zero_of_kron_slices`: the slices of an action that carries the unit to an injective map are independent
  over the matrices of `𝒩`;
* `opened_slices_left_scalar`: an action read through a homomorphism of codes, opened with coefficients on which the
  left action of `a` is the scalar `c`, is multiplied by `c` by the action of the image of `a`;
* `zeroAlgInclL_isometry`: the lifted inclusion of the centre in `𝔄̲` is a multiple of an isometry;
* `zeroAlg_centre_leftRel`: **the label numbered `i` at the point `g`**: under `e`, the left action of a point `p` of
  `𝒪` on the label numbered `i` of the centre is the scalar `[p = g]`;
* `centreLift_unit_lift`: both lifted insertions of the centre in `J` carry `α · u̲` to `α · u̲`;
* `centreLabelFirst_alpha`, `centreLabelSecond_alpha`: the two labels, cut by `e`, absorb the action of `α · u̲`
  of the bundle of `J` on the doubled wire as `α g`, `α g′`;
* `cutSummand_points_eq_of_centreLabels`: **the two places are one place**.

Paper: Lemma 15.72 (Step 8: the label of the centre numbered `i` acts on the doubled wire through the lift at the place
of the summand numbered `i`; the labels numbered `i` and `j` act as the identity on the cut piece, so that the two
places are one place); Lemma 15.68 (part (5d)); Lemma 15.58(vi); Lemma 15.17(a).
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

open Matrix
open SymPlGH.Evaluation.Odd.Codes (placeSlice FrobCode)
open scoped Kronecker

/-! ### Two facts of linear algebra -/

section Abstract

/-- **Slices that carry the unit to an injective map are independent over the matrices of `𝒩`**: if
`S_h η = ι e_h` with `ι^* ι = s · 1`, `s ≠ 0`, then `Σ_y D_y ⊗ S_y = 0` forces every `D_y = 0`. -/
theorem coeff_eq_zero_of_kron_slices {n Y H : Type} [Fintype n] [DecidableEq n] [Fintype Y] [DecidableEq Y]
    [Fintype H] [DecidableEq H] (S : H → Matrix Y Y ℂ) (η : Y → ℂ) (ι : Matrix Y H ℂ)
    (hS : ∀ h l, (S h *ᵥ η) l = ι l h) {s : ℂ} (hι : ιᴴ * ι = s • 1) (hs : s ≠ 0) (D : H → Matrix n n ℂ)
    (h0 : ∑ y, D y ⊗ₖ S y = 0) (y : H) : D y = 0 := by
  ext a b
  have h1 : ∀ l, ∑ y', D y' a b * ι l y' = 0 := by
    intro l
    have e0 := congrArg (fun T : Matrix (n × Y) (n × Y) ℂ => ∑ l', T (a, l) (b, l') * η l') h0
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, Finset.sum_mul] at e0
    rw [Finset.sum_comm] at e0
    rw [← e0]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [← hS y' l]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have h2 : s * D y a b = 0 := by
    have e1 : ∑ l, star (ι l y) * ∑ y', D y' a b * ι l y' = 0 := by simp [h1]
    rw [← e1]
    have e2 : ∀ y', ∑ l, star (ι l y) * ι l y' = (ιᴴ * ι) y y' := by
      intro y'
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    calc s * D y a b = ∑ y', D y' a b * (ιᴴ * ι) y y' := by
          rw [hι]
          simp [Matrix.smul_apply, Matrix.one_apply, mul_comm]
      _ = ∑ l, star (ι l y) * ∑ y', D y' a b * ι l y' := by
          simp only [← e2, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun y' _ => ?_
          ring
  exact (mul_eq_zero.mp h2).resolve_left hs

/-- The Kronecker product distributes over a difference in the first factor. -/
theorem sub_kronecker_place {A B C E : Type} (X X' : Matrix A B ℂ) (Y : Matrix C E ℂ) :
    (X - X') ⊗ₖ Y = X ⊗ₖ Y - X' ⊗ₖ Y := by
  ext ⟨a, c⟩ ⟨b, e⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]

variable {n Y : Type} [Fintype n] [DecidableEq n] [Fintype Y] [DecidableEq Y]

/-- **The image of `a` absorbed by the opened action**: let `ρ` be the action read through a homomorphism `f` of codes
from a dagger action `ρ'`, and let `a` act on the code from the left by `L` (`m (a ⊗ e_h) = L e_h`). If the left action
of `L` on the coefficients `W_h` is the scalar `c` (`Σ_h L_(y h) W_h = c W_y`), then the action of `f a` multiplies
`Σ_h W_h ⊗ ρ_h` by `c`. -/
theorem opened_slices_left_scalar {K K' : FrobCode} {ρ' : Matrix Y (K'.H × Y) ℂ} (hρ' : K'.PlaceAction ρ')
    {f : Matrix K'.H K.H ℂ} (hm : f * K.m = K'.m * (f ⊗ₖ f)) (a : K.H → ℂ) (L : Matrix K.H K.H ℂ)
    (ha : ∀ g h, ∑ t, K.m g (t, h) * a t = L g h) (W : K.H → Matrix n n ℂ) (c : ℂ)
    (hW : ∀ y, ∑ h, L y h • W h = c • W y) :
    ((1 : Matrix n n ℂ) ⊗ₖ sliceComb ρ' (f *ᵥ a)) * ∑ h, W h ⊗ₖ placeSlice (actionThrough f ρ') h =
      c • ∑ h, W h ⊗ₖ placeSlice (actionThrough f ρ') h := by
  have hs : ∀ h, sliceComb ρ' (f *ᵥ a) * placeSlice (actionThrough f ρ') h =
      ∑ y, L y h • placeSlice (actionThrough f ρ') y := by
    intro h
    have e1 : placeSlice (actionThrough f ρ') h = sliceComb ρ' fun l => f l h := placeSlice_actionThrough f ρ' h
    have e2 : ∀ y, placeSlice (actionThrough f ρ') y = sliceComb ρ' fun l => f l y := fun y =>
      placeSlice_actionThrough f ρ' y
    rw [e1, sliceComb_mul hρ']
    simp only [e2]
    rw [sum_smul_sliceComb]
    refine sliceComb_congr ρ' fun g => ?_
    have hmg : ∀ t, ∑ y, f g y * K.m y (t, h) = ∑ a', ∑ b', K'.m g (a', b') * (f a' t * f b' h) := by
      intro t
      have := congrFun (congrFun hm g) (t, h)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply] at this
      exact this
    calc ∑ a', ∑ b', K'.m g (a', b') * ((f *ᵥ a) a' * f b' h)
        = ∑ t, a t * ∑ a', ∑ b', K'.m g (a', b') * (f a' t * f b' h) := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
          symm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun (a' : K'.H) _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun (b' : K'.H) _ => Finset.sum_congr rfl fun (t : K.H) _ => ?_
          ring
      _ = ∑ t, a t * ∑ y, f g y * K.m y (t, h) := by simp only [hmg]
      _ = ∑ y, f g y * ∑ t, K.m y (t, h) * a t := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t _ => ?_
          ring
      _ = ∑ y, L y h * f g y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [ha, mul_comm]
  rw [Finset.mul_sum]
  have hterm : ∀ h, ((1 : Matrix n n ℂ) ⊗ₖ sliceComb ρ' (f *ᵥ a)) * (W h ⊗ₖ placeSlice (actionThrough f ρ') h) =
      ∑ y, L y h • (W h ⊗ₖ placeSlice (actionThrough f ρ') y) := by
    intro h
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hs, SymPlGH.Evaluation.Odd.Codes.kronecker_sum_place]
    simp only [Matrix.kronecker_smul]
  simp only [hterm]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Matrix.smul_kronecker, ← hW y, SymPlGH.Evaluation.Odd.Codes.sum_kronecker_place]
  simp only [Matrix.smul_kronecker]

end Abstract

/-! ### At the printed family -/

section Printed

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "HA" => (zeroAlgCode M xfer roots conj keep positive d hpc).H

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZW" => centreWithProduct M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "JW" => pairLoopsWithProduct M xfer roots conj keep positive d hpc true

set_option quotPrecheck false in
set_option hygiene false in
local notation "ιL" => zeroAlgInclL M xfer roots conj keep positive d hpc

/-- **The indicator of a point `p` of `𝒪`.** -/
def pointVec (p : (shoreFamily M).Tup bundleSort) : (shoreFamily M).Tup bundleSort → ℂ := Pi.single p 1

/-- **`α · u̲` in the bundle of the centre** (Lemma 15.58(vi)): `a(α) = f̲ u_∅ (α)`. -/
def centreRelVec (α : (shoreFamily M).Tup bundleSort → ℂ) : (ZW).B.L → ℂ :=
  ((ZW).fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α

set_option maxHeartbeats 1600000 in
/-- **The left action of `α` on the bundle of the centre is the multiplication by `α · u̲`.** -/
theorem centreRelVec_left (α : (shoreFamily M).Tup bundleSort → ℂ) (g h : (ZW).code.H) :
    ∑ t, (ZW).code.m g (t, h) * centreRelVec M xfer roots conj keep positive d hpc α t =
      centreBimL M xfer roots conj keep positive d hpc α g h := by
  have e := congrFun (bundle_unitMap_actions M xfer roots conj keep positive d (fun _ : Unit => ZW) () α
    (Pi.single h 1)).1 g
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  exact e

set_option maxHeartbeats 4000000 in
/-- **The lifted inclusion of the centre in `𝔄̲` is a multiple of an isometry.** -/
theorem zeroAlgInclL_isometry : ∃ s : ℂ, s ≠ 0 ∧
    HMul.hMul (ιL)ᴴ ιL = s • (1 : Matrix (ZW).code.H (ZW).code.H ℂ) := by
  set c : ℂ := zeroAlgScale M d * centreRoot M xfer roots conj keep positive d hpc
  have hc : c ≠ 0 := mul_ne_zero (zeroAlgScale_ne M d) (centreScale_sqrt_ne M xfer roots conj keep positive d hpc)
  have hf : c • zeroAlgIncl M xfer roots conj keep positive d hpc =
      (zeroAlgIota M xfer roots conj keep positive d hpc)ᴴ * centreIota M xfer roots conj keep positive d hpc := by
    unfold zeroAlgIncl
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hiso : (c • zeroAlgIncl M xfer roots conj keep positive d hpc)ᴴ *
      (c • zeroAlgIncl M xfer roots conj keep positive d hpc) = 1 := by
    rw [hf, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      zeroAlg_centre_incl, centreIota_iso]
  have hfl := (zeroAlgInclL_spec M xfer roots conj keep positive d hpc).smul' M c
  have h1 := isLiftOf_isometry hpc hiso hfl
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h1
  have hcc : star c * c ≠ 0 := mul_ne_zero (star_ne_zero.mpr hc) hc
  refine ⟨(star c * c)⁻¹, inv_ne_zero hcc, ?_⟩
  rw [← h1, smul_smul, inv_mul_cancel₀ hcc, one_smul]

set_option maxHeartbeats 1600000 in
/-- **The slices of the centre on `𝔄̲` carry the unit to the lifted inclusion**: `ρ_h u̲ = ι̲ e_h`. -/
theorem centreZeroAlgActF_slice_unit (h : (ZW).code.H) (l : HA) :
    (placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) h *ᵥ
        (zeroAlgCode M xfer roots conj keep positive d hpc).unitV) l = ιL l h := by
  rw [centreZeroAlgActF_slice_eq, lmulVecM_mulVec]
  have hu : ∀ x : HA, ∑ y, (zeroAlgCode M xfer roots conj keep positive d hpc).m l (x, y) *
      (zeroAlgCode M xfer roots conj keep positive d hpc).unitV y = if l = x then 1 else 0 := fun x => by
    rw [FrobCode.unit_right_apply]
    rfl
  calc _ = ∑ x, (ιL *ᵥ Pi.single h 1) x * ∑ y, (zeroAlgCode M xfer roots conj keep positive d hpc).m l (x, y) *
        (zeroAlgCode M xfer roots conj keep positive d hpc).unitV y := by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        ring
    _ = ιL l h := by
        simp only [hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The left action of a point of `𝒪` on `𝔄̲` is self-adjoint. -/
theorem zeroAlgBimL_single_herm (p : (shoreFamily M).Tup bundleSort) :
    (zeroAlgBimL M xfer roots conj keep positive d hpc (pointVec M p))ᴴ =
      zeroAlgBimL M xfer roots conj keep positive d hpc (pointVec M p) := by
  apply (gradeZeroAlgBundle M xfer roots conj keep positive d hpc).base.Λ.bim.l_adj
  have hM := shoreFamily_mixedLiteral M
  ext a b
  simp only [Matrix.conjTranspose_apply, leftMulM, Matrix.of_apply, frameMul_bundleSort hM, pointVec, Pi.single_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Ne.symm hab]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option maxHeartbeats 3200000 in
/-- **The label numbered `i` at the point `g`** (the print, Step 8): when, under `e`, the summand numbered `i` lies
in the lift at the point `g`, the left action of a point `p` of `𝒪` on the label numbered `i` of the centre, cut by
`e`, is the scalar `[p = g]`: `Σ_h l_Z(p)_(y h) z_(h,i)^* L_e = p(g) z_(y,i)^* L_e`. -/
theorem zeroAlg_centre_leftRel {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {i : Cs.X centreSortJ} {g : (shoreFamily M).Tup bundleSort}
    (hi : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g)
    (p : (shoreFamily M).Tup bundleSort) (y : (ZW).code.H) :
    ∑ h, centreBimL M xfer roots conj keep positive d hpc (pointVec M p) y h •
        ((R.z centreSortJ h i)ᴴ * leftMulR (frobRegAlg R) e) =
      (pointVec M p g) • ((R.z centreSortJ y i)ᴴ * leftMulR (frobRegAlg R) e) := by
  set β : (shoreFamily M).Tup bundleSort → ℂ := pointVec M p
  set W : (ZW).code.H → Matrix (Fin k) (Fin k) ℂ := fun h => (R.z centreSortJ h i)ᴴ * leftMulR (frobRegAlg R) e
  set Sl : (ZW).code.H → Matrix HA HA ℂ := fun h => placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) h
  have hsum : zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i *
      zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e = ∑ h, W h ⊗ₖ Sl h := by
    unfold zeroAlgSummand zeroAlgLeft SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution.openedProj
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hstar : star (β g) = β g := by
    simp only [β, pointVec, Pi.single_apply]
    split_ifs <;> simp
  have H1 : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimL M xfer roots conj keep positive d hpc β) *
      (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i *
        zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e) =
      β g • (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i *
        zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e) := by
    have h0 := congrArg Matrix.conjTranspose (hi β).1
    have hE : (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i)ᴴ =
        zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i *
          zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e := by
      unfold zeroAlgFirstCut
      rw [Matrix.conjTranspose_mul, zeroAlgSummand_herm, zeroAlgLeft_conjTranspose, hc.2.2]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hE, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, zeroAlgBimL_single_herm, hstar] at h0
    exact h0
  have H2 : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimL M xfer roots conj keep positive d hpc β) *
      ∑ h, W h ⊗ₖ Sl h =
      ∑ y', (∑ h, centreBimL M xfer roots conj keep positive d hpc β y' h • W h) ⊗ₖ Sl y' := by
    rw [Finset.mul_sum]
    have ht : ∀ h, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimL M xfer roots conj keep positive d hpc β) *
        (W h ⊗ₖ Sl h) = ∑ y', centreBimL M xfer roots conj keep positive d hpc β y' h • (W h ⊗ₖ Sl y') := by
      intro h
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      change W h ⊗ₖ (zeroAlgBimL M xfer roots conj keep positive d hpc β *
        placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) h) = _
      rw [bimL_mul_centreSlice, SymPlGH.Evaluation.Odd.Codes.kronecker_sum_place]
      simp only [Matrix.kronecker_smul]
      rfl
    simp only [ht]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [SymPlGH.Evaluation.Odd.Codes.sum_kronecker_place]
    simp only [Matrix.smul_kronecker]
  obtain ⟨s, hs, hι⟩ := zeroAlgInclL_isometry M xfer roots conj keep positive d hpc
  have h0 : ∑ y', (∑ h, centreBimL M xfer roots conj keep positive d hpc β y' h • W h - β g • W y') ⊗ₖ Sl y' = 0 := by
    simp only [sub_kronecker_place, Finset.sum_sub_distrib, Matrix.smul_kronecker]
    rw [← H2, ← Finset.smul_sum, ← hsum, H1, sub_self]
  have := coeff_eq_zero_of_kron_slices Sl (zeroAlgCode M xfer roots conj keep positive d hpc).unitV ιL
    (fun h l => centreZeroAlgActF_slice_unit M xfer roots conj keep positive d lxfer hpc h l) hι hs _ h0 y
  exact sub_eq_zero.mp this

/-- **The label of the centre numbered `i`, at the first letter** (Lemma 15.17(a)): the centre acting on the doubled
wire through the lift of its insertion `z ↦ z ⊗ u` into `J`. -/
def centreLabelFirst (i : Cs.X centreSortJ) :
    Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ :=
  R.openedProj centreSortJ (actionThrough (K := (ZW).code) (K' := (JW).code)
    (centreJLift M xfer roots conj keep positive d hpc) (pieceAction M xfer roots conj keep positive d lxfer hpc)) i

/-- **The label of the centre numbered `j`, at the second letter**: the centre acting on the doubled wire through the
lift of its insertion `z ↦ u ⊗ z` into `J`. -/
def centreLabelSecond (j : Cs.X centreSortJ) :
    Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ :=
  R.openedProj centreSortJ (actionThrough (K := (ZW).code) (K' := (JW).code)
    (centreRightLift M xfer roots conj keep positive d hpc) (pieceAction M xfer roots conj keep positive d lxfer hpc)) j

set_option maxHeartbeats 8000000 in
/-- **Both lifted insertions carry `α · u̲` to `α · u̲`**: `f̲ a_Z = a_J`, the lift of the composite `f u = u_J` being
unique. -/
theorem centreLift_unit_lift :
    HMul.hMul (show Matrix (JW).B.L (ZW).B.L ℂ from centreJLift M xfer roots conj keep positive d hpc) (ZW).fl =
        (JW).fl ∧
      HMul.hMul (show Matrix (JW).B.L (ZW).B.L ℂ from centreRightLift M xfer roots conj keep positive d hpc) (ZW).fl =
        (JW).fl := by
  constructor
  · have h := isLiftOf_comp_lift (ZW).hfl (centreJLift_isLift M xfer roots conj keep positive d hpc)
    rw [centreLeftMap_unit] at h
    exact isLiftOf_unique hpc h (JW).hfl
  · have h := isLiftOf_comp_lift (ZW).hfl (centreRightLift_isLift M xfer roots conj keep positive d hpc)
    rw [centreRightMap_unit] at h
    exact isLiftOf_unique hpc h (JW).hfl

theorem centreLift_relVec (α : (shoreFamily M).Tup bundleSort → ℂ) :
    centreJLift M xfer roots conj keep positive d hpc *ᵥ centreRelVec M xfer roots conj keep positive d hpc α =
      centreRightLift M xfer roots conj keep positive d hpc *ᵥ centreRelVec M xfer roots conj keep positive d hpc α := by
  obtain ⟨h1, h2⟩ := centreLift_unit_lift M xfer roots conj keep positive d hpc
  unfold centreRelVec
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact (congrArg (fun T => (T * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) h1).trans
    (congrArg (fun T => (T * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) h2).symm

/-- **The action of `α · u̲` of the bundle of `J` on the doubled wire.** -/
def pieceRelAct (α : (shoreFamily M).Tup bundleSort → ℂ) : Matrix (strType q [false, true]) (strType q [false, true]) ℂ :=
  sliceComb (K' := (JW).code) (pieceAction M xfer roots conj keep positive d lxfer hpc)
    (centreJLift M xfer roots conj keep positive d hpc *ᵥ centreRelVec M xfer roots conj keep positive d hpc α)

set_option maxHeartbeats 3200000 in
/-- **The label numbered `i` at the first letter absorbs `α · u̲`** at a point `p`: cut by `e`, it is multiplied by
`p(g)` by the action of `p · u̲` of the bundle of `J` on the doubled wire. -/
theorem centreLabelFirst_alpha {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {i : Cs.X centreSortJ} {g : (shoreFamily M).Tup bundleSort}
    (hi : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g) (p : (shoreFamily M).Tup bundleSort) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ pieceRelAct M xfer roots conj keep positive d lxfer hpc (pointVec M p)) *
        (centreLabelFirst M xfer roots conj keep positive d lxfer hpc R i *
          numLeft M xfer roots conj keep positive d lxfer hpc R e) =
      (pointVec M p g) • (centreLabelFirst M xfer roots conj keep positive d lxfer hpc R i *
          numLeft M xfer roots conj keep positive d lxfer hpc R e) := by
  have hsum : centreLabelFirst M xfer roots conj keep positive d lxfer hpc R i *
      numLeft M xfer roots conj keep positive d lxfer hpc R e =
      ∑ h, ((R.z centreSortJ h i)ᴴ * leftMulR (frobRegAlg R) e) ⊗ₖ
        placeSlice (actionThrough (K := (ZW).code) (K' := (JW).code)
          (centreJLift M xfer roots conj keep positive d hpc) (pieceAction M xfer roots conj keep positive d lxfer hpc)) h := by
    unfold centreLabelFirst numLeft SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution.openedProj
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hsum]
  exact opened_slices_left_scalar (pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc)
    (bundleCode_hom_mul (centreJLift_isLift M xfer roots conj keep positive d hpc) centreLeftMap_mul)
    (centreRelVec M xfer roots conj keep positive d hpc (pointVec M p))
    (centreBimL M xfer roots conj keep positive d hpc (pointVec M p))
    (centreRelVec_left M xfer roots conj keep positive d hpc (pointVec M p)) _ _
    (zeroAlg_centre_leftRel M xfer roots conj keep positive d lxfer hpc R hc hi p)

set_option maxHeartbeats 3200000 in
/-- **The label numbered `j` at the second letter absorbs `α · u̲`** at a point `p`: cut by `e`, it is multiplied by
`p(g′)` by the same action of `p · u̲` of the bundle of `J` on the doubled wire. -/
theorem centreLabelSecond_alpha {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {j : Cs.X centreSortJ} {g' : (shoreFamily M).Tup bundleSort}
    (hj : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e j g') (p : (shoreFamily M).Tup bundleSort) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ pieceRelAct M xfer roots conj keep positive d lxfer hpc (pointVec M p)) *
        (centreLabelSecond M xfer roots conj keep positive d lxfer hpc R j *
          numLeft M xfer roots conj keep positive d lxfer hpc R e) =
      (pointVec M p g') • (centreLabelSecond M xfer roots conj keep positive d lxfer hpc R j *
          numLeft M xfer roots conj keep positive d lxfer hpc R e) := by
  have hsum : centreLabelSecond M xfer roots conj keep positive d lxfer hpc R j *
      numLeft M xfer roots conj keep positive d lxfer hpc R e =
      ∑ h, ((R.z centreSortJ h j)ᴴ * leftMulR (frobRegAlg R) e) ⊗ₖ
        placeSlice (actionThrough (K := (ZW).code) (K' := (JW).code)
          (centreRightLift M xfer roots conj keep positive d hpc) (pieceAction M xfer roots conj keep positive d lxfer hpc)) h := by
    unfold centreLabelSecond numLeft SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution.openedProj
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hsum]
  unfold pieceRelAct
  rw [centreLift_relVec]
  exact opened_slices_left_scalar (pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc)
    (bundleCode_hom_mul (centreRightLift_isLift M xfer roots conj keep positive d hpc) centreRightMap_mul)
    (centreRelVec M xfer roots conj keep positive d hpc (pointVec M p))
    (centreBimL M xfer roots conj keep positive d hpc (pointVec M p))
    (centreRelVec_left M xfer roots conj keep positive d hpc (pointVec M p)) _ _
    (zeroAlg_centre_leftRel M xfer roots conj keep positive d lxfer hpc R hc hj p)

set_option maxHeartbeats 1600000 in
/-- **The two places are one place** (Lemma 15.72, Step 8, as printed): let, under `e`, the summand numbered `i` lie
in the lift at the point `g` of `𝒪` and the summand numbered `j` in the lift at `g′`. If the label of the centre
numbered `i` at the first letter and the label numbered `j` at the second letter both act as the identity on the cut
`eG ≠ 0` of an operator `G` on the doubled wire, then `g = g′`. -/
theorem cutSummand_points_eq_of_centreLabels {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {i j : Cs.X centreSortJ} {g g' : (shoreFamily M).Tup bundleSort}
    (hi : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g)
    (hj : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e j g')
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ}
    (hLi : centreLabelFirst M xfer roots conj keep positive d lxfer hpc R i *
        leftCut M xfer roots conj keep positive d lxfer hpc R e G = leftCut M xfer roots conj keep positive d lxfer hpc R e G)
    (hRj : centreLabelSecond M xfer roots conj keep positive d lxfer hpc R j *
        leftCut M xfer roots conj keep positive d lxfer hpc R e G = leftCut M xfer roots conj keep positive d lxfer hpc R e G)
    (hne : leftCut M xfer roots conj keep positive d lxfer hpc R e G ≠ 0) :
    g = g' := by
  set v := leftCut M xfer roots conj keep positive d lxfer hpc R e G
  set Le := numLeft M xfer roots conj keep positive d lxfer hpc R e
  set A := (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ pieceRelAct M xfer roots conj keep positive d lxfer hpc (pointVec M g)
  have hv : Le * v = v := by
    change Le * (Le * G) = Le * G
    rw [← Matrix.mul_assoc, ← numLeft_prod, hc.2.1]
  have hfix : ∀ (Pl : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ) (c : ℂ),
      Pl * v = v → A * (Pl * Le) = c • (Pl * Le) → A * v = c • v := by
    intro Pl c hP hA
    calc A * v = A * (Pl * Le) * v := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hv, hP]
      _ = c • v := by rw [hA, Matrix.smul_mul, Matrix.mul_assoc, hv, hP]
  have h1 := hfix _ _ hLi (centreLabelFirst_alpha M xfer roots conj keep positive d lxfer hpc R hc hi g)
  have h2 := hfix _ _ hRj (centreLabelSecond_alpha M xfer roots conj keep positive d lxfer hpc R hc hj g)
  rw [pointVec, Pi.single_eq_same, one_smul] at h1
  by_contra hgg
  rw [pointVec, Pi.single_eq_of_ne (Ne.symm hgg), zero_smul, h1] at h2
  exact hne h2

end Printed

end SymPlGH.Paper.Section15Steps
