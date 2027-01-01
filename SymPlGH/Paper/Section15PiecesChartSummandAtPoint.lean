module

public import SymPlGH.Paper.Section15PiecesChartDomainScalarPoint
public import SymPlGH.Paper.Section15Lemma1572BundlePairActions
public import SymPlGH.Paper.Section15Lemma1570Printed

/-!
# The left labels of a numbered summand at `e` (Lemma 15.72, Step 8)

The numbered summand `𝔭_i = Σ_h z_(h,i)^* ⊗ ρ_h`, cut by a central projection `e` of `𝒩`, absorbs the left action of
`α ∈ 𝒪` on `𝔄̲` as the multiplication by `α g₀` as soon as the image of the label `a(α) = α · u̲` of the bundle of the
centre at the place `i` is, on `e`, the scalar `α g₀`. The image of `v` at the place `i` acts on `𝒩` by the right
multiplication `Σ_h v_h z_(h,i)`; it carries the product of the bundle of the centre to the opposite product
(`sum_mul_smul_z`), and it commutes with the left multiplication by `e`.

* `leftMulR_mul_z_comm`: the left multiplications of `𝒩` commute with the slot readers;
* `zeroAlgBimL_add`, `zeroAlgBimL_smul`, `zeroAlgBimL_sum`, `centreBimR_sum`: the actions of `𝒪` are linear;
* `centreBimR_herm_single`: the right action of a point of `𝒪` on the bundle of the centre is self-adjoint;
* `centreBimR_eq_mul`: the right action of `α` on the bundle of the centre is the right multiplication by `a(α)`;
* `centreSlot`: the image `Σ_t a(α)_t z_(t,i)` of the label `a(α)` at the place `i`;
* `cutSummand_left_of_coeff`: the left half of `CutSummandAtPoint` from the coefficients of the summand;
* `cutSummand_left_of_slot`: **the left half of `CutSummandAtPoint`** when every point `p` of `𝒪` has its label, at
  the place `i`, on `e`, the scalar `[p = g₀]`.

Paper: Lemma 15.72 (Step 8: under `e` each numbered summand lies in the lift at one place); Lemma 15.58(vi);
Lemma 13.19.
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
open scoped Kronecker

section Frame

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {n : ℕ}
  (R : C.FrameResolution n)

/-- **The left multiplications of `𝒩` commute with the slot readers** (the slot readers are right
multiplications). -/
theorem leftMulR_mul_z_comm (x : Fin n → ℂ) (s : σ) (h : (F.code s).H) (y : C.X s) :
    leftMulR (frobRegAlg R) x * R.z s h y = R.z s h y * leftMulR (frobRegAlg R) x := by
  rw [← R.rightMulM_placeImage s y h]
  set w := R.placeImage s y h
  have hA := frobRegAlg_assoc R
  change leftMulR (frobRegAlg R) x * rightMulR (frobRegAlg R) w = rightMulR (frobRegAlg R) w * leftMulR (frobRegAlg R) x
  ext i b
  simp only [Matrix.mul_apply, leftMulR, rightMulR, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  have lhs : ∑ t, ∑ c, ∑ a, (frobRegAlg R).mul i (a, t) * x a * ((frobRegAlg R).mul t (b, c) * w c) =
      ∑ a, ∑ c, x a * w c * ∑ t, (frobRegAlg R).mul i (a, t) * (frobRegAlg R).mul t (b, c) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    conv_lhs => enter [2, c]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by ring
  have rhs : ∑ t, ∑ a, ∑ c, (frobRegAlg R).mul i (t, c) * w c * ((frobRegAlg R).mul t (a, b) * x a) =
      ∑ a, ∑ c, x a * w c * ∑ t, (frobRegAlg R).mul i (t, c) * (frobRegAlg R).mul t (a, b) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    conv_lhs => enter [2, a]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by ring
  rw [lhs, rhs]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by rw [hA i a b c]

end Frame

section Abstract

/-- **The coefficients of an opened label under a scalar slot**: let `z` carry the product `m` to the opposite
product, `r` be the right multiplication by `a` (self-adjoint), and `L` a self-adjoint matrix commuting with every
`z_y`. If `(Σ_t a_t z_t) L = c L` with `c` real, then `Σ_h r_(y h) L z_h^* = c L z_y^*`. -/
theorem slot_coeff_scalar {H : Type} [Fintype H] {n : ℕ} (m : Matrix H (H × H) ℂ)
    (z : H → Matrix (Fin n) (Fin n) ℂ) (hz : ∀ h h', ∑ g, m g (h, h') • z g = z h' * z h)
    (r : Matrix H H ℂ) (a : H → ℂ) (hr : ∀ g h, ∑ t, m g (h, t) * a t = r g h) (hherm : rᴴ = r)
    (L : Matrix (Fin n) (Fin n) ℂ) (hL : Lᴴ = L) (hcomm : ∀ y, L * z y = z y * L) {c : ℂ} (hcr : star c = c)
    (hq : (∑ t, a t • z t) * L = c • L) (y : H) :
    ∑ h, r y h • (L * (z h)ᴴ) = c • (L * (z y)ᴴ) := by
  have hsum : ∑ h, r h y • z h = (∑ t, a t • z t) * z y := by
    simp only [← hr, Finset.sum_smul, Finset.sum_mul, Matrix.smul_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← hz y t, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [smul_smul, mul_comm]
  have hstar : ∀ h, star (r y h) = r h y := by
    intro h
    have := congrFun (congrFun hherm h) y
    rw [Matrix.conjTranspose_apply] at this
    exact this
  calc ∑ h, r y h • (L * (z h)ᴴ) = ((∑ h, r h y • z h) * L)ᴴ := by
        rw [Finset.sum_mul, Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hL, ← hstar h, star_star]
    _ = ((∑ t, a t • z t) * L * z y)ᴴ := by
        rw [hsum, Matrix.mul_assoc, ← hcomm y, ← Matrix.mul_assoc]
    _ = c • (L * (z y)ᴴ) := by
        have hc' : (z y)ᴴ * L = L * (z y)ᴴ := by
          have := congrArg Matrix.conjTranspose (hcomm y)
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hL] at this
          exact this
        rw [hq, Matrix.smul_mul, Matrix.conjTranspose_smul, hcr, Matrix.conjTranspose_mul, hL, hc']

/-- Coefficients that are linear in a weight `β` over points, each point acting as `[p = g₀]`, act as `β g₀`. -/
theorem sum_points_scalar {G H : Type} [Fintype G] [DecidableEq G] [Fintype H] {n : ℕ}
    (rp : G → H → ℂ) (β : G → ℂ) (rb : H → ℂ) (hrb : ∀ h, rb h = ∑ p, β p * rp p h)
    (X : H → Matrix (Fin n) (Fin n) ℂ) (g₀ : G) (y : H)
    (hpt : ∀ p, ∑ h, rp p h • X h = (Pi.single p (1 : ℂ) : G → ℂ) g₀ • X y) :
    ∑ h, rb h • X h = β g₀ • X y := by
  have e1 : ∑ h, rb h • X h = ∑ p, β p • ∑ h, rp p h • X h := by
    simp only [hrb, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  rw [e1]
  simp only [hpt, smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  rw [Finset.sum_eq_single g₀ (fun b _ hb => by rw [Pi.single_eq_of_ne (Ne.symm hb), mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one]

/-- Orthogonal pieces with the sum `1`, all but one of which vanish on `L`: the remaining one is `1` on `L`. -/
theorem single_of_others_vanish {G : Type} [Fintype G] [DecidableEq G] {n : ℕ} (Z : G → Matrix (Fin n) (Fin n) ℂ)
    (hsum : ∑ p, Z p = 1) (L : Matrix (Fin n) (Fin n) ℂ) (g₀ : G) (hv : ∀ p, p ≠ g₀ → Z p * L = 0) (p : G) :
    Z p * L = (Pi.single p (1 : ℂ) : G → ℂ) g₀ • L := by
  by_cases hp : p = g₀
  · subst hp
    have h1 : (∑ q, Z q) * L = Z p * L := by
      rw [Finset.sum_mul, Finset.sum_eq_single p (fun b _ hb => hv b hb) (fun h => absurd (Finset.mem_univ _) h)]
    rw [← h1, hsum, Matrix.one_mul, Pi.single_eq_same, one_smul]
  · rw [hv p hp, Pi.single_eq_of_ne' hp, zero_smul]

end Abstract

section Bundle

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes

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
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZW" => centreWithProduct M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "lA" => zeroAlgBimL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "rZ" => centreBimR M xfer roots conj keep positive d hpc

/-- The left action of `𝒪` on `𝔄̲` is additive. -/
theorem zeroAlgBimL_add (α β : (shoreFamily M).Tup bundleSort → ℂ) : lA (α + β) = lA α + lA β := by
  kernel_exact (BA).base.Λ.bim.l_add α β

theorem zeroAlgBimL_smul (c : ℂ) (α : (shoreFamily M).Tup bundleSort → ℂ) : lA (c • α) = c • lA α := by
  kernel_exact (BA).base.Λ.bim.l_smul c α

/-- The left action of `α` on `𝔄̲` is the sum of the actions of the points, weighted by `α`. -/
theorem zeroAlgBimL_sum (α : (shoreFamily M).Tup bundleSort → ℂ) :
    lA α = ∑ g, α g • lA (Pi.single g 1) := by
  have hα : α = ∑ g, α g • (Pi.single g 1 : (shoreFamily M).Tup bundleSort → ℂ) := by
    funext z; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hα]
  let f : ((shoreFamily M).Tup bundleSort → ℂ) →+ Matrix HA HA ℂ :=
    AddMonoidHom.mk' lA (zeroAlgBimL_add M xfer roots conj keep positive d hpc)
  have hs : lA (∑ g, α g • (Pi.single g 1 : (shoreFamily M).Tup bundleSort → ℂ)) =
      ∑ g, lA (α g • (Pi.single g 1 : (shoreFamily M).Tup bundleSort → ℂ)) := by
    kernel_exact map_sum f (fun g => α g • (Pi.single g 1 : (shoreFamily M).Tup bundleSort → ℂ)) Finset.univ
  rw [hs]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact zeroAlgBimL_smul M xfer roots conj keep positive d hpc _ _

theorem centreBimR_add (α β : (shoreFamily M).Tup bundleSort → ℂ) : rZ (α + β) = rZ α + rZ β := by
  kernel_exact (ZW).B.base.Λ.bim.r_add α β

theorem centreBimR_smul (c : ℂ) (α : (shoreFamily M).Tup bundleSort → ℂ) : rZ (c • α) = c • rZ α := by
  kernel_exact (ZW).B.base.Λ.bim.r_smul c α

/-- The right action of `α` on the bundle of the centre is the sum of the actions of the points, weighted by `α`. -/
theorem centreBimR_sum (α : (shoreFamily M).Tup bundleSort → ℂ) :
    rZ α = ∑ g, α g • rZ (Pi.single g 1) := by
  have hα : α = ∑ g, α g • (Pi.single g 1 : (shoreFamily M).Tup bundleSort → ℂ) := by
    funext z; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hα]
  let f : ((shoreFamily M).Tup bundleSort → ℂ) →+ Matrix ((ZW).code.H) ((ZW).code.H) ℂ :=
    AddMonoidHom.mk' rZ (centreBimR_add M xfer roots conj keep positive d hpc)
  have hs : rZ (∑ g, α g • (Pi.single g 1 : (shoreFamily M).Tup bundleSort → ℂ)) =
      ∑ g, rZ (α g • (Pi.single g 1 : (shoreFamily M).Tup bundleSort → ℂ)) := by
    kernel_exact map_sum f (fun g => α g • (Pi.single g 1 : (shoreFamily M).Tup bundleSort → ℂ)) Finset.univ
  rw [hs]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact centreBimR_smul M xfer roots conj keep positive d hpc _ _

/-- The right action of a point of `𝒪` on the bundle of the centre is self-adjoint. -/
theorem centreBimR_herm_single (p : (shoreFamily M).Tup bundleSort) :
    (rZ (Pi.single p 1))ᴴ = rZ (Pi.single p 1) := by
  apply (ZW).B.base.Λ.bim.r_adj
  have hM := shoreFamily_mixedLiteral M
  ext a b
  simp only [Matrix.conjTranspose_apply, leftMulM, Matrix.of_apply, frameMul_bundleSort hM, Pi.single_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Ne.symm hab]

/-- **The label `a(α) = α · u̲` of the bundle of the centre** (Lemma 15.58(vi)). -/
def centreLabelRel (α : (shoreFamily M).Tup bundleSort → ℂ) : (ZW).B.L → ℂ :=
  ((ZW).fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α

set_option maxHeartbeats 1600000 in
/-- **The right action of `α` on the bundle of the centre is the right multiplication by `a(α)`.** -/
theorem centreBimR_eq_mul (α : (shoreFamily M).Tup bundleSort → ℂ) (g h : (ZW).code.H) :
    ∑ t, (ZW).code.m g (h, t) * centreLabelRel M xfer roots conj keep positive d hpc α t = rZ α g h := by
  have e := congrFun (bundle_unitMap_actions M xfer roots conj keep positive d (fun _ : Unit => ZW) () α
    (Pi.single h 1)).2 g
  have e2 : ((ZW).B.base.Λ.bim.r α *ᵥ Pi.single h 1) g = (ZW).B.base.Λ.bim.r α g h := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [e2] at e
  have hl : ∑ t, (ZW).code.m g (h, t) * centreLabelRel M xfer roots conj keep positive d hpc α t =
      ((ZW).code.m *ᵥ fun p => (Pi.single h 1 : (ZW).B.L → ℂ) p.1 *
        centreLabelRel M xfer roots conj keep positive d hpc α p.2) g := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_eq_single h (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
    simp
  rw [hl]
  exact e

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The image of the label `a(α)` at the place `i`**, acting on `𝒩`: `Σ_t a(α)_t z_(t,i)`. -/
def centreSlot (i : Cs.X centreSortJ) (α : (shoreFamily M).Tup bundleSort → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  ∑ t, centreLabelRel M xfer roots conj keep positive d hpc α t • R.z centreSortJ t i

set_option maxHeartbeats 1600000 in
/-- **The left half of `CutSummandAtPoint` from the coefficients of the summand**: if, for every `α` and `y`, the
right action of `α` on the coefficients `L_e z_(h,i)^*` of the cut summand is the scalar `α g₀`, then
`(L_e ⊗ 1) 𝔭_i (1 ⊗ l(α)) = α g₀ · (L_e ⊗ 1) 𝔭_i`. -/
theorem cutSummand_left_of_coeff (e : Fin k → ℂ) (i : Cs.X centreSortJ) (g₀ : (shoreFamily M).Tup bundleSort)
    (hcoef : ∀ (α : (shoreFamily M).Tup bundleSort → ℂ) (y : (ZW).code.H),
      ∑ h, rZ α y h • (leftMulR (frobRegAlg R) e * (R.z centreSortJ h i)ᴴ) =
        α g₀ • (leftMulR (frobRegAlg R) e * (R.z centreSortJ y i)ᴴ))
    (α : (shoreFamily M).Tup bundleSort → ℂ) :
    HMul.hMul (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i)
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ lA α) =
      α g₀ • zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i := by
  set Sl : (ZW).code.H → Matrix HA HA ℂ :=
    fun h => placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) h
  set W : (ZW).code.H → Matrix (Fin k) (Fin k) ℂ :=
    fun h => leftMulR (frobRegAlg R) e * (R.z centreSortJ h i)ᴴ
  have hF : zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i = ∑ h, W h ⊗ₖ Sl h := by
    unfold zeroAlgFirstCut zeroAlgSummand zeroAlgLeft FrobCodeFamily.Coords.FrameResolution.openedProj
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hF, Finset.sum_mul]
  have ht : ∀ h, (W h ⊗ₖ Sl h) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ lA α) =
      ∑ y, rZ α y h • (W h ⊗ₖ Sl y) := by
    intro h
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    change W h ⊗ₖ (placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) h * lA α) = _
    rw [centreSlice_mul_bimL, SymPlGH.Evaluation.Odd.Codes.kronecker_sum_place]
    simp only [Matrix.kronecker_smul]
    rfl
  simp only [ht]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [← Matrix.smul_kronecker]
  rw [← SymPlGH.Evaluation.Odd.Codes.sum_kronecker_place, hcoef α y, Matrix.smul_kronecker]

set_option maxHeartbeats 1600000 in
/-- **The coefficients of the cut summand at a point**: when the image of the label of the point `p` at the place `i`
is, on `e`, the scalar `c`, the right action of `p` on the coefficients `L_e z_(h,i)^*` is the scalar `c`. -/
theorem cutSummand_coeff_single {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) (i : Cs.X centreSortJ)
    (p : (shoreFamily M).Tup bundleSort) {c : ℂ} (hcr : star c = c)
    (hq : centreSlot M xfer roots conj keep positive d lxfer hpc R i (Pi.single p 1) * leftMulR (frobRegAlg R) e =
      c • leftMulR (frobRegAlg R) e) (y : (ZW).code.H) :
    ∑ h, rZ (Pi.single p 1) y h • (leftMulR (frobRegAlg R) e * (R.z centreSortJ h i)ᴴ) =
      c • (leftMulR (frobRegAlg R) e * (R.z centreSortJ y i)ᴴ) := by
  refine slot_coeff_scalar (ZW).code.m (fun h => R.z centreSortJ h i)
    (fun h h' => R.sum_mul_smul_z centreSortJ h h' i) (rZ (Pi.single p 1))
    (centreLabelRel M xfer roots conj keep positive d hpc (Pi.single p 1))
    (fun g h => centreBimR_eq_mul M xfer roots conj keep positive d hpc (Pi.single p 1) g h)
    (centreBimR_herm_single M xfer roots conj keep positive d hpc p) (leftMulR (frobRegAlg R) e) ?_
    (fun y => leftMulR_mul_z_comm R e centreSortJ y i) hcr hq y
  rw [frobRegAlg_leftMulR_adj R e, hc.2.2]

set_option maxHeartbeats 1600000 in
/-- **The left half of `CutSummandAtPoint`** (Lemma 15.72, Step 8): if the image at the place `i` of the label of every
point `p` of `𝒪` is, on `e`, the scalar `[p = g₀]`, then `(L_e ⊗ 1) 𝔭_i (1 ⊗ l(α)) = α g₀ · (L_e ⊗ 1) 𝔭_i` for every
`α ∈ 𝒪`. -/
theorem cutSummand_left_of_slot {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) (i : Cs.X centreSortJ)
    (g₀ : (shoreFamily M).Tup bundleSort)
    (hq : ∀ p, centreSlot M xfer roots conj keep positive d lxfer hpc R i (Pi.single p 1) * leftMulR (frobRegAlg R) e =
      (Pi.single p (1 : ℂ) : (shoreFamily M).Tup bundleSort → ℂ) g₀ • leftMulR (frobRegAlg R) e)
    (α : (shoreFamily M).Tup bundleSort → ℂ) :
    HMul.hMul (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i)
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ lA α) =
      α g₀ • zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i := by
  refine cutSummand_left_of_coeff M xfer roots conj keep positive d lxfer hpc R e i g₀ (fun β y => ?_) α
  have hpt : ∀ p, ∑ h, rZ (Pi.single p 1) y h • (leftMulR (frobRegAlg R) e * (R.z centreSortJ h i)ᴴ) =
      (Pi.single p (1 : ℂ) : (shoreFamily M).Tup bundleSort → ℂ) g₀ •
        (leftMulR (frobRegAlg R) e * (R.z centreSortJ y i)ᴴ) := by
    intro p
    refine cutSummand_coeff_single M xfer roots conj keep positive d lxfer hpc R hc i p ?_ (hq p) y
    simp only [Pi.single_apply]
    split_ifs <;> simp
  have hβ : ∀ h, rZ β y h = ∑ p, β p * rZ (Pi.single p 1) y h := by
    intro h
    rw [centreBimR_sum M xfer roots conj keep positive d hpc β]
    simp [Matrix.sum_apply, Matrix.smul_apply]
  exact sum_points_scalar (fun p h => rZ (Pi.single p 1) y h) β (fun h => rZ β y h) hβ
    (fun h => leftMulR (frobRegAlg R) e * (R.z centreSortJ h i)ᴴ) g₀ y hpt

set_option maxHeartbeats 1600000 in
/-- **The images at the place `i` of the labels of the points of `𝒪` sum to `1`**: `Σ_p a(e_p) = u̲`, and the slot
readers against the unit sum to `1`. -/
theorem centreSlot_points_sum (i : Cs.X centreSortJ) :
    ∑ p, centreSlot M xfer roots conj keep positive d lxfer hpc R i (Pi.single p 1) = 1 := by
  have ha : ∀ t, ∑ p, centreLabelRel M xfer roots conj keep positive d hpc (Pi.single p 1) t =
      ((ZW).code.η) t () := by
    intro t
    have hs : (∑ p, (Pi.single p 1 : (shoreFamily M).Tup bundleSort → ℂ)) = fun _ => 1 := by
      funext z; simp [Finset.sum_apply, Pi.single_apply]
    have hlin : centreLabelRel M xfer roots conj keep positive d hpc
        (∑ p, (Pi.single p 1 : (shoreFamily M).Tup bundleSort → ℂ)) =
        ∑ p, centreLabelRel M xfer roots conj keep positive d hpc (Pi.single p 1) := by
      unfold centreLabelRel
      exact Matrix.mulVec_sum _ _ _
    rw [← Finset.sum_apply, ← hlin, hs]
    rfl
  unfold centreSlot
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ha]
  exact R.sum_unit_smul_z centreSortJ i

set_option maxHeartbeats 1600000 in
/-- **The left half of `CutSummandAtPoint` from the vanishing of the other labels** (Lemma 15.72, Step 8): if, on `e`,
the image at the place `i` of the label of every point `p ≠ g₀` of `𝒪` vanishes, the summand numbered `i`, cut by
`e`, absorbs `1 ⊗ l(α)` as `α g₀`. -/
theorem cutSummand_left_of_vanish {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) (i : Cs.X centreSortJ)
    (g₀ : (shoreFamily M).Tup bundleSort)
    (hv : ∀ p, p ≠ g₀ →
      centreSlot M xfer roots conj keep positive d lxfer hpc R i (Pi.single p 1) * leftMulR (frobRegAlg R) e = 0)
    (α : (shoreFamily M).Tup bundleSort → ℂ) :
    HMul.hMul (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i)
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ lA α) =
      α g₀ • zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i :=
  cutSummand_left_of_slot M xfer roots conj keep positive d lxfer hpc R hc i g₀
    (single_of_others_vanish (fun p => centreSlot M xfer roots conj keep positive d lxfer hpc R i (Pi.single p 1))
      (centreSlot_points_sum M xfer roots conj keep positive d lxfer hpc R i) (leftMulR (frobRegAlg R) e) g₀ hv) α

set_option maxHeartbeats 1600000 in
/-- **A numbered summand at `e` lies at the point `g₀`** when the two actions of `𝒪` on `𝔄̲` agree and, on `e`, the
image at the place `i` of the label of every point `p ≠ g₀` vanishes. -/
theorem cutSummandAtPoint_of_vanish_of_agree {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) (i : Cs.X centreSortJ)
    (g₀ : (shoreFamily M).Tup bundleSort)
    (hlr : ∀ α, lA α = zeroAlgBimR M xfer roots conj keep positive d hpc α)
    (hv : ∀ p, p ≠ g₀ →
      centreSlot M xfer roots conj keep positive d lxfer hpc R i (Pi.single p 1) * leftMulR (frobRegAlg R) e = 0) :
    CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g₀ := by
  intro α
  have h := cutSummand_left_of_vanish M xfer roots conj keep positive d lxfer hpc R hc i g₀ hv α
  refine ⟨h, ?_⟩
  rw [← hlr α]
  exact h

end Bundle

end SymPlGH.Paper.Section15Steps
