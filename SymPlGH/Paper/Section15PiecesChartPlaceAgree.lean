module

public import SymPlGH.Paper.Section15PiecesChartDomainScalarBalancePlace
public import SymPlGH.Paper.Section15PiecesChart1572

/-!
# The two places of a cut piece are one place (Lemma 15.72, Step 8)

Under `e` each numbered summand of the bundle of `𝔄` lies in the lift at one place, a point `g` of `𝒪` on which both
actions of `α ∈ 𝒪` are the multiplication by `α g` (`CutSummandAtPoint`). For the two summands numbered `i` and `j`
between which a cut piece `eY ≠ 0` lies, the two places agree.

* `place_eq_of_parts`: **the parts of the doubled wire at different places are orthogonal**: if the label numbered
  `i` acts through the part at the place `c_i`, the label numbered `j` through the part at `c_j`, and both act as the
  identity on a nonzero vector, then `c_i = c_j`;
* `point_eq_of_characters`: if every `α ∈ 𝒪` acts on a nonzero vector as the multiplication by `α g` and by `α g′`,
  then `g = g′`;
* `zeroAlgPairCut_mul_bal_term_points`: on the cut pair of two summands at the points `g`, `g′`,
  `(1 ⊗ r(α)) ⊗ l(β)` acts as `α g · β g′`;
* `zeroAlgPairCut_split_mul_balance_points`: the balance `1 ⊗ U U^*` acts on the cut pair as `1` if `g = g′` and as
  `0` otherwise: the product over `𝒩` of two lifts at different places vanishes where the labels differ;
* `chartDomainProj_eq_zero_of_points_ne`, `chartDomain_eq_bot_of_points_ne`: at two different places the part of
  `e (𝒩 ⊗ 𝖠₀^♮)` at the two numbered summands is zero;
* `cutSummand_points_eq_of_active`: **the two places are one place** for a pair of numbered summands on whose part
  the chart of the cut piece is not zero.

Paper: Lemma 15.72 (Step 8: the two places are one place; the product over `𝒩` of the two numbered summands, cut by
`e`, lies wholly in the part where the labels are equal); Lemma 15.68 (part (5d)); (11c).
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

/-! ### The abstract form -/

section Abstract

variable {V ι : Type} [AddCommGroup V] [Module ℂ V]

/-- **The two places are one place** (the print, Step 8, with part (5d)): let the parts `Π_c` of the doubled wire at
the places be orthogonal for different places. If the label numbered `i` acts through the part at the place `c_i`
(`L_i = Π_(c_i) L_i`), the label numbered `j` through the part at `c_j`, and both act as the identity on a nonzero
vector, then `c_i = c_j`. -/
theorem place_eq_of_parts (part : ι → Module.End ℂ V) (horth : ∀ c c', c ≠ c' → part c * part c' = 0)
    {Li Lj : Module.End ℂ V} {ci cj : ι} (hi : Li = part ci * Li) (hj : Lj = part cj * Lj) {v : V}
    (hvi : Li v = v) (hvj : Lj v = v) (hv : v ≠ 0) : ci = cj := by
  by_contra h
  have e1 : part ci v = v := by
    conv_rhs => rw [← hvi, hi]
    rw [mul_apply_eq_comp, hvi]
  have e2 : part cj v = v := by
    conv_rhs => rw [← hvj, hj]
    rw [mul_apply_eq_comp, hvj]
  apply hv
  have h0 := congrArg (fun T : Module.End ℂ V => T v) (horth ci cj h)
  simp only [mul_apply_eq_comp, e2, e1, LinearMap.zero_apply] at h0
  exact h0

/-- **Two characters of `𝒪` that agree on a nonzero vector are the same point**: if every `α` acts on `v ≠ 0` as
the multiplication by `α g` and as the multiplication by `α g′`, then `g = g′`. -/
theorem point_eq_of_characters {G : Type} [DecidableEq G] (A : (G → ℂ) → V → V) {g g' : G} {v : V}
    (hi : ∀ α, A α v = α g • v) (hj : ∀ α, A α v = α g' • v) (hv : v ≠ 0) : g = g' := by
  by_contra h
  have e := (hi (Pi.single g 1)).symm.trans (hj (Pi.single g 1))
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h), one_smul, zero_smul] at e
  exact hv e

end Abstract

/-! ### At the printed family -/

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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WU" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgU M xfer roots conj keep positive d hpc)

set_option maxHeartbeats 1600000 in
/-- On the cut pair of two summands at the points `g` and `g′`, `(1 ⊗ r(α)) ⊗ l(β)` acts as `α g · β g′`. -/
theorem zeroAlgPairCut_mul_bal_term_points {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (i j : Cs.X centreSortJ) {g g' : (shoreFamily M).Tup bundleSort}
    (hi : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g)
    (hj : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e j g')
    (α β : (shoreFamily M).Tup bundleSort → ℂ) :
    HMul.hMul (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j)
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimR M xfer roots conj keep positive d hpc α) ⊗ₖ
          zeroAlgBimL M xfer roots conj keep positive d hpc β) =
      (α g * β g') • zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j := by
  rw [zeroAlgPairCut_eq_after M xfer roots conj keep positive d lxfer hpc R hc he i j]
  have hsplit : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimR M xfer roots conj keep positive d hpc α) ⊗ₖ
      zeroAlgBimL M xfer roots conj keep positive d hpc β =
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimR M xfer roots conj keep positive d hpc α) ⊗ₖ (1 : Matrix HA HA ℂ)) *
        ((1 : Matrix (Fin k × HA) (Fin k × HA) ℂ) ⊗ₖ zeroAlgBimL M xfer roots conj keep positive d hpc β) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hFr : (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ⊗ₖ (1 : Matrix HA HA ℂ)) *
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimR M xfer roots conj keep positive d hpc α) ⊗ₖ (1 : Matrix HA HA ℂ)) =
      α g • (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ⊗ₖ (1 : Matrix HA HA ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, (hi α).2, Matrix.smul_kronecker]
  have hFl : (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ⊗ₖ (1 : Matrix HA HA ℂ)) *
      ((1 : Matrix (Fin k × HA) (Fin k × HA) ℂ) ⊗ₖ zeroAlgBimL M xfer roots conj keep positive d hpc β) =
      ((1 : Matrix (Fin k × HA) (Fin k × HA) ℂ) ⊗ₖ zeroAlgBimL M xfer roots conj keep positive d hpc β) *
        (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ⊗ₖ (1 : Matrix HA HA ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have hAl : afterBundle R (BA) (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e j) *
      ((1 : Matrix (Fin k × HA) (Fin k × HA) ℂ) ⊗ₖ zeroAlgBimL M xfer roots conj keep positive d hpc β) =
      β g' • afterBundle R (BA) (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e j) := by
    rw [← afterBundle_one_kron M xfer roots conj keep positive d lxfer hpc R, ← afterBundle_mul, (hj β).1,
      afterBundle_smul_gt]
  rw [hsplit, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ ((1 : Matrix (Fin k × HA) (Fin k × HA) ℂ) ⊗ₖ _), hFr,
    Matrix.smul_mul, hFl, Matrix.mul_smul, ← Matrix.mul_assoc, hAl, Matrix.smul_mul, smul_smul, mul_comm]

set_option maxHeartbeats 8000000 in
/-- **The balance on the cut pair of two summands at the points `g` and `g′`**: `1 ⊗ U U^*` acts as `1` when
`g = g′` and as `0` otherwise (the bundled product vanishes where the labels differ, (11c)). -/
theorem zeroAlgPairCut_split_mul_balance_points {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (i j : Cs.X centreSortJ) {g g' : (shoreFamily M).Tup bundleSort}
    (hi : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g)
    (hj : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e j g') :
    (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) *
        (WU * (WU)ᴴ) =
      (if g = g' then (1 : ℂ) else 0) • (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) := by
  have hW : WU * (WU)ᴴ = ∑ p : (shoreFamily M).Tup bundleSort × (shoreFamily M).Tup bundleSort,
      coUnit ((shoreFamily M).frameMul bundleSort) ((shoreFamily M).frameUnit bundleSort) p •
        ((((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimR M xfer roots conj keep positive d hpc (Pi.single p.1 1)) ⊗ₖ
          zeroAlgBimL M xfer roots conj keep positive d hpc (Pi.single p.2 1)).submatrix
            (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc)) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      (zeroAlgU_spec M xfer roots conj keep positive d hpc).2.1]
    unfold balanceWith
    rw [gt_kron_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.kronecker_smul]
    congr 1
    exact one_kron_kron_reassoc _ _
  rw [hW, Finset.mul_sum]
  simp only [Matrix.mul_smul, Matrix.submatrix_mul_equiv,
    zeroAlgPairCut_mul_bal_term_points M xfer roots conj keep positive d lxfer hpc R hc he i j hi hj]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul]
  simp only [← mul_assoc, ← Finset.sum_mul]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_eq_single g
    (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [Pi.single_apply, Ne.symm ha]) (by simp),
    Finset.sum_eq_single g' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [coUnit_bundleSort M]

theorem zeroAlgU_kron_isometry :
    (WU)ᴴ * WU = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    (zeroAlgU_spec M xfer roots conj keep positive d hpc).1, Matrix.one_kronecker_one]

set_option maxHeartbeats 1600000 in
/-- **At two different places the domain projection of the chart is zero**: the part of `e (𝒩 ⊗ 𝖠₀^♮)` at two
numbered summands which lie, under `e`, in the lifts at different places is zero. -/
theorem chartDomainProj_eq_zero_of_points_ne {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (i j : Cs.X centreSortJ) {g g' : (shoreFamily M).Tup bundleSort}
    (hi : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g)
    (hj : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e j g') (hne : g ≠ g') :
    chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j = 0 := by
  have hb := zeroAlgPairCut_split_mul_balance_points M xfer roots conj keep positive d lxfer hpc R hc he i j hi hj
  simp only [hne, ↓reduceIte, zero_smul] at hb
  have hQ : (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
      (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) *
        WU = 0 := by
    rw [← Matrix.mul_one (_ * WU), ← zeroAlgU_kron_isometry M xfer roots conj keep positive d hpc (k := k),
      ← Matrix.mul_assoc, Matrix.mul_assoc _ WU, hb, Matrix.zero_mul]
  unfold chartDomainProj
  rw [Matrix.mul_assoc, hQ, Matrix.mul_zero]

set_option maxHeartbeats 1600000 in
/-- **At two different places the domain of the chart is zero.** -/
theorem chartDomain_eq_bot_of_points_ne {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (i j : Cs.X centreSortJ) {g g' : (shoreFamily M).Tup bundleSort}
    (hi : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g)
    (hj : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e j g') (hne : g ≠ g') :
    chartDomain M xfer roots conj keep positive d lxfer hpc R e i j = ⊥ := by
  unfold chartDomain
  rw [chartDomainProj_eq_zero_of_points_ne M xfer roots conj keep positive d lxfer hpc R hc he i j hi hj hne]
  ext a
  simp

set_option maxHeartbeats 1600000 in
/-- **The two places are one place** (Lemma 15.72, Step 8): if, under `e`, the summands numbered `i` and `j` lie in
the lifts at the points `g` and `g′` of `𝒪`, and the chart of an operator `G` cut by `e` is not zero on the part of
`e (𝒩 ⊗ 𝖠₀^♮)` at the two summands, then `g = g′`. -/
theorem cutSummand_points_eq_of_active {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (i j : Cs.X centreSortJ) {g g' : (shoreFamily M).Tup bundleSort}
    (hi : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g)
    (hj : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e j g')
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ}
    (hact : ∃ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a ≠ 0) :
    g = g' := by
  by_contra hne
  obtain ⟨a, ha, hne0⟩ := hact
  rw [chartDomain_eq_bot_of_points_ne M xfer roots conj keep positive d lxfer hpc R hc he i j hi hj hne,
    Submodule.mem_bot] at ha
  rw [ha, map_zero] at hne0
  exact hne0 rfl

end Bundle

end SymPlGH.Paper.Section15Steps
