module

public import SymPlGH.Paper.Section15PiecesChartDomainScalarBalancePlace

/-!
# A numbered summand at `e` lies at one point of `𝒪` (Lemma 15.72, Step 8)

The place projections `1 ⊗ r(e_g)` of `𝒪 = 𝒞_L ⊗ 𝒞_R` on `𝒩 ⊗ 𝔄̲` are orthogonal idempotents with the sum `1`, and
they commute with every numbered summand (`zeroAlgSummand_comm_bimR`). So a cut summand `(L_e ⊗ 1) 𝔭_i` that none of
them splits lies under exactly one of them, at a point `g₀`; with the agreement of the two actions of `𝒪` on it, it
lies at the point `g₀` in the sense of `CutSummandAtPoint`.

* `zeroAlgBimR_sum`, `zeroAlgBimR_points_sum`, `zeroAlgBimR_points_mul`: the place projections;
* `cutSummandAtPoint_of_unsplit`.

Paper: Lemma 15.72 (Step 8: under `e` each numbered summand lies in the lift at one place).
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
local notation "rA" => zeroAlgBimR M xfer roots conj keep positive d hpc

/-- The right action of `𝒪` on `𝔄̲` is additive. -/
theorem zeroAlgBimR_add (α β : (shoreFamily M).Tup bundleSort → ℂ) : rA (α + β) = rA α + rA β := by
  kernel_exact (BA).base.Λ.bim.r_add α β

theorem zeroAlgBimR_smul (c : ℂ) (α : (shoreFamily M).Tup bundleSort → ℂ) : rA (c • α) = c • rA α := by
  kernel_exact (BA).base.Λ.bim.r_smul c α

theorem zeroAlgBimR_unit : rA ((shoreFamily M).frameUnit bundleSort) = 1 := by
  kernel_exact (BA).base.Λ.bim.r_unit

theorem zeroAlgBimR_mul (α β : (shoreFamily M).Tup bundleSort → ℂ) :
    rA (SymPlGH.Evaluation.Odd.Codes.prodVec ((shoreFamily M).frameMul bundleSort) α β) = rA β * rA α := by
  kernel_exact (BA).base.Λ.bim.r_mul α β

theorem zeroAlgBimR_sum (α : (shoreFamily M).Tup bundleSort → ℂ) :
    rA α = ∑ g, α g • rA (Pi.single g 1) := by
  have hα : α = ∑ g, α g • (Pi.single g 1 : (shoreFamily M).Tup bundleSort → ℂ) := by
    funext z; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hα]
  let f : ((shoreFamily M).Tup bundleSort → ℂ) →+ Matrix (zeroAlgCode M xfer roots conj keep positive d hpc).H
      (zeroAlgCode M xfer roots conj keep positive d hpc).H ℂ :=
    AddMonoidHom.mk' rA (zeroAlgBimR_add M xfer roots conj keep positive d hpc)
  have hs : rA (∑ g, α g • (Pi.single g 1 : (shoreFamily M).Tup bundleSort → ℂ)) =
      ∑ g, rA (α g • (Pi.single g 1 : (shoreFamily M).Tup bundleSort → ℂ)) := by
    kernel_exact map_sum f (fun g => α g • (Pi.single g 1 : (shoreFamily M).Tup bundleSort → ℂ)) Finset.univ
  rw [hs]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact zeroAlgBimR_smul M xfer roots conj keep positive d hpc _ _

theorem zeroAlgBimR_points_sum : ∑ g, rA (Pi.single g 1) = 1 := by
  have h := zeroAlgBimR_sum M xfer roots conj keep positive d hpc ((shoreFamily M).frameUnit bundleSort)
  rw [zeroAlgBimR_unit] at h
  rw [h]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [CodeFamily.frameUnit]

theorem zeroAlgBimR_points_mul (g g' : (shoreFamily M).Tup bundleSort) :
    rA (Pi.single g 1) * rA (Pi.single g' 1) = if g = g' then rA (Pi.single g 1) else 0 := by
  rw [← zeroAlgBimR_mul]
  have hM := shoreFamily_mixedLiteral M
  have e : SymPlGH.Evaluation.Odd.Codes.prodVec ((shoreFamily M).frameMul bundleSort)
      (Pi.single g' 1 : (shoreFamily M).Tup bundleSort → ℂ) (Pi.single g 1) =
      if g = g' then Pi.single g 1 else 0 := by
    have h := frameProd_bundleSort hM (Pi.single g' 1 : (shoreFamily M).Tup bundleSort → ℂ) (Pi.single g 1)
    change (shoreFamily M).frameProd bundleSort _ _ = _
    rw [h]
    funext z
    by_cases hg : g = g'
    · subst hg; by_cases hz : z = g <;> simp [Pi.single_apply, hz]
    · rw [if_neg hg]
      by_cases hz : z = g
      · subst hz; simp [Pi.single_apply, hg]
      · simp [Pi.single_apply, hz]
  rw [e]
  split_ifs
  · rfl
  · have h0 := zeroAlgBimR_smul M xfer roots conj keep positive d hpc 0 0
    rw [zero_smul, zero_smul] at h0
    exact h0

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option maxHeartbeats 1600000 in
/-- **A cut summand that the place projections do not split lies at one point of `𝒪`**: if every `1 ⊗ r(e_g)`
cuts it to `0` or to itself, and the two actions of `𝒪` agree on it, it lies at one point (`CutSummandAtPoint`).
The first input is the minimality of the graded-simple summand among the ideals of the places (the print, Step 8:
a graded-simple summand lies in one of the lifts at the places); the second is (11c) at a place. -/
theorem cutSummandAtPoint_of_unsplit {e : Fin k → ℂ} (i : Cs.X centreSortJ)
    (hF : zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ≠ 0)
    (hmin : ∀ g : (shoreFamily M).Tup bundleSort,
      HMul.hMul (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i)
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ rA (Pi.single g 1)) = 0 ∨
        HMul.hMul (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i)
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ rA (Pi.single g 1)) =
          zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i)
    (hlr : ∀ α : (shoreFamily M).Tup bundleSort → ℂ,
      HMul.hMul (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i)
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimL M xfer roots conj keep positive d hpc α) =
        HMul.hMul (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i)
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ rA α)) :
    ∃ g₀, CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g₀ := by
  set F := zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i
  have hsum : ∑ g, HMul.hMul F ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ rA (Pi.single g 1)) = F := by
    rw [← Finset.mul_sum, ← gt_kron_sum, zeroAlgBimR_points_sum, Matrix.one_kronecker_one, Matrix.mul_one]
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, HMul.hMul F ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ rA (Pi.single g₀ 1)) = F := by
    by_contra hno
    push_neg at hno
    apply hF
    rw [← hsum]
    exact Finset.sum_eq_zero fun g _ => (hmin g).resolve_right (hno g)
  have hpt : ∀ g, HMul.hMul F ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ rA (Pi.single g 1)) = if g = g₀ then F else 0 := by
    intro g
    split_ifs with hg
    · rw [hg, hg₀]
    · rw [← hg₀, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, zeroAlgBimR_points_mul,
        if_neg (Ne.symm hg), Matrix.kronecker_zero, Matrix.mul_zero]
  have hR : ∀ α, HMul.hMul F ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ rA α) = α g₀ • F := by
    intro α
    rw [zeroAlgBimR_sum M xfer roots conj keep positive d hpc α, gt_kron_sum, Finset.mul_sum]
    simp only [Matrix.kronecker_smul, Matrix.mul_smul, hpt, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  exact ⟨g₀, fun α => ⟨(hlr α).trans (hR α), hR α⟩⟩

end Bundle

end SymPlGH.Paper.Section15Steps
