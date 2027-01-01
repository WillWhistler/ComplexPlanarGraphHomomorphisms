module

public import SymPlGH.Paper.Section15PiecesChartDomainScalarBalanceAssembly
public import SymPlGH.Paper.Section15StepsBundlesTheta
public import SymPlGH.Paper.Section15StepsBundlesEqualRealisable

/-!
# The two numbered summands at one point lie in the balanced part (Lemma 15.72, Step 8)

When, under `e`, both numbered summands lie in the lift at one point `g₀` of `𝒪` (both actions of `α ∈ 𝒪` are the
multiplication by `α g₀` on them, `CutSummandAtPoint`), the cut pair `Q` is fixed by the balance `1 ⊗ U U^*`:
`Q ((1 ⊗ r(α)) ⊗ l(β)) = α g₀ β g₀ Q`, and the balance is `Σ_g r(e_g) ⊗ l(e_g)`. So the domain projection of the
chart is an orthogonal projection, and the dimension of the domain is the trace of `Q`, the full product of the two
summands.

* `CutSummandAtPoint`; `zeroAlgPairCut_eq_after`: `Q = (𝔭_j L_e)^{after} ((L_e ⊗ 1) 𝔭_i ⊗ 1)`;
* `zeroAlgPairCut_contained_of_point`: **`hin`**; `chartDomainProj_proj_of_point`.

Paper: Lemma 15.72 (Step 8: the product over `𝒩` of the two numbered summands, cut by `e`, lies wholly in the part
where the labels are equal).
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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WU" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgU M xfer roots conj keep positive d hpc)

/-- **A numbered summand, cut by `e`, lies in the lift at the point `g₀` of `𝒪`**: on it both actions of every
`α ∈ 𝒪` are the multiplication by `α g₀` (the print, Step 8: under `e` each numbered summand lies in the lift at one
place, where the labels are the entries of the list). -/
def CutSummandAtPoint (e : Fin k → ℂ) (i : Cs.X centreSortJ) (g₀ : (shoreFamily M).Tup bundleSort) : Prop :=
  ∀ α : (shoreFamily M).Tup bundleSort → ℂ,
    HMul.hMul (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i)
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimL M xfer roots conj keep positive d hpc α) =
      α g₀ • zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ∧
    HMul.hMul (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i)
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimR M xfer roots conj keep positive d hpc α) =
      α g₀ • zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i

set_option maxHeartbeats 1600000 in
/-- The cut by `e` on `𝒩`, carried past `𝔄̲`, is the cut by `e` beside `𝔄̲` (the two actions of `e` agree). -/
theorem afterBundle_zeroAlgLeft {e : Fin k → ℂ}
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))) :
    afterBundle R (BA) (zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e) =
      zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ (1 : Matrix HA HA ℂ) := by
  have hu := bundleObjectPass_unitary R (BA)
  unfold afterBundle zeroAlgLeft
  rw [← kron_one_assoc_gt, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc,
    ← he, ← Matrix.mul_assoc, hu.1, Matrix.one_mul, Matrix.mul_one]

set_option maxHeartbeats 1600000 in
/-- The left action of `𝒪` on the second factor, carried past `𝔄̲`, is itself. -/
theorem afterBundle_one_kron (l : Matrix HA HA ℂ) :
    afterBundle R (BA) ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ l) =
      (1 : Matrix (Fin k × HA) (Fin k × HA) ℂ) ⊗ₖ l := by
  have hu := bundleObjectPass_unitary R (BA)
  unfold afterBundle
  rw [← one_one_kron_assoc_right, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hu.1,
    Matrix.one_mul, Matrix.mul_one]

theorem afterBundle_smul_gt (c : ℂ) (X : Matrix (Fin k × HA) (Fin k × HA) ℂ) :
    afterBundle R (BA) (c • X) = c • afterBundle R (BA) X := by
  unfold afterBundle
  rw [Matrix.kronecker_smul]
  rw [show (c • ((1 : Matrix (BA).L (BA).L ℂ) ⊗ₖ X)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
    c • ((1 : Matrix (BA).L (BA).L ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) from rfl,
    Matrix.mul_smul, Matrix.smul_mul]

set_option maxHeartbeats 1600000 in
/-- **The cut pair is the second cut summand carried past the first, after the first**. -/
theorem zeroAlgPairCut_eq_after {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (i j : Cs.X centreSortJ) :
    zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j =
      afterBundle R (BA) (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e j) *
        (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ⊗ₖ (1 : Matrix HA HA ℂ)) := by
  set F := zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ⊗ₖ (1 : Matrix HA HA ℂ)
  set A := zeroAlgAfter M xfer roots conj keep positive d lxfer hpc R j
  have hPC : zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j = F * A := rfl
  have hFA : F * A = A * F := by
    have e1 : F = (zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ (1 : Matrix HA HA ℂ)) *
        (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i ⊗ₖ (1 : Matrix HA HA ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]; rfl
    have hs := zeroAlgSummand_comm_afterBundle M xfer roots conj keep positive d lxfer hpc R i j
    have hl := zeroAlgLeft_comm_after M xfer roots conj keep positive d lxfer hpc R he j
    rw [e1, Matrix.mul_assoc, show (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i ⊗ₖ
      (1 : Matrix HA HA ℂ)) * A = A * (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i ⊗ₖ
      (1 : Matrix HA HA ℂ)) from hs, ← Matrix.mul_assoc, hl, Matrix.mul_assoc]
  have hLF : (zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ (1 : Matrix HA HA ℂ)) * F = F := by
    have h0 : zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e *
        zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i =
        zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i := by
      unfold zeroAlgFirstCut
      rw [← Matrix.mul_assoc, ← zeroAlgLeft_mul, hc.2.1]
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, h0]
  have hJ : zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j * zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e =
      zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e j := by
    unfold zeroAlgFirstCut
    rw [zeroAlgLeft_summand_comm]
  rw [hPC, hFA, ← hLF, ← Matrix.mul_assoc, ← afterBundle_zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R he]
  change afterBundle R (BA) _ * afterBundle R (BA) _ * F = _
  rw [← afterBundle_mul, hJ, afterBundle_zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R he, hLF]

set_option maxHeartbeats 1600000 in
/-- On the cut pair of two summands at one point, `(1 ⊗ r(α)) ⊗ l(β)` acts as `α g₀ β g₀`. -/
theorem zeroAlgPairCut_mul_bal_term {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (i j : Cs.X centreSortJ) {g₀ : (shoreFamily M).Tup bundleSort}
    (hi : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g₀)
    (hj : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e j g₀)
    (α β : (shoreFamily M).Tup bundleSort → ℂ) :
    HMul.hMul (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j)
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimR M xfer roots conj keep positive d hpc α) ⊗ₖ
          zeroAlgBimL M xfer roots conj keep positive d hpc β) =
      (α g₀ * β g₀) • zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j := by
  rw [zeroAlgPairCut_eq_after M xfer roots conj keep positive d lxfer hpc R hc he i j]
  have hsplit : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimR M xfer roots conj keep positive d hpc α) ⊗ₖ
      zeroAlgBimL M xfer roots conj keep positive d hpc β =
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimR M xfer roots conj keep positive d hpc α) ⊗ₖ (1 : Matrix HA HA ℂ)) *
        ((1 : Matrix (Fin k × HA) (Fin k × HA) ℂ) ⊗ₖ zeroAlgBimL M xfer roots conj keep positive d hpc β) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hFr : (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ⊗ₖ (1 : Matrix HA HA ℂ)) *
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimR M xfer roots conj keep positive d hpc α) ⊗ₖ (1 : Matrix HA HA ℂ)) =
      α g₀ • (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ⊗ₖ (1 : Matrix HA HA ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, (hi α).2, Matrix.smul_kronecker]
  have hFl : (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ⊗ₖ (1 : Matrix HA HA ℂ)) *
      ((1 : Matrix (Fin k × HA) (Fin k × HA) ℂ) ⊗ₖ zeroAlgBimL M xfer roots conj keep positive d hpc β) =
      ((1 : Matrix (Fin k × HA) (Fin k × HA) ℂ) ⊗ₖ zeroAlgBimL M xfer roots conj keep positive d hpc β) *
        (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ⊗ₖ (1 : Matrix HA HA ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have hAl : afterBundle R (BA) (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e j) *
      ((1 : Matrix (Fin k × HA) (Fin k × HA) ℂ) ⊗ₖ zeroAlgBimL M xfer roots conj keep positive d hpc β) =
      β g₀ • afterBundle R (BA) (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e j) := by
    rw [← afterBundle_one_kron M xfer roots conj keep positive d lxfer hpc R, ← afterBundle_mul, (hj β).1,
      afterBundle_smul_gt]
  rw [hsplit, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ ((1 : Matrix (Fin k × HA) (Fin k × HA) ℂ) ⊗ₖ _), hFr,
    Matrix.smul_mul, hFl, Matrix.mul_smul, ← Matrix.mul_assoc, hAl, Matrix.smul_mul, smul_smul, mul_comm]

theorem coUnit_bundleSort (a b : (shoreFamily M).Tup bundleSort) :
    coUnit ((shoreFamily M).frameMul bundleSort) ((shoreFamily M).frameUnit bundleSort) (a, b) =
      if a = b then 1 else 0 := by
  have hM := shoreFamily_mixedLiteral M
  simp only [coUnit, frameMul_bundleSort hM, CodeFamily.frameUnit, mul_one]
  by_cases h : a = b
  · subst h
    simp only [and_self, if_true]
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : a = c
    · subst hc
      have h' : ¬ b = a := fun e => h e.symm
      simp [h']
    · simp [hc]

/-- The counit of `𝒪` at a pair, against the indicators of a point, is the indicator of the diagonal pair. -/
theorem coUnit_bundleSort_diag (g : (shoreFamily M).Tup bundleSort)
    (p : (shoreFamily M).Tup bundleSort × (shoreFamily M).Tup bundleSort) :
    coUnit ((shoreFamily M).frameMul bundleSort) ((shoreFamily M).frameUnit bundleSort) p *
        ((Pi.single p.1 1 : (shoreFamily M).Tup bundleSort → ℂ) g * (Pi.single p.2 1 : (shoreFamily M).Tup bundleSort → ℂ) g) =
      if p = (g, g) then 1 else 0 := by
  obtain ⟨a, b⟩ := p
  rw [coUnit_bundleSort M a b]
  simp only [Pi.single_apply, Prod.mk.injEq]
  by_cases ha : g = a
  · subst ha
    by_cases hb : g = b
    · subst hb
      simp
    · have hb' : ¬ b = g := fun e => hb e.symm
      simp [hb, hb']
  · have ha' : ¬ a = g := fun e => ha e.symm
    simp [ha, ha']

set_option maxHeartbeats 1600000 in
/-- **The cut pair of two summands at one point lies in the balanced part** (the print, Step 8, the third step:
the product of the two numbered summands, cut by `e`, lies wholly where the labels are equal). This is `hin` of
`chartDomainProj_proj_of_contained`. -/
theorem zeroAlgPairCut_contained_of_point {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (i j : Cs.X centreSortJ) {g₀ : (shoreFamily M).Tup bundleSort}
    (hi : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g₀)
    (hj : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e j g₀) :
    (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) *
        (WU * (WU)ᴴ) =
      (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) := by
  have hW := oneKron_zeroAlgU_balance M xfer roots conj keep positive d hpc (k := k)
  set QS := (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
    (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc)
  have hterm : ∀ p : (shoreFamily M).Tup bundleSort × (shoreFamily M).Tup bundleSort,
      QS * (coUnit ((shoreFamily M).frameMul bundleSort) ((shoreFamily M).frameUnit bundleSort) p •
        ((((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimR M xfer roots conj keep positive d hpc (Pi.single p.1 1)) ⊗ₖ
          zeroAlgBimL M xfer roots conj keep positive d hpc (Pi.single p.2 1)).submatrix
            (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc))) =
      (coUnit ((shoreFamily M).frameMul bundleSort) ((shoreFamily M).frameUnit bundleSort) p *
        ((Pi.single p.1 1 : (shoreFamily M).Tup bundleSort → ℂ) g₀ * (Pi.single p.2 1 : (shoreFamily M).Tup bundleSort → ℂ) g₀)) • QS := by
    intro p
    rw [Matrix.mul_smul, Matrix.submatrix_mul_equiv,
      zeroAlgPairCut_mul_bal_term M xfer roots conj keep positive d lxfer hpc R hc he i j hi hj]
    ext a b
    simp only [QS, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, mul_assoc]
  rw [hW, Finset.mul_sum, Finset.sum_congr rfl fun p _ => hterm p, ← Finset.sum_smul]
  simp only [coUnit_bundleSort_diag M g₀, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_smul]

set_option maxHeartbeats 1600000 in
/-- **The domain projection of the chart is an orthogonal projection, and the dimension of the domain is the trace of
the cut pair**, for two numbered summands that lie, under `e`, at one point of `𝒪`. -/
theorem chartDomainProj_proj_of_point {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (i j : Cs.X centreSortJ) {g₀ : (shoreFamily M).Tup bundleSort}
    (hi : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g₀)
    (hj : CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e j g₀) :
    chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j *
        chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j =
      chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j ∧
    (chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j)ᴴ =
      chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j ∧
    (Module.finrank ℂ (chartDomain M xfer roots conj keep positive d lxfer hpc R e i j) : ℂ) =
      Matrix.trace (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j) :=
  chartDomainProj_proj_of_contained M xfer roots conj keep positive d lxfer hpc R hc he i j
    (zeroAlgPairCut_contained_of_point M xfer roots conj keep positive d lxfer hpc R hc he i j hi hj)

end Bundle

end SymPlGH.Paper.Section15Steps
