module

public import SymPlGH.Paper.Section15PiecesChartDomainDagger
public import SymPlGH.Paper.Section15CentreZeroAlgNatural

/-!
# The numbered summands of the grade-zero algebra are orthogonal projections (Lemma 15.72, Step 8)

On `𝒩 ⊗ 𝔄̲` the numbered summands `𝔭_i` of the grade-zero algebra are orthogonal projections, pairwise orthogonal and
adding up to the identity (`zeroAlgSummand_mul`, `zeroAlgSummand_sum`), and they commute with the left action of `𝒩`
(`zeroAlgLeft_summand_comm`). For a central projection `e` of `𝒩` the cut `(L_e ⊗ 1) 𝔭_i` of a summand is an
orthogonal projection (`zeroAlgFirstCut_idem`, `zeroAlgFirstCut_herm`), and so is the summand `𝔭_j` carried past a
copy of `𝔄̲` by the passage of `𝒩` (`zeroAlgAfter_idem`, `zeroAlgAfter_herm`).

Paper: Lemma 15.72 (Step 8, the calculus of the lifts: the decomposition of the bundle of `𝔄` by the bundle of the
centre at the wire numbered `i` is the multiplication by a central idempotent `𝔭_i`).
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

section ChartDomainLaws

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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The numbered summands are pairwise orthogonal projections.** -/
theorem zeroAlgSummand_mul (i i' : Cs.X centreSortJ) :
    zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i *
        zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i' =
      if i = i' then zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i else 0 :=
  R.openedProj_mul (centreZeroAlgActF_placeAction M xfer roots conj keep positive d lxfer hpc) i i'

/-- **The numbered summands add up to the identity.** -/
theorem zeroAlgSummand_sum : ∑ i, zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i = 1 :=
  R.openedProj_sum (centreZeroAlgActF_placeAction M xfer roots conj keep positive d lxfer hpc)

/-- The left action of `z ∈ 𝒩` on `𝒩 ⊗ 𝔄̲`. -/
def zeroAlgLeft (z : Fin k → ℂ) : Matrix (Fin k × HA) (Fin k × HA) ℂ :=
  leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix HA HA ℂ)

/-- **The numbered summands commute with the left action of `𝒩`.** -/
theorem zeroAlgLeft_summand_comm (i : Cs.X centreSortJ) (z : Fin k → ℂ) :
    zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R z * zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i =
      zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i * zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R z := by
  unfold zeroAlgLeft zeroAlgSummand
  rw [R.openedProj_eq_placeReader (centreZeroAlgActF_placeAction M xfer roots conj keep positive d lxfer hpc) i]
  exact SymPlGH.Evaluation.Odd.Record.leftComm_of_left _ _
    (fun p a b y => SymPlGH.Even.Record.actionReader_left _ R.toSlotFrame.mul_assoc _ _ p a b y) z

theorem zeroAlgLeft_mul (z z' : Fin k → ℂ) :
    zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R (regAlgProd (frobRegAlg R) z z') =
      zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R z * zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R z' := by
  unfold zeroAlgLeft
  rw [leftMulR_regAlgProd _ (frobRegAlg_assoc R), ← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem zeroAlgLeft_conjTranspose (z : Fin k → ℂ) :
    (zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R z)ᴴ =
      zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R (regAlgStar (frobRegAlg R) z) := by
  unfold zeroAlgLeft
  rw [Matrix.conjTranspose_kronecker, frobRegAlg_leftMulR_adj R, Matrix.conjTranspose_one]

/-- **The cut `(L_e ⊗ 1) 𝔭_i` of a numbered summand by a central projection `e`.** -/
def zeroAlgFirstCut (e : Fin k → ℂ) (i : Cs.X centreSortJ) : Matrix (Fin k × HA) (Fin k × HA) ℂ :=
  zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e * zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i

theorem zeroAlgFirstCut_idem {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (i : Cs.X centreSortJ) :
    zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i *
        zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i =
      zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i := by
  unfold zeroAlgFirstCut
  have hc := zeroAlgLeft_summand_comm M xfer roots conj keep positive d lxfer hpc R i e
  have hee : zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e * zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e =
      zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e := by
    rw [← zeroAlgLeft_mul, he.2.1]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i), ← hc,
    Matrix.mul_assoc, zeroAlgSummand_idem, ← Matrix.mul_assoc, hee]

theorem zeroAlgFirstCut_herm {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (i : Cs.X centreSortJ) :
    (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i)ᴴ =
      zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i := by
  unfold zeroAlgFirstCut
  rw [Matrix.conjTranspose_mul, zeroAlgSummand_herm, zeroAlgLeft_conjTranspose, he.2.2,
    ← zeroAlgLeft_summand_comm]

/-- **The numbered summand `𝔭_j` carried past a copy of `𝔄̲`** by the passage of `𝒩` through `𝔄̲`. -/
def zeroAlgAfter (j : Cs.X centreSortJ) :
    Matrix ((Fin k × (gradeZeroAlgBundle M xfer roots conj keep positive d hpc).L) × HA)
      ((Fin k × (gradeZeroAlgBundle M xfer roots conj keep positive d hpc).L) × HA) ℂ :=
  afterBundle R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)
    (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j)

theorem zeroAlgAfter_idem (j : Cs.X centreSortJ) :
    zeroAlgAfter M xfer roots conj keep positive d lxfer hpc R j *
        zeroAlgAfter M xfer roots conj keep positive d lxfer hpc R j =
      zeroAlgAfter M xfer roots conj keep positive d lxfer hpc R j := by
  unfold zeroAlgAfter
  rw [← afterBundle_mul, zeroAlgSummand_idem]

theorem zeroAlgAfter_herm (j : Cs.X centreSortJ) :
    (zeroAlgAfter M xfer roots conj keep positive d lxfer hpc R j)ᴴ =
      zeroAlgAfter M xfer roots conj keep positive d lxfer hpc R j := by
  unfold zeroAlgAfter
  rw [afterBundle_conjTranspose, zeroAlgSummand_herm]


set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => (gradeZeroAlgBundle M xfer roots conj keep positive d hpc).L

theorem kron_one_assoc_gt {A B Cc : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype Cc]
    [DecidableEq Cc] (X : Matrix B B ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ X) ⊗ₖ (1 : Matrix Cc Cc ℂ) =
      ((1 : Matrix A A ℂ) ⊗ₖ (X ⊗ₖ (1 : Matrix Cc Cc ℂ))).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp only [kronecker_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply]
  ring

theorem one_kron_sub_mul_gt {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {T : Type}
    [Fintype T] [DecidableEq T] (X Y : Matrix (B × T) (B × T) ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        ((1 : Matrix A A ℂ) ⊗ₖ Y).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      ((1 : Matrix A A ℂ) ⊗ₖ (X * Y)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- An operator `L ⊗ 1` on the first factor passes an operator carried past a strand, when the passage carries `L`
across and `L ⊗ 1` commutes with the carried operator. -/
theorem carried_comm_gt {A K T : Type} [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K] [Fintype T]
    [DecidableEq T] (c : Matrix (A × K) (K × A) ℂ) (hu1 : cᴴ * c = 1) (hu2 : c * cᴴ = 1) (L : Matrix K K ℂ)
    (X : Matrix (K × T) (K × T) ℂ) (hc : c * (L ⊗ₖ (1 : Matrix A A ℂ)) = ((1 : Matrix A A ℂ) ⊗ₖ L) * c)
    (hX : (L ⊗ₖ (1 : Matrix T T ℂ)) * X = X * (L ⊗ₖ (1 : Matrix T T ℂ))) :
    ((L ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) *
        ((cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _)
          (Equiv.prodAssoc _ _ _) * (c ⊗ₖ (1 : Matrix T T ℂ))) =
      ((cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _)
          (Equiv.prodAssoc _ _ _) * (c ⊗ₖ (1 : Matrix T T ℂ))) *
        ((L ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) := by
  have h1 : (L ⊗ₖ (1 : Matrix A A ℂ)) * cᴴ = cᴴ * ((1 : Matrix A A ℂ) ⊗ₖ L) := by
    calc (L ⊗ₖ (1 : Matrix A A ℂ)) * cᴴ = cᴴ * c * (L ⊗ₖ (1 : Matrix A A ℂ)) * cᴴ := by rw [hu1, Matrix.one_mul]
      _ = cᴴ * ((1 : Matrix A A ℂ) ⊗ₖ L) * c * cᴴ := by rw [Matrix.mul_assoc cᴴ c, hc, ← Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_assoc _ c, hu2, Matrix.mul_one]
  have hmid : (((1 : Matrix A A ℂ) ⊗ₖ L) ⊗ₖ (1 : Matrix T T ℂ)) *
      ((1 : Matrix A A ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      ((1 : Matrix A A ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
      (((1 : Matrix A A ℂ) ⊗ₖ L) ⊗ₖ (1 : Matrix T T ℂ)) := by
    rw [kron_one_assoc_gt, one_kron_sub_mul_gt, one_kron_sub_mul_gt, hX]
  have hk1 : ((L ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) =
      (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (((1 : Matrix A A ℂ) ⊗ₖ L) ⊗ₖ (1 : Matrix T T ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h1]
  have hk2 : (((1 : Matrix A A ℂ) ⊗ₖ L) ⊗ₖ (1 : Matrix T T ℂ)) * (c ⊗ₖ (1 : Matrix T T ℂ)) =
      (c ⊗ₖ (1 : Matrix T T ℂ)) * ((L ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hc]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hk1, Matrix.mul_assoc _ (((1 : Matrix A A ℂ) ⊗ₖ L) ⊗ₖ _), hmid,
    Matrix.mul_assoc, Matrix.mul_assoc, hk2]
  simp only [Matrix.mul_assoc]

set_option maxHeartbeats 1600000 in
/-- **The left action of a central projection `e` passes the summand carried past `𝔄̲`**, when the passage of `𝒩`
through `𝔄̲` carries the left action of `e` to its action on the other side (the two actions of `e` agree on the lift
of `𝔄`). -/
theorem zeroAlgLeft_comm_after {e : Fin k → ℂ}
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix LA LA ℂ)) =
      HMul.hMul ((1 : Matrix LA LA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (j : Cs.X centreSortJ) :
    HMul.hMul (zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ (1 : Matrix HA HA ℂ))
        (zeroAlgAfter M xfer roots conj keep positive d lxfer hpc R j) =
      HMul.hMul (zeroAlgAfter M xfer roots conj keep positive d lxfer hpc R j)
        (zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ (1 : Matrix HA HA ℂ)) :=
  carried_comm_gt _ (bundleObjectPass_unitary R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)).1
    (bundleObjectPass_unitary R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)).2 _ _ he
    (zeroAlgLeft_summand_comm M xfer roots conj keep positive d lxfer hpc R j e)

/-- **The two numbered summands cut by `e` form an orthogonal projection** on `(𝒩 ⊗ 𝔄̲) ⊗ 𝔄̲`, for a central
projection `e` whose two actions agree on the lift of `𝔄`. -/
theorem zeroAlgPairCut_idem_herm {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix LA LA ℂ)) =
      HMul.hMul ((1 : Matrix LA LA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (i j : Cs.X centreSortJ) :
    zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j *
        zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j =
      zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j ∧
    (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j)ᴴ =
      zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j := by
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
  have hFF : F * F = F := by
    rw [← Matrix.mul_kronecker_mul, zeroAlgFirstCut_idem M xfer roots conj keep positive d lxfer hpc R hc,
      Matrix.mul_one]
  have hFh : Fᴴ = F := by
    rw [Matrix.conjTranspose_kronecker, zeroAlgFirstCut_herm M xfer roots conj keep positive d lxfer hpc R hc,
      Matrix.conjTranspose_one]
  have hAA := zeroAlgAfter_idem M xfer roots conj keep positive d lxfer hpc R j
  have hAh := zeroAlgAfter_herm M xfer roots conj keep positive d lxfer hpc R j
  rw [hPC]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, ← hFA, Matrix.mul_assoc, hAA, ← Matrix.mul_assoc, hFF]
  · rw [Matrix.conjTranspose_mul, hAh, hFh, hFA]

end ChartDomainLaws

end SymPlGH.Paper.Section15Steps
