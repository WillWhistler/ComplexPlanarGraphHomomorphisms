module

public import SymPlGH.Paper.Section15PiecesChartDomainScalarBalanceLeft

/-!
# The two numbered summands preserve the balance over `𝒪` (Lemma 15.72, Step 8)

On `(𝒩 ⊗ 𝔄̲) ⊗ 𝔄̲` the cut pair `Q = ((L_e ⊗ 1) 𝔭_i ⊗ 1) · 𝔭_j^{after}` commutes with `(1 ⊗ r(α)) ⊗ l(β)` for all
`α, β ∈ 𝒪` when `𝔭_i` is right `𝒪`-linear (`zeroAlgSummand_comm_bimR`), `𝔭_j` is left `𝒪`-linear, and the passage of
`𝒩` through `𝔄̲` carries `r(α)` across. Hence it commutes with the balance `1 ⊗ U U^*`, and the domain projection of
the chart is an orthogonal projection whose trace is the dimension of the chart domain.

* `after_comm_right_left`: an operator carried past a strand commutes with `(1 ⊗ r) ⊗ l`;
* `zeroAlgPairCut_comm_bal_term`, `zeroAlgPairCut_split_comm_balance`: **the balance**;
* `chartDomainProj_proj_of_central`, `chartDomain_finrank_eq_trace_of_central`.

Paper: Lemma 15.72 (Step 8: the part of `𝖠₀^♮` at two numbered summands, cut by `e`).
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

section Generic

variable {K A T : Type} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]

theorem kron_one_one_assoc_right (r : Matrix A A ℂ) :
    (r ⊗ₖ (1 : Matrix K K ℂ)) ⊗ₖ (1 : Matrix T T ℂ) =
      (r ⊗ₖ (1 : Matrix (K × T) (K × T) ℂ)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp only [kronecker_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem one_one_kron_assoc_right (l : Matrix T T ℂ) :
    (1 : Matrix (A × K) (A × K) ℂ) ⊗ₖ l =
      ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix K K ℂ) ⊗ₖ l)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp only [kronecker_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- **An operator carried past a strand commutes with `(1 ⊗ r) ⊗ l`**, when the passage carries `r` across and the
operator commutes with `1 ⊗ l`. -/
theorem after_comm_right_left (c : Matrix (A × K) (K × A) ℂ) (hu1 : cᴴ * c = 1) (hu2 : c * cᴴ = 1)
    (X : Matrix (K × T) (K × T) ℂ) (r : Matrix A A ℂ) (l : Matrix T T ℂ)
    (hc : c * ((1 : Matrix K K ℂ) ⊗ₖ r) = (r ⊗ₖ (1 : Matrix K K ℂ)) * c)
    (hX : X * ((1 : Matrix K K ℂ) ⊗ₖ l) = ((1 : Matrix K K ℂ) ⊗ₖ l) * X) :
    ((cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _)
        (Equiv.prodAssoc _ _ _) * (c ⊗ₖ (1 : Matrix T T ℂ))) *
        (((1 : Matrix K K ℂ) ⊗ₖ r) ⊗ₖ l) =
      (((1 : Matrix K K ℂ) ⊗ₖ r) ⊗ₖ l) *
        ((cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _)
          (Equiv.prodAssoc _ _ _) * (c ⊗ₖ (1 : Matrix T T ℂ))) := by
  set Mid := ((1 : Matrix A A ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc A K T) (Equiv.prodAssoc A K T)
  have hcs : cᴴ * (r ⊗ₖ (1 : Matrix K K ℂ)) = ((1 : Matrix K K ℂ) ⊗ₖ r) * cᴴ := by
    calc cᴴ * (r ⊗ₖ (1 : Matrix K K ℂ)) = cᴴ * (r ⊗ₖ (1 : Matrix K K ℂ)) * (c * cᴴ) := by rw [hu2, Matrix.mul_one]
      _ = cᴴ * ((r ⊗ₖ (1 : Matrix K K ℂ)) * c) * cᴴ := by simp only [Matrix.mul_assoc]
      _ = cᴴ * c * ((1 : Matrix K K ℂ) ⊗ₖ r) * cᴴ := by rw [← hc]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu1, Matrix.one_mul]
  have hsplit : ((1 : Matrix K K ℂ) ⊗ₖ r) ⊗ₖ l =
      (((1 : Matrix K K ℂ) ⊗ₖ r) ⊗ₖ (1 : Matrix T T ℂ)) * ((1 : Matrix (K × A) (K × A) ℂ) ⊗ₖ l) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hsplit' : ((1 : Matrix K K ℂ) ⊗ₖ r) ⊗ₖ l =
      ((1 : Matrix (K × A) (K × A) ℂ) ⊗ₖ l) * (((1 : Matrix K K ℂ) ⊗ₖ r) ⊗ₖ (1 : Matrix T T ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  -- the right action `r`
  have hR1 : (c ⊗ₖ (1 : Matrix T T ℂ)) * (((1 : Matrix K K ℂ) ⊗ₖ r) ⊗ₖ (1 : Matrix T T ℂ)) =
      ((r ⊗ₖ (1 : Matrix K K ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) * (c ⊗ₖ (1 : Matrix T T ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hc]
  have hR2 : Mid * ((r ⊗ₖ (1 : Matrix K K ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) =
      ((r ⊗ₖ (1 : Matrix K K ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) * Mid := by
    rw [kron_one_one_assoc_right, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have hR3 : (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((r ⊗ₖ (1 : Matrix K K ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) =
      (((1 : Matrix K K ℂ) ⊗ₖ r) ⊗ₖ (1 : Matrix T T ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hcs]
  -- the left action `l`
  have hL1 : (c ⊗ₖ (1 : Matrix T T ℂ)) * ((1 : Matrix (K × A) (K × A) ℂ) ⊗ₖ l) =
      ((1 : Matrix (A × K) (A × K) ℂ) ⊗ₖ l) * (c ⊗ₖ (1 : Matrix T T ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have hL2 : Mid * ((1 : Matrix (A × K) (A × K) ℂ) ⊗ₖ l) = ((1 : Matrix (A × K) (A × K) ℂ) ⊗ₖ l) * Mid := by
    rw [one_one_kron_assoc_right, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hX]
  have hL3 : (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((1 : Matrix (A × K) (A × K) ℂ) ⊗ₖ l) =
      ((1 : Matrix (K × A) (K × A) ℂ) ⊗ₖ l) * (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have hAR : ((cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * Mid * (c ⊗ₖ (1 : Matrix T T ℂ))) * (((1 : Matrix K K ℂ) ⊗ₖ r) ⊗ₖ (1 : Matrix T T ℂ)) =
      (((1 : Matrix K K ℂ) ⊗ₖ r) ⊗ₖ (1 : Matrix T T ℂ)) * ((cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * Mid * (c ⊗ₖ (1 : Matrix T T ℂ))) := by
    calc ((cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * Mid * (c ⊗ₖ (1 : Matrix T T ℂ))) * (((1 : Matrix K K ℂ) ⊗ₖ r) ⊗ₖ (1 : Matrix T T ℂ))
        = (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (Mid * ((c ⊗ₖ (1 : Matrix T T ℂ)) * (((1 : Matrix K K ℂ) ⊗ₖ r) ⊗ₖ (1 : Matrix T T ℂ)))) := by
          simp only [Matrix.mul_assoc]
      _ = (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (Mid * (((r ⊗ₖ (1 : Matrix K K ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) * (c ⊗ₖ (1 : Matrix T T ℂ)))) := by rw [hR1]
      _ = (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((Mid * ((r ⊗ₖ (1 : Matrix K K ℂ)) ⊗ₖ (1 : Matrix T T ℂ))) * (c ⊗ₖ (1 : Matrix T T ℂ))) := by
          simp only [Matrix.mul_assoc]
      _ = (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((((r ⊗ₖ (1 : Matrix K K ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) * Mid) * (c ⊗ₖ (1 : Matrix T T ℂ))) := by rw [hR2]
      _ = ((cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((r ⊗ₖ (1 : Matrix K K ℂ)) ⊗ₖ (1 : Matrix T T ℂ))) * (Mid * (c ⊗ₖ (1 : Matrix T T ℂ))) := by
          simp only [Matrix.mul_assoc]
      _ = ((((1 : Matrix K K ℂ) ⊗ₖ r) ⊗ₖ (1 : Matrix T T ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T T ℂ))) * (Mid * (c ⊗ₖ (1 : Matrix T T ℂ))) := by rw [hR3]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hAL : ((cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * Mid * (c ⊗ₖ (1 : Matrix T T ℂ))) * ((1 : Matrix (K × A) (K × A) ℂ) ⊗ₖ l) =
      ((1 : Matrix (K × A) (K × A) ℂ) ⊗ₖ l) * ((cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * Mid * (c ⊗ₖ (1 : Matrix T T ℂ))) := by
    calc ((cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * Mid * (c ⊗ₖ (1 : Matrix T T ℂ))) * ((1 : Matrix (K × A) (K × A) ℂ) ⊗ₖ l)
        = (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (Mid * ((c ⊗ₖ (1 : Matrix T T ℂ)) * ((1 : Matrix (K × A) (K × A) ℂ) ⊗ₖ l))) := by
          simp only [Matrix.mul_assoc]
      _ = (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (Mid * (((1 : Matrix (A × K) (A × K) ℂ) ⊗ₖ l) * (c ⊗ₖ (1 : Matrix T T ℂ)))) := by rw [hL1]
      _ = (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((Mid * ((1 : Matrix (A × K) (A × K) ℂ) ⊗ₖ l)) * (c ⊗ₖ (1 : Matrix T T ℂ))) := by
          simp only [Matrix.mul_assoc]
      _ = (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((((1 : Matrix (A × K) (A × K) ℂ) ⊗ₖ l) * Mid) * (c ⊗ₖ (1 : Matrix T T ℂ))) := by rw [hL2]
      _ = ((cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((1 : Matrix (A × K) (A × K) ℂ) ⊗ₖ l)) * (Mid * (c ⊗ₖ (1 : Matrix T T ℂ))) := by
          simp only [Matrix.mul_assoc]
      _ = (((1 : Matrix (K × A) (K × A) ℂ) ⊗ₖ l) * (cᴴ ⊗ₖ (1 : Matrix T T ℂ))) * (Mid * (c ⊗ₖ (1 : Matrix T T ℂ))) := by rw [hL3]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hsplit, ← Matrix.mul_assoc, hAR, Matrix.mul_assoc, hAL, ← Matrix.mul_assoc]

theorem one_kron_kron_reassoc (r : Matrix A A ℂ) (l : Matrix T T ℂ) :
    (1 : Matrix K K ℂ) ⊗ₖ (r ⊗ₖ l) =
      (((1 : Matrix K K ℂ) ⊗ₖ r) ⊗ₖ l).submatrix (Equiv.prodAssoc K A T).symm (Equiv.prodAssoc K A T).symm := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [kronecker_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply]
  ring

theorem trace_submatrix_equiv_gt {X Y : Type} [Fintype X] [Fintype Y] (A : Matrix X X ℂ) (e : Y ≃ X) :
    Matrix.trace (A.submatrix e e) = Matrix.trace A := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun x => A x x)

end Generic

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

/-- **The passage of `𝒩` through `𝔄̲` carries the right action of `𝒪` across** (the input N3 of the balance). -/
def PassCarriesRight : Prop :=
  ∀ α : (shoreFamily M).Tup bundleSort → ℂ,
    HMul.hMul (bundleObjectPass R (BA))
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimR M xfer roots conj keep positive d hpc α) =
      HMul.hMul (zeroAlgBimR M xfer roots conj keep positive d hpc α ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))
        (bundleObjectPass R (BA))

set_option maxHeartbeats 1600000 in
/-- **The cut pair commutes with `(1 ⊗ r(α)) ⊗ l(β)`.** -/
theorem zeroAlgPairCut_comm_bal_term (e : Fin k → ℂ) (i j : Cs.X centreSortJ)
    (hj : CentreLabelOCentral M xfer roots conj keep positive d lxfer hpc R j)
    (hN3 : PassCarriesRight M xfer roots conj keep positive d lxfer hpc R)
    (α β : (shoreFamily M).Tup bundleSort → ℂ) :
    HMul.hMul (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j)
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimR M xfer roots conj keep positive d hpc α) ⊗ₖ
          zeroAlgBimL M xfer roots conj keep positive d hpc β) =
      HMul.hMul (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimR M xfer roots conj keep positive d hpc α) ⊗ₖ
          zeroAlgBimL M xfer roots conj keep positive d hpc β)
        (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j) := by
  set Z := ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimR M xfer roots conj keep positive d hpc α) ⊗ₖ
    zeroAlgBimL M xfer roots conj keep positive d hpc β with hZ
  have hF : zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i *
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimR M xfer roots conj keep positive d hpc α) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimR M xfer roots conj keep positive d hpc α) *
        zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i := by
    have h1 : zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimR M xfer roots conj keep positive d hpc α) =
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimR M xfer roots conj keep positive d hpc α) *
          zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i :=
      zeroAlgSummand_comm_bimR M xfer roots conj keep positive d lxfer hpc R i α
    unfold zeroAlgFirstCut zeroAlgLeft
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
  have hFZ : (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ⊗ₖ
      (1 : Matrix (zeroAlgCode M xfer roots conj keep positive d hpc).H (zeroAlgCode M xfer roots conj keep positive d hpc).H ℂ)) * Z =
      Z * (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ⊗ₖ
      (1 : Matrix (zeroAlgCode M xfer roots conj keep positive d hpc).H (zeroAlgCode M xfer roots conj keep positive d hpc).H ℂ)) := by
    rw [hZ, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hF, Matrix.one_mul, Matrix.mul_one]
  have hu := bundleObjectPass_unitary R (BA)
  have hA := after_comm_right_left (bundleObjectPass R (BA)) hu.1 hu.2
    (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j)
    (zeroAlgBimR M xfer roots conj keep positive d hpc α) (zeroAlgBimL M xfer roots conj keep positive d hpc β)
    (hN3 α) (zeroAlgSummand_comm_bimL_of_central M xfer roots conj keep positive d lxfer hpc R j hj β)
  change (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ⊗ₖ _) *
      afterBundle R (BA) (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j) * Z =
    Z * ((zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ⊗ₖ _) *
      afterBundle R (BA) (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j))
  unfold afterBundle
  rw [Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hFZ, Matrix.mul_assoc]

set_option quotPrecheck false in
set_option hygiene false in
local notation "WU" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgU M xfer roots conj keep positive d hpc)

set_option maxHeartbeats 1600000 in
/-- The balance `1 ⊗ U U^*` over `𝒪` as `Σ_p κ_p (1 ⊗ r(e_{p₁})) ⊗ l(e_{p₂})`. -/
theorem oneKron_zeroAlgU_balance :
  WU * (WU)ᴴ = ∑ p : (shoreFamily M).Tup bundleSort × (shoreFamily M).Tup bundleSort,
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

set_option maxHeartbeats 1600000 in
/-- **The cut pair commutes with the balance** `1 ⊗ U U^*` over `𝒪` of the bundle of `𝔄 ⊗ 𝔄`. -/
theorem zeroAlgPairCut_split_comm_balance (e : Fin k → ℂ) (i j : Cs.X centreSortJ)
    (hj : CentreLabelOCentral M xfer roots conj keep positive d lxfer hpc R j)
    (hN3 : PassCarriesRight M xfer roots conj keep positive d lxfer hpc R) :
    (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) *
        (WU * (WU)ᴴ) =
      (WU * (WU)ᴴ) * (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) := by
  have hW := oneKron_zeroAlgU_balance M xfer roots conj keep positive d hpc (k := k)
  rw [hW, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    zeroAlgPairCut_comm_bal_term M xfer roots conj keep positive d lxfer hpc R e i j hj hN3]

/-- **The domain projection of the chart is an orthogonal projection** (Lemma 15.72, Step 8), when the label `j` of the
centre is `𝒪`-central and the passage of `𝒩` through `𝔄̲` carries the right action of `𝒪` across. -/
theorem chartDomainProj_proj_of_central {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (i j : Cs.X centreSortJ) (hj : CentreLabelOCentral M xfer roots conj keep positive d lxfer hpc R j)
    (hN3 : PassCarriesRight M xfer roots conj keep positive d lxfer hpc R) :
    chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j *
        chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j =
      chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j ∧
    (chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j)ᴴ =
      chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j :=
  chartDomainProj_proj M xfer roots conj keep positive d lxfer hpc R hc he i j
    (zeroAlgPairCut_split_comm_balance M xfer roots conj keep positive d lxfer hpc R e i j hj hN3)

/-- **The dimension of the chart domain is the trace of its projection** under the same two inputs. -/
theorem chartDomain_finrank_eq_trace_of_central {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (i j : Cs.X centreSortJ) (hj : CentreLabelOCentral M xfer roots conj keep positive d lxfer hpc R j)
    (hN3 : PassCarriesRight M xfer roots conj keep positive d lxfer hpc R) :
    (Module.finrank ℂ (chartDomain M xfer roots conj keep positive d lxfer hpc R e i j) : ℂ) =
      Matrix.trace (chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j) :=
  SymPlGH.Evaluation.Odd.Positions.finrank_range_eq_trace
    (chartDomainProj_proj_of_central M xfer roots conj keep positive d lxfer hpc R hc he i j hj hN3).1

/-- **If the cut pair lies in the balanced part** (the print, Step 8: under `e` the two numbered summands lie in the lift
at one place, so their product lies where the labels are equal), it commutes with the balance. -/
theorem zeroAlgPairCut_split_comm_balance_of_contained {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (i j : Cs.X centreSortJ)
    (hin : (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) *
        (WU * (WU)ᴴ) =
      (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc)) :
    (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) *
        (WU * (WU)ᴴ) =
      (WU * (WU)ᴴ) * (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) := by
  obtain ⟨-, h2⟩ := zeroAlgPairCut_split_idem_herm M xfer roots conj keep positive d lxfer hpc R hc he i j
  have hWh : (WU * (WU)ᴴ)ᴴ = WU * (WU)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h3 := congrArg Matrix.conjTranspose hin
  rw [Matrix.conjTranspose_mul, hWh, h2] at h3
  rw [hin, h3]

/-- **The domain projection is an orthogonal projection, and the dimension of the domain is the trace of the cut
pair**, when the cut pair lies in the balanced part. -/
theorem chartDomainProj_proj_of_contained {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (i j : Cs.X centreSortJ)
    (hin : (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) *
        (WU * (WU)ᴴ) =
      (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc)) :
    chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j *
        chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j =
      chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j ∧
    (chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j)ᴴ =
      chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j ∧
    (Module.finrank ℂ (chartDomain M xfer roots conj keep positive d lxfer hpc R e i j) : ℂ) =
      Matrix.trace (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j) := by
  have hbal := zeroAlgPairCut_split_comm_balance_of_contained M xfer roots conj keep positive d lxfer hpc R hc he i j hin
  obtain ⟨p1, p2⟩ := chartDomainProj_proj M xfer roots conj keep positive d lxfer hpc R hc he i j hbal
  refine ⟨p1, p2, ?_⟩
  rw [chartDomain_finrank_eq_trace M xfer roots conj keep positive d lxfer hpc R hc he i j hbal, hin,
    trace_submatrix_equiv_gt]

end Bundle

end SymPlGH.Paper.Section15Steps
