module

public import SymPlGH.Paper.Section15StepsLiftsHostSupply

/-!
# Section 15.11, Lemma 15.43(i): the unit of the host passes an object unchanged

A passage `s` through the host that passes the product of the host and is a coisometry onto the host
passes its unit unchanged, by the two unit laws of the host:

* `passesUnit_of_product`: if `s (1 ⊗ m_E) = (m_E ⊗ 1)(1 ⊗ s)(s ⊗ 1)`, `s sᴴ = E ⊗ 1`, the entries of `s`
  are cut by `E` on both sides, and `m_E (z ⊗ u_E) = E z`, `m_E (u_E ⊗ w) = E w`, then
  `s (x ⊗ u_E) = u_E ⊗ x` for every `x`;
* `GradeZeroRange.passesHostUnit`: **(H3)** for an object of grade zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Xo E : Type} [Fintype Xo] [DecidableEq Xo] [Fintype E] [DecidableEq E]

theorem kron_mulVec_pair {A B A' B' : Type} [Fintype A'] [Fintype B'] (P : Matrix A A' ℂ) (Q : Matrix B B' ℂ)
    (z : A' → ℂ) (w : B' → ℂ) :
    (P ⊗ₖ Q) *ᵥ (fun p => z p.1 * w p.2) = fun p => (P *ᵥ z) p.1 * (Q *ᵥ w) p.2 := by
  ext ⟨a, b⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
  ring

theorem pair_sum_left {ι A B : Type} [Fintype ι] (z : ι → A → ℂ) (w : B → ℂ) :
    (fun p : A × B => (∑ j, z j : A → ℂ) p.1 * w p.2) = ∑ j, fun p : A × B => z j p.1 * w p.2 := by
  ext p
  simp [Finset.sum_apply, Finset.sum_mul]

/-- **The unit of the host passes unchanged**, from the product of the host, coisometry and the two
unit laws. -/
theorem passesUnit_of_product (s : Matrix (E × Xo) (Xo × E) ℂ) (μ : Matrix E (E × E) ℂ) (Q : Matrix E E ℂ)
    (e : E → ℂ) (hprod : PassesHostMap s s s μ) (hco : s * sᴴ = Q ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hR : ∀ i j, passageBlock s i j * Q = passageBlock s i j) (hL : ∀ i j, Q * passageBlock s i j = passageBlock s i j)
    (he : Q *ᵥ e = e) (unitLeft : ∀ w, μ *ᵥ (fun p => e p.1 * w p.2) = Q *ᵥ w)
    (unitRight : ∀ z, μ *ᵥ (fun p => z p.1 * e p.2) = Q *ᵥ z) :
    ∀ x : Xo → ℂ, s *ᵥ (fun p => x p.1 * e p.2) = fun r => e r.1 * x r.2 := by
  have hb := (passesHostMap_iff_blocks s s s μ).1 hprod
  have hu := (hostSupply_mul_adj_iff s Q).1 hco
  -- `S_ij z = ∑_k (S_kj z)(S_ik e)`
  have step1 : ∀ i j (z : E → ℂ), passageBlock s i j *ᵥ z =
      ∑ k, μ *ᵥ (fun p => (passageBlock s k j *ᵥ z) p.1 * (passageBlock s i k *ᵥ e) p.2) := by
    intro i j z
    calc passageBlock s i j *ᵥ z = passageBlock s i j *ᵥ (Q *ᵥ z) := by rw [mulVec_mulVec, hR]
      _ = (passageBlock s i j * μ) *ᵥ (fun p => z p.1 * e p.2) := by rw [← unitRight, mulVec_mulVec]
      _ = _ := by
          rw [hb, ← mulVec_mulVec, Matrix.sum_mulVec, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [kron_mulVec_pair]
  have step2 : ∀ i l, (if i = l then Q else 0) *ᵥ e =
      μ *ᵥ (fun p => (Q *ᵥ e) p.1 * (passageBlock s i l *ᵥ e) p.2) := by
    intro i l
    rw [← hu i l, Matrix.sum_mulVec]
    calc ∑ j, (passageBlock s i j * (passageBlock s l j)ᴴ) *ᵥ e
        = ∑ j, ∑ k, μ *ᵥ (fun p => (passageBlock s k j *ᵥ ((passageBlock s l j)ᴴ *ᵥ e)) p.1 *
            (passageBlock s i k *ᵥ e) p.2) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mulVec_mulVec, step1]
      _ = ∑ k, μ *ᵥ (fun p => ((∑ j, passageBlock s k j * (passageBlock s l j)ᴴ) *ᵥ e) p.1 *
            (passageBlock s i k *ᵥ e) p.2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.sum_mulVec, pair_sum_left, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mulVec_mulVec]
      _ = μ *ᵥ (fun p => (Q *ᵥ e) p.1 * (passageBlock s i l *ᵥ e) p.2) := by
          simp only [hu]
          rw [Finset.sum_eq_single l]
          · rw [if_pos rfl]
          · intro k _ hk
            rw [if_neg hk, Matrix.zero_mulVec]
            simp only [Pi.zero_apply, zero_mul]
            exact Matrix.mulVec_zero μ
          · simp
  have blocks : ∀ i l, passageBlock s i l *ᵥ e = if i = l then e else 0 := by
    intro i l
    have e2 := step2 i l
    rw [he, unitLeft, mulVec_mulVec, hL] at e2
    rw [← e2]
    split_ifs
    · exact he
    · simp
  exact (passesVector_iff_blocks s e).2 blocks

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

theorem GradeZeroRange.pass_block_right (X : GradeZeroRange M d sort pc FP) (T : List Bool) (y x : X.Xo) :
    passageBlock (X.pass T) y x * returning (shoreKindCharts M) sort pc (padded T) = passageBlock (X.pass T) y x := by
  have hQ := returning_proj_of_finePasses FP T
  rw [GradeZeroRange.pass_block]
  unfold compressFamily
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_mul, cutBlock_right d _ hQ]

theorem GradeZeroRange.pass_block_left (X : GradeZeroRange M d sort pc FP) (T : List Bool) (y x : X.Xo) :
    returning (shoreKindCharts M) sort pc (padded T) * passageBlock (X.pass T) y x = passageBlock (X.pass T) y x := by
  have hQ := returning_proj_of_finePasses FP T
  rw [GradeZeroRange.pass_block]
  unfold compressFamily
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, cutBlock_left d _ (paddedFinePass_onRange T) hQ]

/-- **(H3)** Under `FineHost`, the unit of the host passes an object of grade zero unchanged, by the two
unit laws of the host. -/
theorem GradeZeroRange.passesHostUnit (FH : FineHost M d sort pc FP) {X : GradeZeroRange M d sort pc FP}
    (hk : X.KeepsAll)
    (unitLeft : ∀ w, hostMul M sort pc *ᵥ (fun p => hostUnit M sort pc p.1 * w p.2) =
      returning (shoreKindCharts M) sort pc (padded []) *ᵥ w)
    (unitRight : ∀ z, hostMul M sort pc *ᵥ (fun p => z p.1 * hostUnit M sort pc p.2) =
      returning (shoreKindCharts M) sort pc (padded []) *ᵥ z) :
    HostUnit M sort pc (X.pass []) := by
  have hQ := returning_proj_of_finePasses FP []
  refine passesUnit_of_product (X.pass []) (hostMul M sort pc) _ (hostUnit M sort pc)
    (GradeZeroRange.hostProduct FH hk) (GradeZeroRange.pass_unitary hk []).2
    (GradeZeroRange.pass_block_right X []) (GradeZeroRange.pass_block_left X []) ?_ unitLeft unitRight
  unfold hostUnit
  rw [mulVec_mulVec, hQ.2]

end SymPlGH.Paper.Section15Steps
