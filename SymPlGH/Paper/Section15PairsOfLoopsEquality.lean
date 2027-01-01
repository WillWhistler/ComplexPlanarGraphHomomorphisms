module

public import SymPlGH.Evaluation.Odd.Codes.CutPassageJ

/-!
# Lemma 15.66 ((5b) the pairs of loops are an even equality structure)

In signed coordinates: `A` a cut algebra with a parity (`SuperCutAlgebra`), its graded blocks `𝔭_i` (the summands of
the grade-zero algebra) and the loops on them, `J` the object of the pairs of loops of opposite grades
(`pairLoops A` in the coordinates of `C ⊗ C`, `A.superComparison` as operators), `Q` its points.

* `points_over_card`: **the number of the labels of `J` over a pair `(i, j)` of summands** is the number `|Γ_i|` of
  the grades with a loop at `i`, for every system of loops;
* `points_over_card_dual`: the same for the mate `J′`, whose labels are the duals of those of `J`;
* `lemma_15_66`: **Lemma 15.66**: `J` with its product and unit is even and commutative, an equality structure whose
  labels are its points, `|Γ₀|` of them over each pair of summands, `Γ₀` the group of the grades fixing a summand,
  the same for every summand; and the same holds for `J′`.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false



namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Algebra.Super SymPlGH.Evaluation.Odd.Selection
  SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Count

variable {A : MatchingCutAlgebra} {Z : CentralBlocks A} {S : LoopSystem Z} (Q : S.Points)

/-- **The labels of `J` over a pair of summands** (Lemma 15.66): the points of `J` under the unit `1_{ij}` of the
pair `(i, j)` are `|Γ_i|` in number, `Γ_i` the grades with a loop at `i`. -/
theorem points_over_card (a b : Fin Z.r) :
    (Finset.univ.filter fun l => Q.blockPair l = (a, b)).card = (S.live a).card := by
  classical
  set F := Finset.univ.filter fun l => Q.blockPair l = (a, b)
  set t : ℂ := (Z.p a).trace * (Z.p b).trace
  have h : (F.card : ℂ) * t = ((S.live a).card : ℂ) * t := by
    calc (F.card : ℂ) * t = ∑ _l ∈ F, t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ l ∈ F, ((S.live a).card : ℂ) * (Q.P l).trace := by
          refine Finset.sum_congr rfl fun l hl => ?_
          exact (Q.trace_point l (Q.blockPair_eq_iff.mp (Finset.mem_filter.mp hl).2)).symm
      _ = ((S.live a).card : ℂ) * t := by
          rw [← Finset.mul_sum, ← Matrix.trace_sum, Q.sum_points_under, CentralBlocks.pairBlock,
            Matrix.trace_kronecker, Matrix.trace_transpose]
  exact_mod_cast mul_right_cancel₀ (LoopSystem.trace_pairBlock_ne_zero (Z := Z) a b) h

/-- **The labels of the mate `J′` over a pair of summands** (Lemma 15.66): the duals `P_(dualPt l) = D(P_l)` of the
points of `J` that lie under `1_{ij}` are `|Γ_i|` in number. -/
theorem points_over_card_dual (a b : Fin Z.r) :
    (Finset.univ.filter fun l => Q.blockPair (Q.dualPt l) = (a, b)).card = (S.live a).card := by
  classical
  have e : (Finset.univ.filter fun l => Q.blockPair (Q.dualPt l) = (a, b)) =
      Finset.univ.filter fun l => Q.blockPair l = (b, a) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q.blockPair_dualPt]
    constructor
    · intro h
      rw [← Prod.swap_swap (Q.blockPair l), h]
      rfl
    · intro h
      rw [h]
      rfl
  rw [e, points_over_card Q b a, S.live_eq b a]

end Count

section Lemma

variable (A : SuperCutAlgebra) (Q : A.superLoops.Points)

/-- **Lemma 15.66** ((5b) the pairs of loops are an even equality structure), in signed coordinates:
(1) `J` is even: its coordinates are supported on pairs of even total parity;
(2) `J` is commutative;
(3) `J` is an equality structure whose labels are its points: the normalised points `c P_λ` are an orthonormal
basis of `J`, they multiply as the labels, `m_J (c P_λ ⊗ c P_μ) = δ_(λμ) c P_λ` for the product
`m_J = c⁻¹ · (product of pairs)`, and their sum is the unit `c · (1 ⊗ 1)`;
(4) over each pair `(i, j)` of summands there are `|Γ₀|` labels, `Γ₀` the group of the grades with a loop at a summand,
which is the group of the grades fixing that summand and the same for every summand;
(5) the same holds for `J′`: the mate `D` keeps `J`, reverses products and is an involution, it carries the points to
the points `P_(dualPt λ) = D(P_λ)`, exchanging the two summands of each, and over each pair `(i, j)` there are
`|Γ₀|` of these. -/
theorem lemma_15_66 :
    (∀ v ∈ pairLoops A, ∀ q, v q ≠ 0 → parC A q.1 + parC A q.2 = 0) ∧
    (∀ M ∈ A.superComparison, ∀ N ∈ A.superComparison, M * N = N * M) ∧
    ((pointCols Q)ᴴ * pointCols Q = 1 ∧ (∀ l, (fun q => pointCols Q q l) ∈ pairLoops A) ∧
      (∀ v ∈ pairLoops A, (pointCols Q * (pointCols Q)ᴴ) *ᵥ v = v) ∧
      (∀ l l' q, (pointScale Q)⁻¹ * pairMul (fun u => pointCols Q u l) (fun u => pointCols Q u l') q =
        if l = l' then pointCols Q q l else 0) ∧
      (∀ q, ∑ l, pointCols Q q l = pointScale Q * vec2 A 1 1 q) ∧ pointScale Q ≠ 0) ∧
    (∀ a b, (Finset.univ.filter fun l => Q.blockPair l = (a, b)).card = (A.superLoops.live a).card) ∧
    (∀ a b, A.superLoops.live a = A.superLoops.live b) ∧
    (∀ a, (A.superLoops.live a).card = Fintype.card {g : A.G // A.superBlocks.move g a = a}) ∧
    ((∀ M ∈ A.superComparison, LoopSystem.pairDual M ∈ A.superComparison) ∧
      (∀ M N : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ,
        LoopSystem.pairDual (M * N) = LoopSystem.pairDual N * LoopSystem.pairDual M) ∧
      (∀ M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ, LoopSystem.pairDual (LoopSystem.pairDual M) = M) ∧
      (∀ l, Q.P (Q.dualPt l) = LoopSystem.pairDual (Q.P l)) ∧ (∀ l, Q.dualPt (Q.dualPt l) = l) ∧
      (∀ l, Q.blockPair (Q.dualPt l) = (Q.blockPair l).swap) ∧
      ∀ a b, (Finset.univ.filter fun l => Q.blockPair (Q.dualPt l) = (a, b)).card =
        (A.superLoops.live a).card) := by
  refine ⟨fun v hv => pairLoops_even hv, fun M hM N hN => LoopSystem.comparison_comm hM hN,
    ⟨pointCols_iso Q, pointCols_mem Q, fun v hv => pairLoops_fix Q hv, fun l l' q => ?_, sum_pointCols Q,
      pointScale_ne_zero Q⟩,
    points_over_card Q, A.superLoops.live_eq, SuperCutAlgebra.card_live_superLoops,
    ⟨fun M hM => LoopSystem.comparison_pairDual hM, LoopSystem.pairDual_mul, LoopSystem.pairDual_pairDual,
      Q.P_dualPt, Q.dualPt_dualPt, Q.blockPair_dualPt, points_over_card_dual Q⟩⟩
  rw [pairMul_pointCols_apply]
  split_ifs
  · rw [← mul_assoc, inv_mul_cancel₀ (pointScale_ne_zero Q), one_mul]
  · rw [mul_zero]

end Lemma

end SymPlGH.Paper.Section15Steps
