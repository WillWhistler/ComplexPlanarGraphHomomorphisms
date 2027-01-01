module

public import SymPlGH.Evaluation.Odd.Chains.RefBlockTrace
public import SymPlGH.Evaluation.Odd.Selection.PinCornerWeighted
public import SymPlGH.Evaluation.Odd.Selection.PinCornerTransport

/-!
# The weights of the far pins from the blocks of the reference (Lemma 15.17)

See Lemma 15.17 and Section 43.

Let the reference `K` act on the right of `ℂ^κ` by a star representation `R`, and let `C` be the commutant of the
right action. With the orthonormal basis `b` of the special Frobenius normalization, the average
`Φ(y) = ∑_i R(b_i) y R(b_i)` is the orthogonal projection of the matrices onto `C` (`casimirAvg_comm`,
`casimirAvg_of_mem`, `trace_casimirAvg_adj`): the Casimir element `∑ b_i ⊗ b_i` is central and `∑ b_i² = 1`. For a
projection `p ∈ C` the corner `p C p` therefore has dimension `∑_i (Tr p R(b_i))²` (`finrank_rightComm_corner`).
For a block chart of `K` and `p` under the pin `R(p_α)` of a block `M_(d_α)`, the functional `Tr(p R(·))` is a trace
supported on the block, hence `Tr(p e_α) / d_α · τ(p_α ·)`; with `τ(e_α) = d_α` this gives
`dim(p C p) · d_α² = (Tr p)²` (`finrank_rightComm_corner_mul_card_sq`). No splitting of `K` is assumed.

So a matching cut whose span of grades is the commutant of a right action of the reference has the pins
`Q_α = R(p_α)` of weights `w_α = d_α` (`MatchingCutAlgebra.trace_sq_of_chart_pins`): a block unit `P` meets the pins
`α` with `M = ∑ d_α²` (`dim(h R)`), `M n s² = s Tr P` and `(Tr P)² = M · s Tr P · n`
(`CentralBlocks.trace_sq_of_chart_pins`, read on a pad through a representation with standard traces in
`CentralBlocks.trace_sq_transport_of_chart_pins` and `SuperCutAlgebra.trace_sq_transport_superBlock_of_chart_pins`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix Finset MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] (F : Chains.RefFrobenius K)

section Avg

variable {κ : Type} [Fintype κ] [DecidableEq κ] (R : Kᵐᵒᵖ →ₐ[ℂ] Matrix κ κ ℂ)

/-- The commutant of a right action of the reference. -/
def rightComm : Submodule ℂ (Matrix κ κ ℂ) where
  carrier := {y | ∀ a : K, y * R (op a) = R (op a) * y}
  add_mem' {x y} hx hy a := by
    change (x + y) * R (op a) = R (op a) * (x + y)
    rw [Matrix.add_mul, Matrix.mul_add, hx a, hy a]
  zero_mem' a := by change (0 : Matrix κ κ ℂ) * R (op a) = R (op a) * 0; rw [Matrix.zero_mul, Matrix.mul_zero]
  smul_mem' t y hy a := by
    change (t • y) * R (op a) = R (op a) * (t • y)
    rw [Matrix.smul_mul, Matrix.mul_smul, hy a]

theorem mem_rightComm {y : Matrix κ κ ℂ} : y ∈ rightComm R ↔ ∀ a : K, y * R (op a) = R (op a) * y := Iff.rfl

/-- The average `Φ(y) = ∑_i R(b_i) y R(b_i)` over the orthonormal basis of the normalization. -/
def casimirAvg (y : Matrix κ κ ℂ) : Matrix κ κ ℂ := ∑ i, R (op (F.b i)) * y * R (op (F.b i))

theorem R_op_mul (x y : K) : R (op x) * R (op y) = R (op (y * x)) := by rw [← map_mul, op_mul]

theorem R_op_expand (x : K) : R (op x) = ∑ j, F.τ (F.b j * x) • R (op (F.b j)) := by
  conv_lhs => rw [← F.expand x]
  rw [op_sum, map_sum]
  simp only [op_smul, map_smul]

/-- **The average commutes with the right action** (the Casimir element is central). -/
theorem casimirAvg_comm (a : K) (y : Matrix κ κ ℂ) : R (op a) * casimirAvg F R y = casimirAvg F R y * R (op a) := by
  unfold casimirAvg
  rw [Matrix.mul_sum, Matrix.sum_mul]
  have hl : ∀ i, R (op a) * (R (op (F.b i)) * y * R (op (F.b i))) =
      ∑ j, F.τ (F.b j * (F.b i * a)) • (R (op (F.b j)) * y * R (op (F.b i))) := fun i => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, R_op_mul, R_op_expand F R (F.b i * a), Matrix.sum_mul,
      Matrix.sum_mul]
    simp only [Matrix.smul_mul]
  have hr : ∀ i, R (op (F.b i)) * y * R (op (F.b i)) * R (op a) =
      ∑ j, F.τ (F.b j * (a * F.b i)) • (R (op (F.b i)) * y * R (op (F.b j))) := fun i => by
    rw [Matrix.mul_assoc _ (R (op (F.b i))), R_op_mul, R_op_expand F R (a * F.b i), Matrix.mul_sum]
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  simp only [hl, hr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [F.trace_comm (F.b i), mul_assoc (F.b j)]

theorem casimirAvg_mem (y : Matrix κ κ ℂ) : casimirAvg F R y ∈ rightComm R := fun a =>
  (casimirAvg_comm F R a y).symm

/-- **The average is the identity on the commutant** (`∑ b_i² = 1`). -/
theorem casimirAvg_of_mem {y : Matrix κ κ ℂ} (hy : y ∈ rightComm R) : casimirAvg F R y = y := by
  unfold casimirAvg
  have e : ∀ i, R (op (F.b i)) * y * R (op (F.b i)) = y * R (op (F.b i * F.b i)) := fun i => by
    rw [← hy (F.b i), Matrix.mul_assoc, R_op_mul]
  simp only [e]
  rw [← Matrix.mul_sum, ← map_sum, ← op_sum, F.sum_sq, op_one, map_one, Matrix.mul_one]

theorem casimirAvg_idem (y : Matrix κ κ ℂ) : casimirAvg F R (casimirAvg F R y) = casimirAvg F R y :=
  casimirAvg_of_mem F R (casimirAvg_mem F R y)

variable (hR : ∀ a : K, R (op (star a)) = (R (op a))ᴴ)

include hR in
theorem R_op_b_adj (i : Fin F.k) : (R (op (F.b i)))ᴴ = R (op (F.b i)) := by
  rw [← hR, F.sa]

include hR in
/-- **The average is self-adjoint for the trace form.** -/
theorem trace_casimirAvg_adj (x y : Matrix κ κ ℂ) :
    ((casimirAvg F R x)ᴴ * y).trace = (xᴴ * casimirAvg F R y).trace := by
  unfold casimirAvg
  rw [conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_mul, conjTranspose_mul, R_op_b_adj F R hR]
  set r := R (op (F.b i))
  calc (r * (xᴴ * r) * y).trace = (r * (xᴴ * (r * y))).trace := by simp only [Matrix.mul_assoc]
    _ = (xᴴ * (r * y) * r).trace := Matrix.trace_mul_comm _ _
    _ = (xᴴ * (r * y * r)).trace := by simp only [Matrix.mul_assoc]

theorem casimirAvg_corner {p : Matrix κ κ ℂ} (hpc : ∀ a : K, p * R (op a) = R (op a) * p) (y : Matrix κ κ ℂ) :
    p * casimirAvg F R y * p = casimirAvg F R (p * y * p) := by
  unfold casimirAvg
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc p * (R (op (F.b i)) * y * R (op (F.b i))) * p = (p * R (op (F.b i))) * y * (R (op (F.b i)) * p) := by
        simp only [Matrix.mul_assoc]
    _ = (R (op (F.b i)) * p) * y * (p * R (op (F.b i))) := by rw [hpc (F.b i)]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- `∑_(i j) Tr(E_(j i) X E_(i j) Y) = Tr X Tr Y`. -/
theorem sum_trace_single_mul (X Y : Matrix κ κ ℂ) :
    ∑ x : κ × κ, (Matrix.single x.2 x.1 (1 : ℂ) * X * Matrix.single x.1 x.2 (1 : ℂ) * Y).trace =
      X.trace * Y.trace := by
  have e : ∀ i j : κ, (Matrix.single j i (1 : ℂ) * X * Matrix.single i j (1 : ℂ) * Y).trace = X i i * Y j j :=
    fun i j => by rw [Matrix.single_mul_mul_single, Matrix.trace_single_mul, one_mul, mul_one, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp only [e]
  rw [Matrix.trace, Matrix.trace, Finset.sum_mul_sum]
  rfl

include hR in
/-- **The corner of the commutant at a projection of the commutant**: `dim (p C p) = ∑_i (Tr p R(b_i))²`. -/
theorem finrank_rightComm_corner {p : Matrix κ κ ℂ} (hh : pᴴ = p) (hp : p * p = p)
    (hpc : ∀ a : K, p * R (op a) = R (op a) * p) :
    (Module.finrank ℂ (rightComm R ⊓ projCornerSub p : Submodule ℂ (Matrix κ κ ℂ)) : ℂ) =
      ∑ i, (p * R (op (F.b i))).trace ^ 2 := by
  set c : κ × κ → Matrix κ κ ℂ := fun x => p * Matrix.single x.1 x.2 (1 : ℂ) * p
  have hc := cornerUnits_isParseval hh hp
  have hframe : IsParsevalFrame (rightComm R ⊓ projCornerSub p : Submodule ℂ (Matrix κ κ ℂ))
      (fun x => casimirAvg F R (c x)) := by
    refine ⟨fun x => ⟨casimirAvg_mem F R _, ?_⟩, fun y hy => ?_⟩
    · change p * casimirAvg F R (c x) * p = casimirAvg F R (c x)
      rw [casimirAvg_corner F R hpc]
      congr 1
      exact hc.1 x
    · obtain ⟨hyC, hyp⟩ := hy
      have hcoef : ∀ x, ((casimirAvg F R (c x))ᴴ * y).trace = ((c x)ᴴ * y).trace := fun x => by
        rw [trace_casimirAvg_adj F R hR, casimirAvg_of_mem F R hyC]
      simp only [hcoef]
      calc y = casimirAvg F R y := (casimirAvg_of_mem F R hyC).symm
        _ = casimirAvg F R (∑ x, ((c x)ᴴ * y).trace • c x) := by rw [← hc.2 y hyp]
        _ = _ := by
            unfold casimirAvg
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
            rw [Finset.sum_comm]
  rw [finrank_eq_of_parsevalFrame hframe]
  have hterm : ∀ x, ((casimirAvg F R (c x))ᴴ * casimirAvg F R (c x)).trace = ((c x)ᴴ * casimirAvg F R (c x)).trace :=
    fun x => by rw [trace_casimirAvg_adj F R hR, casimirAvg_idem]
  simp only [hterm]
  unfold casimirAvg
  simp only [Matrix.mul_sum, Matrix.trace_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  set r := R (op (F.b i))
  have hA : ∀ x : κ × κ, ((c x)ᴴ * (r * c x * r)).trace =
      (Matrix.single x.2 x.1 (1 : ℂ) * (p * r * p) * Matrix.single x.1 x.2 (1 : ℂ) * (p * r * p)).trace :=
    fun x => by
      change ((p * Matrix.single x.1 x.2 (1 : ℂ) * p)ᴴ * (r * (p * Matrix.single x.1 x.2 (1 : ℂ) * p) * r)).trace = _
      rw [conjTranspose_mul, conjTranspose_mul, hh, Matrix.conjTranspose_single, star_one]
      calc (p * ((Matrix.single x.2 x.1 (1 : ℂ)) * p) * (r * (p * Matrix.single x.1 x.2 (1 : ℂ) * p) * r)).trace
          = (p * (Matrix.single x.2 x.1 1 * (p * r * p) * Matrix.single x.1 x.2 1 * (p * r))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Matrix.single x.2 x.1 1 * (p * r * p) * Matrix.single x.1 x.2 1 * (p * r) * p).trace :=
            Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
  simp only [hA]
  rw [sum_trace_single_mul, ← sq]
  congr 1
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hp]

namespace RefChartWeights

open Chains

variable (G : RefChart K)

theorem star_p (α : G.Pt) : star (G.p α) = G.p α := by
  unfold RefChart.p
  rw [G.χ_symm_star]
  congr 1
  funext γ
  by_cases h : γ = α
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem u_mul_p_ne {α β : G.Pt} (h : β ≠ α) (j k : G.I β) : G.u β j k * G.p α = 0 := by
  unfold RefChart.u RefChart.p
  rw [← map_mul, G.pi_single_mul_ne h, map_zero]

theorem u_mul_p_same (α : G.Pt) (j k : G.I α) : G.u α j k * G.p α = G.u α j k := by
  unfold RefChart.u RefChart.p
  rw [← map_mul, ← Pi.single_mul, mul_one]

theorem χ_p (α : G.Pt) : G.χ (G.p α) = Pi.single α 1 := by
  unfold RefChart.p
  rw [AlgEquiv.apply_symm_apply]

theorem card_pos (α : G.Pt) : (Fintype.card (G.I α) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨G.o α⟩).ne'

/-- `τ(p_α) = d_α²`. -/
theorem trace_p (α : G.Pt) : F.τ (G.p α) = (Fintype.card (G.I α) : ℂ) ^ 2 := by
  rw [G.p_eq_sum, map_sum]
  have e : ∀ j, F.τ (G.u α j j) = (Fintype.card (G.I α) : ℂ) := fun j => by
    rw [RefChart.trace_u, ite_eq_left rfl, RefChart.trace_e_eq_card]
  simp only [e]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]

variable {F R} {p : Matrix κ κ ℂ} (hpc : ∀ a : K, p * R (op a) = R (op a) * p) {α : G.Pt}
  (hpα : p * R (op (G.p α)) = p)

include hpc in
/-- The functional `Tr(p R(·))` is a trace. -/
theorem trace_p_R_comm (x y : K) : (p * R (op (x * y))).trace = (p * R (op (y * x))).trace := by
  rw [← R_op_mul, ← R_op_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← hpc x,
    Matrix.mul_assoc]

include hpc hpα in
/-- **The functional `Tr(p R(·))` on the matrix units**: it vanishes off the diagonal of the block `α` and is
constant on its diagonal. -/
theorem trace_p_R_u (β : G.Pt) (j k : G.I β) :
    (p * R (op (G.u β j k))).trace = if β = α ∧ j = k then (p * R (op (G.e α))).trace else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    calc (p * R (op (G.u β j j))).trace = (p * R (op (G.u β j (G.o β) * G.u β (G.o β) j))).trace := by
          rw [G.u_mul_u]
      _ = (p * R (op (G.u β (G.o β) j * G.u β j (G.o β)))).trace := trace_p_R_comm hpc _ _
      _ = _ := by rw [G.u_mul_u]
  · by_cases hβ : β = α
    · subst hβ
      have hjk : k ≠ j := fun e => h ⟨rfl, e.symm⟩
      calc (p * R (op (G.u β j k))).trace = (p * R (op (G.u β j j * G.u β j k))).trace := by rw [G.u_mul_u]
        _ = (p * R (op (G.u β j k * G.u β j j))).trace := trace_p_R_comm hpc _ _
        _ = 0 := by
            simp only [G.u_mul_same, hjk, ite_false, op_zero, map_zero, Matrix.mul_zero, Matrix.trace_zero]
    · have e : p * R (op (G.u β j k)) = p * R (op (G.p α)) * R (op (G.u β j k)) := by rw [hpα]
      rw [e, Matrix.mul_assoc, R_op_mul, u_mul_p_ne G hβ, op_zero, map_zero, Matrix.mul_zero, Matrix.trace_zero]

theorem trace_R_expand (a : K) : (p * R (op a)).trace =
    ∑ β, ∑ j, ∑ k, G.χ a β j k * (p * R (op (G.u β j k))).trace := by
  conv_lhs => rw [G.expand a]
  simp only [op_sum, op_smul, map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]

theorem tau_expand (a : K) : F.τ (a * G.p α) = ∑ β, ∑ j, ∑ k, G.χ a β j k * F.τ (G.u β j k * G.p α) := by
  conv_lhs => rw [G.expand a]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]

include hpc hpα in
/-- **A trace supported on a block is a multiple of `τ(p_α ·)`**: `Tr(p R(a)) d_α = Tr(p R(e_α)) τ(a p_α)`. -/
theorem trace_p_R_eq (a : K) :
    (p * R (op a)).trace * (Fintype.card (G.I α) : ℂ) = (p * R (op (G.e α))).trace * F.τ (a * G.p α) := by
  have key : ∀ (β : G.Pt) (j k : G.I β), (p * R (op (G.u β j k))).trace * (Fintype.card (G.I α) : ℂ) =
      (p * R (op (G.e α))).trace * F.τ (G.u β j k * G.p α) := fun β j k => by
    rw [trace_p_R_u G hpc hpα, RefChart.trace_u_mul, RefChart.trace_e_eq_card, χ_p]
    by_cases hβ : β = α
    · subst hβ
      by_cases hjk : j = k
      · subst hjk; simp [mul_comm]
      · simp [hjk, Matrix.one_apply_ne (Ne.symm hjk)]
    · simp [hβ]
  rw [trace_R_expand G a, tau_expand (F := F) G a, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, key]
  ring

include hpc hpα in
/-- **The weight of a pin**: `∑_i (Tr p R(b_i))² · d_α² = (Tr p)²`. -/
theorem sum_trace_sq_mul_card_sq :
    (∑ i, (p * R (op (F.b i))).trace ^ 2) * (Fintype.card (G.I α) : ℂ) ^ 2 = p.trace ^ 2 := by
  set w : ℂ := (Fintype.card (G.I α) : ℂ)
  set c : ℂ := (p * R (op (G.e α))).trace
  have hw := card_pos G α
  have hφ : ∀ a : K, (p * R (op a)).trace = c / w * F.τ (a * G.p α) := fun a => by
    rw [div_mul_eq_mul_div, eq_div_iff hw]
    exact trace_p_R_eq G hpc hpα a
  have htr : p.trace = c / w * (w ^ 2) := by
    have h := hφ (G.p α)
    rw [hpα, G.p_mul_p, trace_p] at h
    exact h
  have hsum : ∑ i, (p * R (op (F.b i))).trace ^ 2 = c / w * p.trace := by
    have e : ∀ i, (p * R (op (F.b i))).trace ^ 2 =
        c / w * (F.τ (F.b i * G.p α) * (p * R (op (F.b i))).trace) := fun i => by
      rw [sq]
      nth_rewrite 1 [hφ (F.b i)]
      ring
    simp only [e]
    rw [← Finset.mul_sum]
    congr 1
    calc ∑ i, F.τ (F.b i * G.p α) * (p * R (op (F.b i))).trace =
        (p * ∑ i, F.τ (F.b i * G.p α) • R (op (F.b i))).trace := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      _ = p.trace := by rw [← R_op_expand, hpα]
  rw [hsum, htr]
  field_simp

variable (F) in
include F hR hpc hpα in
/-- **The corner of the commutant under the pin of a block of size `d_α`**: `dim (p C p) · d_α² = (Tr p)²`. -/
theorem finrank_rightComm_corner_mul_card_sq (hh : pᴴ = p) (hp : p * p = p) :
    (Module.finrank ℂ (rightComm R ⊓ projCornerSub p : Submodule ℂ (Matrix κ κ ℂ)) : ℂ) *
      (Fintype.card (G.I α) : ℂ) ^ 2 = p.trace ^ 2 := by
  rw [finrank_rightComm_corner F R hR hh hp hpc]
  exact sum_trace_sq_mul_card_sq G hpc hpα

end RefChartWeights

end Avg

namespace MatchingCutAlgebra

open Chains

include F

variable (G : RefChart K) (A : MatchingCutAlgebra) (R : Kᵐᵒᵖ →ₐ[ℂ] Matrix A.ι A.ι ℂ)
  (hR : ∀ a : K, R (op (star a)) = (R (op a))ᴴ)

include hR in
/-- **The pins of a right action of the reference, weighted by the sizes of the blocks** (Lemma 15.17): if the span
`C` of the grades is the commutant of the right action `R`, the pins `R(p_α)` and the weights `d_α` satisfy the
premises of `trace_sq_of_weighted_pins`. -/
theorem chart_pins (hC : ∀ y : Matrix A.ι A.ι ℂ, y ∈ A.C ↔ y ∈ rightComm R) :
    (∑ α, R (op (G.p α)) = 1) ∧ (∀ α, (R (op (G.p α)))ᴴ = R (op (G.p α))) ∧
      (∀ α, R (op (G.p α)) * R (op (G.p α)) = R (op (G.p α))) ∧ (∀ α, R (op (G.p α)) ∈ A.C) ∧
      (∀ α g, ∀ b ∈ A.part g, b * R (op (G.p α)) = R (op (G.p α)) * b) ∧
      (∀ α (p : Matrix A.ι A.ι ℂ), pᴴ = p → p * p = p → p ∈ A.C → p * R (op (G.p α)) = p →
        (Module.finrank ℂ (A.cutCorner p) : ℂ) * ((Fintype.card (G.I α) : ℕ) : ℂ) ^ 2 = p.trace ^ 2) := by
  have hcut : ∀ p, A.cutCorner p = rightComm R ⊓ projCornerSub p := fun p => by
    ext y
    exact and_congr (hC y) Iff.rfl
  refine ⟨?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α g b hb => ?_, fun α p hh hp hpC hpα => ?_⟩
  · rw [← map_sum, ← op_sum, G.sum_p, op_one, map_one]
  · rw [← hR, RefChartWeights.star_p]
  · rw [R_op_mul, G.p_mul_p]
  · refine (hC _).mpr fun a => ?_
    rw [R_op_mul, R_op_mul, G.p_central]
  · exact ((hC b).mp (A.part_le_C g hb) (G.p α))
  · rw [hcut]
    exact RefChartWeights.finrank_rightComm_corner_mul_card_sq F hR G ((hC p).mp hpC) hpα hh hp

open Classical in
include hR in
/-- **The square of the rank of a projection spread over the pins of the blocks of the reference**
(Lemma 15.17): with `C` the commutant of the right action, `P ∈ C` a projection each grade of which commutes with `P`
or vanishes on its corner, and `d = s Tr P`, the weight `M = ∑ d_α²` of the blocks met by `P` has `M n s² = d` and
`(Tr P)² = M · d · n`. -/
theorem trace_sq_of_chart_pins (hC : ∀ y : Matrix A.ι A.ι ℂ, y ∈ A.C ↔ y ∈ rightComm R)
    {P : Matrix A.ι A.ι ℂ} (hPC : P ∈ A.C) (hPh : Pᴴ = P) (hPi : P * P = P)
    (fix : A.G → Prop) [DecidablePred fix]
    (hfix : ∀ g, fix g → ∀ b ∈ A.part g, b * P = P * b)
    (hmove : ∀ g, ¬ fix g → ∀ b ∈ A.part g, P * b * P = 0) {d : ℂ} (hd : d = (A.gramScalar : ℂ) * P.trace) :
    (∑ α ∈ univ.filter (fun α => (P * R (op (G.p α))).trace ≠ 0), ((Fintype.card (G.I α) : ℂ) ^ 2)) *
        (((univ.filter fix).card : ℂ) * (A.gramScalar : ℂ) ^ 2) = d ∧
      P.trace ^ 2 = (∑ α ∈ univ.filter (fun α => (P * R (op (G.p α))).trace ≠ 0),
        ((Fintype.card (G.I α) : ℂ) ^ 2)) * (d * ((univ.filter fix).card : ℂ)) := by
  obtain ⟨hQs, hQh, hQi, hQC, hQc, hw⟩ := chart_pins F G A R hR hC
  exact A.trace_sq_of_weighted_pins (fun α => R (op (G.p α))) hQs hQh hQi hQC hQc
    (fun α => Fintype.card (G.I α)) hw hPC hPh hPi (fun α => ((hC P).mp hPC (G.p α))) fix hfix hmove hd

end MatchingCutAlgebra

namespace CentralBlocks

open Chains

include F

variable (G : RefChart K) {A : MatchingCutAlgebra} (Z : CentralBlocks A) {κ : Type} [Fintype κ] [DecidableEq κ]

open Classical in
/-- **A block unit spread over the pins of the blocks of the reference** (Lemma 15.17; `dim S_i = ρ dim(h_i R)`):
with `C` the commutant of a right action of the reference, the weight `M = ∑ d_α²` of the blocks met by `p_a` has
`M n s² = s Tr p_a` and `(Tr p_a)² = M · s Tr p_a · n`, `n` the number of grades fixing the block. -/
theorem trace_sq_of_chart_pins (R : Kᵐᵒᵖ →ₐ[ℂ] Matrix A.ι A.ι ℂ) (hR : ∀ a : K, R (op (star a)) = (R (op a))ᴴ)
    (hC : ∀ y : Matrix A.ι A.ι ℂ, y ∈ A.C ↔ y ∈ rightComm R) (a : Fin Z.r) :
    (∑ α ∈ univ.filter (fun α => (Z.p a * R (op (G.p α))).trace ≠ 0), ((Fintype.card (G.I α) : ℂ) ^ 2)) *
        (((univ.filter (fun g => Z.move g a = a)).card : ℂ) * (A.gramScalar : ℂ) ^ 2) =
          (A.gramScalar : ℂ) * (Z.p a).trace ∧
      (Z.p a).trace ^ 2 = (∑ α ∈ univ.filter (fun α => (Z.p a * R (op (G.p α))).trace ≠ 0),
        ((Fintype.card (G.I α) : ℂ) ^ 2)) *
          (((A.gramScalar : ℂ) * (Z.p a).trace) * ((univ.filter (fun g => Z.move g a = a)).card : ℂ)) :=
  A.trace_sq_of_chart_pins F G R hR hC (A.part_le_C 0 (Z.central a).1) (Z.herm a) (Z.idem a)
    (fun g => Z.move g a = a) (fun _ hg _ hb => Z.mul_p_of_move hg hb) (fun _ hg _ hb => Z.p_mul_mul_p_of_move hg hb)
    rfl

variable (ρ : CutRepresentation A κ) (R : Kᵐᵒᵖ →ₐ[ℂ] Matrix κ κ ℂ) (hR : ∀ a : K, R (op (star a)) = (R (op a))ᴴ)

open Classical in
include hR in
/-- **A block unit read on a pad over the pins of the blocks of the reference** (Lemma 15.17): the span of
the represented grades is the commutant of a right action `R` of the reference on the pad. The weight `M = ∑ d_α²`
of the blocks met by `ρ(p_a)` has `M n (s/κ)² = s Tr p_a` and `(Tr ρ(p_a))² = M · s Tr p_a · n`. -/
theorem trace_sq_transport_of_chart_pins
    (hC : ∀ y : Matrix κ κ ℂ, y ∈ (A.transport ρ).C ↔ y ∈ rightComm R) (a : Fin Z.r) :
    (∑ α ∈ univ.filter (fun α => (ρ.ρ (Z.p a) * R (op (G.p α))).trace ≠ 0), ((Fintype.card (G.I α) : ℂ) ^ 2)) *
        (((univ.filter (fun g => Z.move g a = a)).card : ℂ) * ((A.gramScalar / ρ.scale : ℝ) : ℂ) ^ 2) =
          (A.gramScalar : ℂ) * (Z.p a).trace ∧
      (ρ.ρ (Z.p a)).trace ^ 2 = (∑ α ∈ univ.filter (fun α => (ρ.ρ (Z.p a) * R (op (G.p α))).trace ≠ 0),
        ((Fintype.card (G.I α) : ℂ) ^ 2)) *
          (((A.gramScalar : ℂ) * (Z.p a).trace) * ((univ.filter (fun g => Z.move g a = a)).card : ℂ)) := by
  have hs : ((A.transport ρ).gramScalar : ℂ) * ((Z.transport ρ).p a).trace =
      (A.gramScalar : ℂ) * (Z.p a).trace := by
    rw [Z.trace_transport_p ρ a]
    change ((A.gramScalar / ρ.scale : ℝ) : ℂ) * ((ρ.scale : ℂ) * (Z.p a).trace) = _
    rw [Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ ρ.scale_ne_zero]
  have hfil : univ.filter (fun g => (Z.transport ρ).move g a = a) = univ.filter (fun g => Z.move g a = a) :=
    Finset.filter_congr fun g _ => by rw [Z.transport_move ρ g a]
  have h := (Z.transport ρ).trace_sq_of_chart_pins F G R hR hC a
  rw [hs, hfil] at h
  exact h

end CentralBlocks

namespace SuperCutAlgebra

open Chains

include F

variable (G : RefChart K) (A : SuperCutAlgebra) {κ : Type} [Fintype κ] [DecidableEq κ]
  (ρ : CutRepresentation A.toMatchingCutAlgebra κ)
  (R : Kᵐᵒᵖ →ₐ[ℂ] Matrix κ κ ℂ) (hR : ∀ a : K, R (op (star a)) = (R (op a))ᴴ)

open Classical in
include hR in
/-- **A graded block read on a pad over the pins of the blocks of the reference** (Lemma 15.17;
`dim S_i = ρ dim(h_i R)`): with the span of the represented grades the commutant of a right action of the reference, the
weight `M = ∑ d_α²` of the blocks met by `ρ(p_a)` has `(Tr ρ(p_a))² = M · dim B_a · n` and `M n (s/κ)² = dim B_a`. -/
theorem trace_sq_transport_superBlock_of_chart_pins
    (hC : ∀ y : Matrix κ κ ℂ, y ∈ (A.toMatchingCutAlgebra.transport ρ).C ↔ y ∈ rightComm R)
    (a : Fin A.superBlocks.r) :
    (∑ α ∈ univ.filter (fun α => (ρ.ρ (A.superBlocks.p a) * R (op (G.p α))).trace ≠ 0),
        ((Fintype.card (G.I α) : ℂ) ^ 2)) *
        (((univ.filter (fun g => A.superBlocks.move g a = a)).card : ℂ) * ((A.gramScalar / ρ.scale : ℝ) : ℂ) ^ 2) =
          (Module.finrank ℂ (A.centralPart (A.superBlocks.p a)) : ℂ) ∧
      (ρ.ρ (A.superBlocks.p a)).trace ^ 2 =
        (∑ α ∈ univ.filter (fun α => (ρ.ρ (A.superBlocks.p a) * R (op (G.p α))).trace ≠ 0),
          ((Fintype.card (G.I α) : ℂ) ^ 2)) *
          ((Module.finrank ℂ (A.centralPart (A.superBlocks.p a)) : ℂ) *
            ((univ.filter (fun g => A.superBlocks.move g a = a)).card : ℂ)) := by
  rw [A.finrank_superBlock_eq_trace a]
  exact A.superBlocks.trace_sq_transport_of_chart_pins F G ρ R hR hC a

end SuperCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
