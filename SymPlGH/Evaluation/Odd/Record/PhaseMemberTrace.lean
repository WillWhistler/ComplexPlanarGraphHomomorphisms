module

public import SymPlGH.Evaluation.Odd.Record.PhaseMemberMatrix
public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjointTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block multiples by the trace comparison

See Section 15.

At the unit, with `N = A u c Π A` the uncut block component (`Π` the projection onto the selected pieces) and
`w = ∑ conj(γ_α) 1_α`, `τ = ∑ t_α 1_α`:
the weighted traces `tr((w N)^* (1_α τ N)) = γ_α t_α T_α`, `T_α = tr((1_α N)^* (1_α N))`
(`trace_block`). If these are `κ' n_α` and `κ_Z n_α` with `n_α = tr(L_{1_α}) ≠ 0` (the neutral traces are
scalars on `e`) and `w N ≠ 0`, then `t = (κ'/κ_Z) conj γ` (`block_multiple`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators Kronecker ComplexOrder

namespace PhaseMember

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

include laws in
/-- **Trace positivity**: `tr(A^* A) = 0` forces `A = 0`. -/
alias eq_zero_of_trace_adj_mul := SymPlGH.Evaluation.Odd.Record.RecordDatum.eq_zero_of_trace_adj_mul_self

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- Left multiplication matrices commute with scalar multiplication. -/
theorem lc_smul (W : Type) [DecidableEq W] (k : L.K) (x : R.Reg → L.K) : lc W (k • x) = k • lc W x := by
  unfold lc
  rw [leftMul_smul, Matrix.smul_kronecker]

omit [Fintype X] in
/-- Left multiplication matrices commute with finite sums. -/
theorem lc_sum (W : Type) [DecidableEq W] {ι : Type} (s : Finset ι) (f : ι → R.Reg → L.K) :
    lc W (∑ i ∈ s, f i) = ∑ i ∈ s, lc W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext p q
    simp [lc, leftMul_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    unfold lc
    rw [leftMul_add, Matrix.add_kronecker]

namespace BlockIdems

variable {n : ℕ} {e : R.Reg → L.K} {b : Fin n → R.Reg → L.K}

omit laws in
/-- The product of a block idempotent with a combination of block idempotents picks out its
coefficient. -/
theorem prod_block_comb (h : BlockIdems e b) (α : Fin n) (v : Fin n → L.K) :
    R.prod (b α) (∑ β, v β • b β) = v α • b α := by
  rw [← h.prod_comb v α]
  exact (isCentral_iff_prod' _).mp (h.central α) _

include laws in
/-- The left multiplication by a block is an orthogonal projection. -/
theorem lc_block_adj (h : BlockIdems e b) (W : Type) [DecidableEq W] (α : Fin n) :
    R.adj (lc W (b α)) = lc W (b α) := by
  rw [adj_lc laws, h.star_eq]

include laws in
/-- The left multiplication matrix of a block idempotent is idempotent. -/
theorem lc_block_idem (h : BlockIdems e b) (W : Type) [Fintype W] [DecidableEq W] (α : Fin n) :
    lc W (b α) * lc W (b α) = lc W (b α) := by
  rw [lc_mul laws, h.orth]
  simp

include laws in
/-- **The trace of a block is nonzero.** -/
theorem trace_block_ne_zero (h : BlockIdems e b) (α : Fin n) : Matrix.trace (lc Unit (b α)) ≠ 0 := by
  intro h0
  have h1 : Matrix.trace (R.adj (lc Unit (b α)) * lc Unit (b α)) = 0 := by
    rw [h.lc_block_adj laws, h.lc_block_idem laws, h0]
  have h2 := eq_zero_of_trace_adj_mul laws _ h1
  apply h.ne_zero α
  apply lc_eq_zero laws (Y := Unit)
  exact h2

end BlockIdems

variable {n : ℕ} {e : R.Reg → L.K} {b : Fin n → R.Reg → L.K}

include laws in
/-- **The weighted trace of two block combinations**: `tr((w N)^* (1_α v N)) = γ_α v_α T_α`. -/
theorem trace_block (h : BlockIdems e b) (N : Matrix (R.Reg × X) (R.Reg × X) L.K) (γ v : Fin n → L.K)
    (α : Fin n) :
    Matrix.trace (R.adj (lc X (∑ β, R.conj (γ β) • b β) * N) *
        (lc X (b α) * (lc X (∑ β, v β • b β) * N))) =
      γ α * v α * Matrix.trace (R.adj (lc X (b α) * N) * (lc X (b α) * N)) := by
  have hstar : R.star (∑ β, R.conj (γ β) • b β) = ∑ β, γ β • b β := by
    rw [h.star_comb]
    simp only [R.conj_conj laws]
  have hcoef : R.prod (R.prod (∑ β, γ β • b β) (b α)) (∑ β, v β • b β) = (γ α * v α) • b α := by
    rw [h.prod_comb, prod_smul_left, h.prod_block_comb, smul_smul]
  have hL : R.adj (lc X (∑ β, R.conj (γ β) • b β) * N) * (lc X (b α) * (lc X (∑ β, v β • b β) * N)) =
      R.adj N * ((γ α * v α) • lc X (b α)) * N := by
    rw [R.adj_mul, adj_lc laws, hstar, ← lc_smul, ← hcoef, ← lc_mul laws, ← lc_mul laws]
    simp only [Matrix.mul_assoc]
  have hR : R.adj (lc X (b α) * N) * (lc X (b α) * N) = R.adj N * lc X (b α) * N := by
    rw [R.adj_mul, h.lc_block_adj laws]
    calc R.adj N * lc X (b α) * (lc X (b α) * N) = R.adj N * (lc X (b α) * lc X (b α)) * N := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h.lc_block_idem laws]
  rw [hL, hR, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

include laws in
/-- **The block multiples** (Section 15): weighted traces equal to `κ' n_α` and `κ_Z n_α`, with
`w N ≠ 0`, force `t = (κ'/κ_Z) conj γ`. -/
theorem block_multiple (h : BlockIdems e b) (N : Matrix (R.Reg × X) (R.Reg × X) L.K) (γ t : Fin n → L.K)
    (κ' κZ : L.K)
    (hZ' : ∀ α, Matrix.trace (R.adj (lc X (∑ β, R.conj (γ β) • b β) * N) *
        (lc X (b α) * (lc X (∑ β, t β • b β) * N))) = κ' * Matrix.trace (lc Unit (b α)))
    (hZZ : ∀ α, Matrix.trace (R.adj (lc X (∑ β, R.conj (γ β) • b β) * N) *
        (lc X (b α) * (lc X (∑ β, R.conj (γ β) • b β) * N))) = κZ * Matrix.trace (lc Unit (b α)))
    (hne : lc X (∑ β, R.conj (γ β) • b β) * N ≠ 0) :
    ∃ κ : L.K, t = κ • fun α => R.conj (γ α) := by
  set T := fun α => Matrix.trace (R.adj (lc X (b α) * N) * (lc X (b α) * N))
  have hZ'' : ∀ α, γ α * t α * T α = κ' * Matrix.trace (lc Unit (b α)) := fun α =>
    (trace_block laws h N γ t α).symm.trans (hZ' α)
  have hZZ' : ∀ α, γ α * R.conj (γ α) * T α = κZ * Matrix.trace (lc Unit (b α)) := fun α =>
    (trace_block laws h N γ (fun β => R.conj (γ β)) α).symm.trans (hZZ α)
  have hκZ : κZ ≠ 0 := by
    intro h0
    apply hne
    rw [lc_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [lc_smul, Matrix.smul_mul]
    by_cases hγ : γ α = 0
    · rw [hγ, map_zero, zero_smul]
    · have hT : T α = 0 := by
        have := hZZ' α
        rw [h0, zero_mul] at this
        rcases mul_eq_zero.mp this with h1 | h1
        · rcases mul_eq_zero.mp h1 with h2 | h2
          · exact absurd h2 hγ
          · exact absurd ((map_eq_zero R.conj).mp h2) hγ
        · exact h1
      rw [eq_zero_of_trace_adj_mul laws _ hT, smul_zero]
  refine ⟨κ' / κZ, funext fun α => ?_⟩
  have hn := h.trace_block_ne_zero laws α
  have hprod : γ α * R.conj (γ α) * T α ≠ 0 := by rw [hZZ' α]; exact mul_ne_zero hκZ hn
  have hγT : γ α * T α ≠ 0 := by
    intro h0; apply hprod; rw [mul_right_comm, h0, zero_mul]
  apply mul_right_cancel₀ hγT
  simp only [Pi.smul_apply, smul_eq_mul]
  calc t α * (γ α * T α) = γ α * t α * T α := by ring
    _ = κ' * Matrix.trace (lc Unit (b α)) := hZ'' α
    _ = κ' / κZ * (γ α * R.conj (γ α) * T α) := by rw [hZZ' α]; field_simp
    _ = κ' / κZ * R.conj (γ α) * (γ α * T α) := by ring

end PhaseMember

end SymPlGH.Evaluation.Odd.Record
