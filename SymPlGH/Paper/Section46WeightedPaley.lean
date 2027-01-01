module

public import SymPlGH.Paper.Section46WeightedSpin
public import SymPlGH.Paper.Section46WeightedTensor
public import SymPlGH.Paper.Section46WeightedRadial

/-!
# The bipartite Paley colouring on concentric polygons

The two-step matrix preserves the shore and squares to 48 times itself.
Thus after imposing the alternating shores with the four parallel radial
edges, the sector still squares to a scalar multiple of itself. Its first
trace counts the alternating choices with the diagonal weight 24 per row.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix
open scoped Classical
open SymPlGH.Paper.TensorPowerRank (paleyTwinnedDouble)
open SymPlGH.Paper.Example (Colour)

private theorem paley_sq_diagonal (x : Colour 12) :
    (paleyTwinnedDouble ^ 2) x x = 24 := by
  rw [sq, paleyTwinnedDouble_facts.1, Matrix.smul_apply, smul_eq_mul,
    TensorPowerRank.mul_twinSign_transpose, TensorPowerRank.twinSign, Matrix.of_apply, ite_eq_left rfl]
  cases h : x.2.2 <;> norm_num

private theorem paley_sq_cross {x y : Colour 12} (h : x.1 ≠ y.1) :
    (paleyTwinnedDouble ^ 2) x y = 0 := by
  rw [sq, paleyTwinnedDouble_facts.1, Matrix.smul_apply,
    TensorPowerRank.mul_twinSign_transpose]
  simp [TensorPowerRank.twinSign, h]

private theorem paley_rows_sq (k : ℕ) :
    let R := rowTensor (fun _ : Fin (k+1) => paleyTwinnedDouble ^ 2)
    R * R = ((48 : ℂ) ^ (k+1)) • R := by
  have h : paleyTwinnedDouble ^ 2 * paleyTwinnedDouble ^ 2 =
      (48 : ℂ) • paleyTwinnedDouble ^ 2 := by
    rw [← sq, sq paleyTwinnedDouble, paleyTwinnedDouble_facts.2.1, pow_one]
    norm_num
  dsimp only
  rw [rowTensor_mul]
  ext x y
  simp only [rowTensor, Matrix.of_apply, h, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem paley_spin_sq (k : ℕ) :
    let T := spinSector (k := k) paleyTwinnedDouble (fun _ => 2)
    T * T = ((48 : ℂ) ^ (k+1)) • T := by
  let D := Matrix.diagonal (radial (k := k) paleyTwinnedDouble)
  let R := rowTensor (fun _ : Fin (k+1) => paleyTwinnedDouble ^ 2)
  have keep : D * R * D = D * R := by
    ext x y
    unfold D
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hs : ∀ i, (x i).1 = (y i).1
    · have hh : radial paleyTwinnedDouble x * radial paleyTwinnedDouble y =
          radial paleyTwinnedDouble x := by
        unfold radial
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [paley_fourth, paley_fourth, hs i.castSucc, hs i.succ]
        split <;> simp
      rw [mul_right_comm, hh]
    · obtain ⟨i, hi⟩ := not_forall.mp hs
      have hz : R x y = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (paley_sq_cross hi)
      rw [hz, mul_zero, zero_mul]
  change D * R * (D * R) = _ • (D * R)
  have hR : R * R = ((48 : ℂ) ^ (k+1)) • R := paley_rows_sq k
  rw [← Matrix.mul_assoc, keep, Matrix.mul_assoc, hR, Matrix.mul_smul]

private theorem paley_spin_trace (k : ℕ) :
    (spinSector (k := k) paleyTwinnedDouble (fun _ => 2)).trace =
      2 * 12 ^ (k+1) * (48 : ℂ) ^ (k+1) := by
  simp only [spinSector, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
    rowTensor, Matrix.of_apply, paley_sq_diagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_mul, sum_radial_paley, mul_assoc, mul_assoc, ← mul_pow, ← mul_pow]
  norm_num

/-- On each of `k+1` rows use two steps in every sector. The two alternating
choices of shores give identical contributions to the trace. -/
theorem trace_spin_bip (k p : ℕ) (hp : 2 ≤ p) :
    ((spinSector (k := k) paleyTwinnedDouble (fun _ => 2)) ^ p).trace =
      2 * 12 ^ (k+1) * ((48 : ℂ) ^ (k+1)) ^ p := by
  let T := spinSector (k := k) paleyTwinnedDouble (fun _ => 2)
  let a := (48 : ℂ) ^ (k+1)
  have hs : T * T = a • T := paley_spin_sq k
  have ht : T.trace = 2 * 12 ^ (k+1) * a := paley_spin_trace k
  have pw (n : ℕ) : T ^ (n+1) = a ^ n • T := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ T (n+1), ih, Matrix.smul_mul, hs, smul_smul, pow_succ]
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  change (T ^ (n+1)).trace = 2 * 12 ^ (k+1) * a ^ (n+1)
  rw [pw, Matrix.trace_smul, smul_eq_mul, ht, pow_succ]
  ring

end SymPlGH.Paper.MatchgateCycles.Weighted
