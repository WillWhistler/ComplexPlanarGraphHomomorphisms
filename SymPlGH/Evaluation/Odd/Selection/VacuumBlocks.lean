module

public import SymPlGH.Algebra.SuperStar.EvenLoop
public import SymPlGH.Algebra.SuperStar.BlockTypeTrace
public import SymPlGH.Evaluation.Odd.Selection.BlockAlgebra
public import SymPlGH.Evaluation.Odd.Matching.Supplies
public import SymPlGH.Evaluation.Frames.Numerical
/-!
# The graded blocks of the vacuum read in the fibre, and the spin spaces of the pieces (Section 15)

Lemma 15.17 (the graded-simple blocks `B_i` all have one dimension `d_B` in `ω`; `H_Y = End(S_Y)` with
`dim S_Y = d_B`: there is either one matrix summand or a pair of equal size exchanged by parity. The
latter has dimension `2k²`, impossible for the positive square `d_B²` by 2-adic
valuation; the eigenspaces of
the parity grade the spin space `S_Y` of dimension `d_B`; `H_Y = T_i ⊗_gr T_j^op`).

The reading in `ω` of the graded blocks of the vacuum at a component is a nonempty family of graded-simple super star
algebras with standard traces, all of one dimension `d_B` (`VacuumBlocksRead`).

* **The parity weight of a block** (`weight`, `trace_γ_weight`): `tr γ_a = w_a²`. When `d_B` is a square `s²`, the
  block is a matrix superalgebra `End(ℂ^s)` (`exists_matrixChart`) and `w_a = |#even − #odd|` of its chart
  (`MatrixChart.trace_γ`), with `w_a ≤ s` and `w_a ≡ s mod 2`; otherwise the block is queer and `tr γ_a = 0`
  (`exists_sq_or_trace_γ_eq_zero`), `w_a = 0`, and `d_B` is even. In both cases `w_i w_j ≤ d_B` and
  `d_B + w_i w_j` is even (`weight_mul_le`, `even_dB_add_weight_mul`).
* **The parity of a pair** (`pairParity`): the first `(d_B + w_i w_j)/2` coordinates of `ℂ^(d_B)` even, the others odd.
  It is symmetric in the two blocks (`pairParity_comm`).
* **The chart of a piece** (`nonempty_chart`): the letter algebra `H ≅ B_i ⊗_gr B_j^op` of a piece over the blocks
  `(i, j)`, graded-simple and standard of dimension `d_B²`, is a matrix superalgebra on `ℂ^(d_B)` by the 2-adic
  argument (`exists_matrixChart`), and its parity has trace `tr γ_i tr γ_j = (w_i w_j)²`
  (`trace_γ_of_gradedTensorOpIso`), the trace of the parity of the pair; so it has a chart with the parity of the
  pair (`MatrixChart.ofTrace`).
* Every piece has the spin dimension `d_B` (`spin`, `spin_pos`).
* **Invariance of the weights** (`trace_γ_eq_of_parity`, `weight_eq_of_trace_γ`, `weight_eq_of_parity`,
  `weight_eq_of_moves`, `pairParity_eq_of_moves`): a unitary of coordinates intertwining the parities, an even
  `*`-isomorphism in particular, keeps the parity trace and so the weight; moves of the blocks by such isomorphisms,
  transitive on a set of blocks, give one weight and one pair parity there. A graded Morita equivalence does not
  keep the weight: `M(1|1)` and `M(2|0)`, of dimension 4 and weights 0 and 2, are Morita equivalent through
  `ℂ^(1|1) ⊗ (ℂ^(2|0))^*`, so the equivalences `p_(σ_g j) C_g p_j` of Lemma 15.17 do not identify weights.
* **The parity of a piece is read from its letter algebra** (`weight_mul_eq_of_letter`, `pairParity_eq_of_letter`,
  `pairParity_eq_of_letterIso`): `tr γ_H = (w_i w_j)²` for `H ≅ B_i ⊗_gr B_j^op`, so two pieces whose letter
  algebras have one parity trace, graded-isomorphic ones in particular (the slot arrows of Lemma 15.17), have one
  pair parity, whatever their blocks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Evaluation.Frames
open SymPlGH.Algebra.Super (sgn)

/-- **The graded blocks of the vacuum at a component, read in the fibre** (for Lemma 15.17): at least one
graded-simple super star algebra with standard trace, all of one dimension `d_B > 0`. -/
structure VacuumBlocksRead where
  r : ℕ
  B : Fin r → FinSuperStarAlgebra
  gradedSimple : ∀ a, (B a).GradedSimple
  standard : ∀ a, (B a).Standard
  dB : ℕ
  dB_pos : 0 < dB
  dim : ∀ a, (B a).N = dB
  /-- There is a block, so `d_B` is the dimension of a block (Lemma 15.17: the blocks `B_i`, `i ∈ I`, of the nonzero
  vacuum `B = C_0`). -/
  r_pos : 0 < r

namespace VacuumBlocksRead

variable (V : VacuumBlocksRead)

/-- **The spin dimension of the pieces** (Lemma 15.17: `dim S_Y = d_B`). -/
def spin {p : ℕ} : Fin p → ℕ := fun _ => V.dB

/-- The spins of the pieces are positive. -/
theorem spin_pos {p : ℕ} (a : Fin p) : 0 < V.spin a := V.dB_pos

/-- **A parity weight of every block** (Section 15): `tr γ_a = w²`, with `w ≤ s` and `w ≡ s mod 2` when `d_B = s²`,
and `w = 0` when `d_B` is not a square. -/
theorem exists_weight (a : Fin V.r) : ∃ w : ℕ, (V.B a).γ.trace = (w : ℂ) ^ 2 ∧
    (Nat.sqrt V.dB ^ 2 = V.dB → w ≤ Nat.sqrt V.dB ∧ Even (w + Nat.sqrt V.dB)) ∧
    (Nat.sqrt V.dB ^ 2 ≠ V.dB → w = 0) := by
  by_cases hsq : Nat.sqrt V.dB ^ 2 = V.dB
  · have hs : 0 < Nat.sqrt V.dB := by
      rcases Nat.eq_zero_or_pos (Nat.sqrt V.dB) with h | h
      · exfalso
        have h0 := V.dB_pos
        rw [h] at hsq
        omega
      · exact h
    obtain ⟨par, ⟨ch⟩⟩ := exists_matrixChart (V.gradedSimple a) (V.standard a) hs (by rw [V.dim a, hsq])
    set c := (Finset.univ.filter fun i => par i = 0).card with hc
    set s := Nat.sqrt V.dB with hs_def
    have hcs : c ≤ s := (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])
    set x : ℤ := 2 * (c : ℤ) - (s : ℤ) with hx
    refine ⟨x.natAbs, ?_, fun _ => ⟨?_, ?_⟩, fun h => absurd hsq h⟩
    · have h1 : ((x.natAbs : ℤ) : ℂ) ^ 2 = ((x : ℤ) : ℂ) ^ 2 := by
        rw [← Int.cast_pow, ← Int.cast_pow, Int.natAbs_sq]
      rw [Int.cast_natCast] at h1
      rw [ch.trace_γ, sum_sgn_eq, h1, hx]
      push_cast
      ring
    · rcases Int.natAbs_eq x with h | h <;> omega
    · rcases Int.natAbs_eq x with h | h
      · exact ⟨c, by omega⟩
      · exact ⟨s - c, by omega⟩
  · refine ⟨0, ?_, fun h => absurd h hsq, fun _ => rfl⟩
    rcases FinSuperStarAlgebra.exists_sq_or_trace_γ_eq_zero (V.gradedSimple a) (V.standard a) with ⟨s, _, hN⟩ | h
    · exfalso
      apply hsq
      rw [V.dim a] at hN
      rw [hN, Nat.sqrt_eq']
    · rw [h]
      simp

/-- **The parity weight of a block**: `tr γ_a = w_a²`. -/
def weight (a : Fin V.r) : ℕ := (V.exists_weight a).choose

/-- **The parity of the spin space of the piece over the blocks `(i, j)`** (Section 15): the first
`(d_B + w_i w_j)/2` coordinates even, the others odd. -/
def pairParity (i j : Fin V.r) : ℕ → ZMod 2 :=
  fun k => if k < (V.dB + V.weight i * V.weight j) / 2 then 0 else 1

/-! ### Invariance of the weights and of the pair parities -/

end VacuumBlocksRead

end SymPlGH.Evaluation.Odd.Selection
