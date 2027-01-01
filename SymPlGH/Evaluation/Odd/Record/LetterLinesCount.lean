module

public import SymPlGH.Evaluation.Odd.Record.ComplexLetterLinesExist

/-!
# Two-sided readers of rank one make lines

Lemma 13.23 (the integer
argument), Lemma 13.23.

For complex record data with matrix units `e_(b,j,k)` and letter lines (`LetterLines`), the
multiplicities `m_(b,c)` of a reader range `Θ_i F(Y_a)` are read off two traces:

* `trace_lam_reader`: `tr(λ(e_(b,0,0)) Θ_i) = ∑_c m_(b,c) n_c`, the dimension of
  `e_(b,0,0) Θ_i F(Y_a)` (the left multiplicity of the block `b`);
* `trace_rho_reader`: `tr(ρ(e_(c,0,0)) Θ_i) = ∑_b m_(b,c) n_b`, the dimension of
  `Θ_i F(Y_a) e_(c,0,0)`.

A letter is a two-sided line of rank one (`TwoSidedLine`) when for every reader these are at most
`n_b` and `n_c`. Then (`mult_le_one_of_twoSided`, `mult_partial_of_twoSided`) the multiplicity matrix
is a partial permutation: `m_(b,c) > 0` forces `n_b ≤ n_c ≤ n_b`, then `m_(b,c) = 1` and no other
block in the row or the column (Lemma 13.23).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix
open scoped Kronecker Matrix

variable {C : ComplexRecordData} {U : C.ReferenceUnits}

/-- The trace of a matrix against a spanning orthonormal family: if `Θ v = ∑ ⟨w_s, v⟩ w_s` for all
`v`, then `tr(A Θ) = ∑ ⟨w_s, A w_s⟩`. -/
theorem trace_mul_of_expand {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι]
    (A Θ : Matrix X X ℂ) (w : ι → X → ℂ) (h : ∀ v, Θ *ᵥ v = ∑ s, cinner (w s) v • w s) :
    (A * Θ).trace = ∑ s, cinner (w s) (A *ᵥ w s) := by
  have hΘ : ∀ p q, Θ p q = ∑ s, starRingEnd ℂ (w s q) * w s p := by
    intro p q
    have := congrFun (h (Pi.single q 1)) p
    simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cinner] at this
    rw [this]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hΘ, cinner, mulVec, dotProduct, Finset.mul_sum,
    ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun x => (x.2.2, x.1, x.2.1), fun y => (y.2.1, y.2.2, y.1), fun _ => rfl,
    fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

/-- The lines of a reader as one family. -/
abbrev LetterLines.lineAt (M : C.LetterLines U) (a : Fin C.letters) (i : Fin (C.slots (C.letterSort a)))
    (s : Σ b : Fin U.blocks, Σ c : Fin U.blocks, Fin (M.mult a i b c) × Fin (U.size b) × Fin (U.size c)) :
    Fin C.rdim × Fin (C.letterDim a) → ℂ :=
  M.line a i s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2

/-- A reader applied to a vector is the sum of the projections of the vector on the lines of the reader. -/
theorem LetterLines.reader_expand' (M : C.LetterLines U) (a : Fin C.letters)
    (i : Fin (C.slots (C.letterSort a))) (v : Fin C.rdim × Fin (C.letterDim a) → ℂ) :
    C.reader a i *ᵥ v = ∑ s, cinner (M.lineAt a i s) v • M.lineAt a i s := by
  rw [M.reader_expand]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]

/-- **The left multiplicity of a block**: `tr(λ(e_(b,0,0)) Θ_i) = ∑_c m_(b,c) n_c`. -/
theorem trace_lam_reader (M : C.LetterLines U) (a : Fin C.letters) (i : Fin (C.slots (C.letterSort a)))
    (b : Fin U.blocks) :
    (C.lam a (U.unit b (U.first b) (U.first b)) * C.reader a i).trace =
      ∑ c, (M.mult a i b c : ℂ) * U.size c := by
  rw [trace_mul_of_expand _ _ _ (M.reader_expand' a i)]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, M.line_left]
  rw [Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun c _ => ?_
    simp [apply_ite, cinner_zero_right, M.line_orthonormal]
  · intro b' _ hb
    simp [Ne.symm hb, cinner_zero_right]
  · simp

/-- **The right multiplicity of a block**: `tr(ρ(e_(c,0,0)) Θ_i) = ∑_b m_(b,c) n_b`. -/
theorem trace_rho_reader (M : C.LetterLines U) (a : Fin C.letters) (i : Fin (C.slots (C.letterSort a)))
    (c : Fin U.blocks) :
    (C.rho a (U.unit c (U.first c) (U.first c)) * C.reader a i).trace =
      ∑ b, (M.mult a i b c : ℂ) * U.size b := by
  rw [trace_mul_of_expand _ _ _ (M.reader_expand' a i)]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, M.line_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single c]
  · simp [apply_ite, cinner_zero_right, M.line_orthonormal]
  · intro c' _ hc
    simp [Ne.symm hc, cinner_zero_right]
  · simp

/-- **(for Lemma 14.32), the integer argument**: a nonnegative integer matrix whose rows and columns
weighted by positive sizes are bounded by the sizes is a partial permutation matrix. -/
theorem partialPerm_of_bounds {ι : Type} [Fintype ι] [DecidableEq ι] (m : ι → ι → ℕ) (n : ι → ℕ)
    (npos : ∀ b, 0 < n b) (hL : ∀ b, ∑ c, m b c * n c ≤ n b) (hR : ∀ c, ∑ b, m b c * n b ≤ n c) :
    (∀ b c, m b c ≤ 1) ∧ (∀ b b' c, 0 < m b c → 0 < m b' c → b = b') := by
  have rowTerm : ∀ b c, m b c * n c ≤ n b := fun b c =>
    le_trans (Finset.single_le_sum (f := fun c => m b c * n c) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)) (hL b)
  have colTerm : ∀ b c, m b c * n b ≤ n c := fun b c =>
    le_trans (Finset.single_le_sum (f := fun b => m b c * n b) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ b)) (hR c)
  have same : ∀ b c, 0 < m b c → n b = n c := by
    intro b c h
    have h1 : n c ≤ n b := le_trans (Nat.le_mul_of_pos_left _ h) (rowTerm b c)
    have h2 : n b ≤ n c := le_trans (Nat.le_mul_of_pos_left _ h) (colTerm b c)
    omega
  refine ⟨fun b c => ?_, fun b b' c hb hb' => ?_⟩
  · rcases Nat.eq_zero_or_pos (m b c) with h | h
    · omega
    · have e := same b c h
      have := rowTerm b c
      rw [e] at this
      exact (Nat.mul_le_mul_right_iff (npos c)).mp (by simpa using this)
  · by_contra hne
    have e := same b c hb
    have e' := same b' c hb'
    have pair : m b c * n b + m b' c * n b' ≤ ∑ b'', m b'' c * n b'' := by
      rw [← Finset.sum_pair (f := fun x => m x c * n x) hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    have h1 : n b ≤ m b c * n b := Nat.le_mul_of_pos_left _ hb
    have h2 : n b' ≤ m b' c * n b' := Nat.le_mul_of_pos_left _ hb'
    have := hR c
    have := npos c
    omega

/-- **A two-sided letter of rank one** (Lemma 13.23): for every reader `Θ_i` the
left multiplicity `tr(λ(e_(b,0,0)) Θ_i)` of every block is at most its size `n_b`, and the right
multiplicity `tr(ρ(e_(c,0,0)) Θ_i)` at most `n_c`. -/
def TwoSidedLine (U : C.ReferenceUnits) (a : Fin C.letters) : Prop :=
  ∀ i, (∀ b, ((C.lam a (U.unit b (U.first b) (U.first b)) * C.reader a i).trace).re ≤ U.size b) ∧
    (∀ c, ((C.rho a (U.unit c (U.first c) (U.first c)) * C.reader a i).trace).re ≤ U.size c)

/-- **A two-sided letter of rank one is a partial Morita line** (Lemma 13.23): its multiplicities are
at most one and form a partial bijection of blocks. -/
theorem LetterLines.partialPerm_of_twoSided (M : C.LetterLines U) {a : Fin C.letters}
    (h : TwoSidedLine U a) (i : Fin (C.slots (C.letterSort a))) :
    (∀ b c, M.mult a i b c ≤ 1) ∧ (∀ b b' c, 0 < M.mult a i b c → 0 < M.mult a i b' c → b = b') := by
  refine partialPerm_of_bounds (M.mult a i) U.size U.size_pos (fun b => ?_) (fun c => ?_)
  · have t := (h i).1 b
    rw [trace_lam_reader M] at t
    have e : (∑ c, (M.mult a i b c : ℂ) * U.size c) = ((∑ c, M.mult a i b c * U.size c : ℕ) : ℂ) := by
      push_cast; rfl
    rw [e, Complex.natCast_re] at t
    exact_mod_cast t
  · have t := (h i).2 c
    rw [trace_rho_reader M] at t
    have e : (∑ b, (M.mult a i b c : ℂ) * U.size b) = ((∑ b, M.mult a i b c * U.size b : ℕ) : ℂ) := by
      push_cast; rfl
    rw [e, Complex.natCast_re] at t
    exact_mod_cast t

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
