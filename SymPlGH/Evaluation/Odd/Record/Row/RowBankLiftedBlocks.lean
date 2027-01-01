module

public import SymPlGH.Evaluation.Odd.Record.Row.RowBankLifted
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTablesLedgers

/-!
# The bank of the full rows at lifts with its blocks and columns

Lemma 15.23 and Theorem 13.30. The full rows of the consistent nodes at lifts lie in every bank containing
the full bank vectors of the stored lists `α_g A_t` (`inLines_fullRowOfL`). Over a finite group of lifts these vectors
form a finite family, so one bank of nonzero representatives drawn from the family contains them
(`exists_bank_of_fintype_mem`), and every representative lies at one input block and one output column, those of the
corners of its bank vector (`MoritaLines.fullBankVecM_support`, `exists_fullRowBankL_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A full bank vector of two corners lies at one input block and one output column**: the block of `x₀` and the
column of the pivot `z`. -/
theorem MoritaLines.fullBankVecM_support (M : MoritaLines R laws) (ψ₁ ψ₂ : Matrix R.Reg R.Reg L.K)
    (x₀ z₀ x z : M.UnitIdx) (q : M.UnitIdx × (M.UnitIdx × M.UnitIdx)) (h : M.fullBankVecM ψ₁ ψ₂ x₀ z₀ x z q ≠ 0) :
    q.1.1 = x₀.1 ∧ q.2.2.1 = z.1 := by
  unfold MoritaLines.fullBankVecM at h
  split_ifs at h with hq
  · refine ⟨hq, ?_⟩
    obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hb := right_ne_zero_of_mul hm
    unfold MoritaLines.bankVecM at hb
    have hr := right_ne_zero_of_mul hb
    unfold MoritaLines.rightCoef at hr
    split_ifs at hr with hz
    · exact hz.symm
    · exact absurd rfl hr
  · exact absurd rfl h

/-- **The bank of the full rows at lifts with its blocks and columns** (Theorem 13.30): over a finite group of lifts, a
finite bank of nonzero full rows, each at one input block and one output column, containing every multiple of the full
bank vector of two stored lists `α_g A_t`; by `inLines_fullRowOfL` it contains the full row of every consistent node at
lifts keeping the selected parts. -/
theorem exists_fullRowBankL_blocks (M : MoritaLines R laws) {H : Type} [Finite H] (A : H → Matrix R.Reg R.Reg L.K) :
    ∃ (n : ℕ) (rep : Fin n → M.FullRow) (inBlock outCol : Fin n → Fin M.blocks), (∀ r, rep r ≠ 0) ∧
      (∀ r q, rep r q ≠ 0 → q.1.1 = inBlock r) ∧ (∀ r q, rep r q ≠ 0 → q.2.2.1 = outCol r) ∧
      ∀ (g₁ : R.Perms) (t₁ : H) (g₂ : R.Perms) (t₂ : H) (x₀ z₀ x z : M.UnitIdx) (μ : L.K),
        InRowBank rep (μ • M.fullBankVecM (storedList R A g₁ t₁) (storedList R A g₂ t₂) x₀ z₀ x z) := by
  classical
  have : Fintype H := Fintype.ofFinite H
  obtain ⟨n, rep, hne, hmem, hrep⟩ := exists_bank_of_fintype_mem
    (fun t : R.Perms × H × R.Perms × H × M.UnitIdx × M.UnitIdx × M.UnitIdx × M.UnitIdx =>
      M.fullBankVecM (storedList R A t.1 t.2.1) (storedList R A t.2.2.1 t.2.2.2.1) t.2.2.2.2.1 t.2.2.2.2.2.1
        t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2)
  choose t ht using hmem
  refine ⟨n, rep, fun r => (t r).2.2.2.2.1.1, fun r => (t r).2.2.2.2.2.2.2.1, hne, ?_, ?_, ?_⟩
  · intro r q hq
    rw [ht r] at hq
    exact (M.fullBankVecM_support _ _ _ _ _ _ q hq).1
  · intro r q hq
    rw [ht r] at hq
    exact (M.fullBankVecM_support _ _ _ _ _ _ q hq).2
  · intro g₁ t₁ g₂ t₂ x₀ z₀ x z μ
    exact hrep (g₁, t₁, g₂, t₂, x₀, z₀, x, z) μ

end SymPlGH.Evaluation.Odd.Record
