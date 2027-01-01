module

public import SymPlGH.Paper.PrintedFirstLateC

/-!
# Lemma 50.32 in full

`lemma_50_32_printed_full` states Lemma 50.32 (the three lists) clause by clause. In (ii) the
matrix that the tables name at each entry for (Za), (Zb) and (Zc) is stated to be one of the 77
matrices, as the print says ("is equivalent to one of the 77 matrices").
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstLate

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper SymPlGH.Paper.OrderEight
open SymPlGH.Paper.PrintedForms SymPlGH.FiniteType SymPlGH.GHStatement
open SymPlGH.Paper.OrderEightSteps SymPlGH.Paper.OrderEightFamily

/-- **Lemma 50.32 (the three lists).** (i) A matrix with a core `E_j` and phases as in (PE) is
equivalent to the matrix of its row of the table, which is known. (ii) A matrix with the core `Z`
and phases as in (Za), (Zb) or (Zc) is equivalent to the matrix of its row of the tables, which is
one of the 77 matrices. (iii) A matrix with the core `Z₄` satisfying the conclusions on `μ⁽¹⁾` and
`μ⁽²⁾` and the stated exception is equivalent to one of the table, a rejected matrix. -/
theorem lemma_50_32_printed_full :
    (∀ {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}, IsQuaternaryTwinnedHadamard M → M o o = 1 →
      ∀ (j : ZMod 4) (σ : Fin 8 ≃ C), σ 0 = o →
        IsLabelledCore M o σ (canonicalCore [j, 1, 2, 2, 0, 0] 8 8) →
        ∀ (α β c : ZMod 2) (σ₀ : ZMod 2 → ZMod 2 → ZMod 2), σ₀ 0 0 = 0 →
          FormE (fun x => M (σ x) o) α β c σ₀ →
          EquivalentHere M (wordMatrix 8
              (tableRefE j α β c (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1)).word) ∧
            (tableRefE j α β c (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1)).IsKnown) ∧
    (∀ {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}, IsQuaternaryTwinnedHadamard M → M o o = 1 →
      ∀ (σ : Fin 8 ≃ C), σ 0 = o → IsLabelledCore M o σ (canonicalCore [1, 0, 2, 2, 0, 0] 8 8) →
      (∀ (α β c : ZMod 2) (σ₀ : ZMod 2 → ZMod 2 → ZMod 2), σ₀ 0 0 = 0 →
        FormZa (fun x => M (σ x) o) α β c σ₀ →
        EquivalentHere M (wordMatrix 8
          (tableRefZa α β c (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1)).word) ∧
          (tableRefZa α β c (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1)).IsRejected) ∧
      (∀ (α β γ l c : ZMod 2) (σ₀ : ZMod 2 → ZMod 2 → ZMod 2), σ₀ 0 0 = 0 →
        FormZb (fun x => M (σ x) o) α β γ l c σ₀ →
        EquivalentHere M (wordMatrix 8
          (tableRefZb γ l α β c (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1)).word) ∧
          (tableRefZb γ l α β c (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1)).IsRejected) ∧
      (∀ (α β l c : ZMod 2) (σ₀ : ZMod 2 → ZMod 2 → ZMod 2), σ₀ 0 0 = 0 →
        FormZc (fun x => M (σ x) o) α β l c σ₀ →
        EquivalentHere M (wordMatrix 8 (tableRefZc α β l c (σ₀ 1 0) (σ₀ 0 1)).word) ∧
          (tableRefZc α β l c (σ₀ 1 0) (σ₀ 0 1)).IsRejected)) ∧
    (∀ {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}, IsQuaternaryTwinnedHadamard M → M o o = 1 →
      ∀ {n : ℕ} [NeZero n], n ≤ 8 → 4 ∣ n → ∀ (σ : Fin n ≃ C), σ 0 = o →
        IsLabelledCore M o σ (canonicalCore [1, 2, 0, 0, 0, 0] 4 n) →
        (KindA (momentZ4 (fun x => M (σ x) o) 1) ∨
          (∃ ε ε', KindB (momentZ4 (fun x => M (σ x) o) 1) ε ε') ∨
          KindC (fun x => M (σ x) o) (momentZ4 (fun x => M (σ x) o) 1)) →
        MuTwoShape (momentZ4 (fun x => M (σ x) o) 2) →
        ExceptionZ4 (fun x => M (σ x) o) (momentZ4 (fun x => M (σ x) o) 1)
          (momentZ4 (fun x => M (σ x) o) 2) →
        ∃ e ∈ tableZ4 n, EquivalentHere M (ofExponents (dkdExponent (coreKx [1, 2, 0, 0, 0, 0] 4 n) e.δ)) ∧
          EquivalentHere (ofExponents (dkdExponent (coreKx [1, 2, 0, 0, 0, 0] 4 n) e.δ))
            (wordMatrix n e.ref.word) ∧ e.ref.IsRejected) := by
  obtain ⟨hE, hZ, hZ4⟩ := lemma_50_32_printed_core
  obtain ⟨ra, rb, rc⟩ := tableRefZ_rejected
  refine ⟨hE, fun hM h00 σ hσ hK => ?_, hZ4⟩
  obtain ⟨ha, hb, hc⟩ := hZ hM h00 σ hσ hK
  exact ⟨fun α β c σ₀ h0 hF => ⟨ha α β c σ₀ h0 hF, (ra _ _ _ _ _ _).1⟩,
    fun α β γ l c σ₀ h0 hF => ⟨hb α β γ l c σ₀ h0 hF, (rb _ _ _ _ _ _ _ _).1⟩,
    fun α β l c σ₀ h0 hF => ⟨hc α β l c σ₀ h0 hF, (rc _ _ _ _ _ _).1⟩⟩

/-- **Lemma 50.32 (the three lists).** The printed statement: `lemma_50_32_printed_full`. -/
alias lemma_50_32_printed := lemma_50_32_printed_full

end SymPlGH.Paper.PrintedFirstLate
