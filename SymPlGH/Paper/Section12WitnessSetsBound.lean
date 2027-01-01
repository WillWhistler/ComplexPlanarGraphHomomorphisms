module

public import SymPlGH.Evaluation.Summation.ClassUnion

/-!
# Lemma 12.4 (witness sets of the classes), the bound on the witness sets

From a witness set of a preserved set and a test of "same class", the class union program computes a witness
set of every union of classes that is preserved (`classUnionProgram_for`; a single class is such a union). Each
witness set so computed has at most `r + 2k(|ℒ| r)²` tuples, whatever the size of the given one, where `r` bounds
the number of the classes, `k` is the number of positions and `|ℒ|` the number of the labels. The program in fact
prints at most `1 + k |ℒ|` rows (the union frame is compressed).

* `classUnionProgram_rows_le`: at most `1 + k |ℒ|` rows.
* `classUnionProgram_witness_bound`: Lemma 12.4 for the computed witness set of a preserved union of classes,
  with the printed bound.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.Record

noncomputable section

variable {C : Type} (bits : BitEncoding C) {d : ℕ}
variable (same : Program (C × (List (Fin d) × List (Fin d))) Bool
  (prodBitEncoding bits (prodBitEncoding (wordBits d) (wordBits d))) boolBitEncoding)
variable (keep : Program (C × List (Fin d)) Bool (prodBitEncoding bits (wordBits d)) boolBitEncoding)
variable (r : ℕ) (positive : 0 < r) (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)

/-- **The computed witness set is short**: whatever the given frame, the class union program prints at most
`1 + k |ℒ|` rows, `k` the number of positions (the markers of the frame) and `|ℒ| = d` the number of labels. -/
theorem classUnionProgram_rows_le (c : C) (code : RecordFrameCode d) :
    ((classUnionProgram bits same keep r positive fallback operation).run (c, code)).2.length ≤
      1 + code.1.length * d := by
  obtain ⟨markers, seeds⟩ := code
  simp only [classUnionProgram, Program.comp_run, Program.fanout_run]
  exact recordUnionFrameProgram_rowCount_le fallback operation _ _

/-- **Lemma 12.4, the bound**: from a witness set (a frame) of a preserved set, with a comparison deciding "same
class" and a test constant on the classes whose passing part is preserved, the class union program computes a
witness set of the preserved union of the passing classes, and it has at most `r + 2k(|ℒ| r)²` tuples, whatever
the size of the given witness set, `r` bounding the number of the classes and `k` the number of positions. -/
theorem classUnionProgram_witness_bound (c : C) (code : RecordFrameCode d) {n : ℕ}
    {support : (Fin n → Fin d) → Prop} {cls : (Fin n → Fin d) → Fin r}
    {pass : (Fin n → Fin d) → Prop} (frame : RecordFrameFor support code)
    (hyp : ClassUnionHypotheses bits same keep r operation c support cls pass) :
    RecordFrameFor (fun a => support a ∧ pass a)
        ((classUnionProgram bits same keep r positive fallback operation).run (c, code)) ∧
      ((classUnionProgram bits same keep r positive fallback operation).run (c, code)).2.length ≤
        r + 2 * n * (d * r) ^ 2 := by
  refine ⟨classUnionProgram_for bits same keep r positive fallback operation c code frame hyp, ?_⟩
  refine (classUnionProgram_rows_le bits same keep r positive fallback operation c code).trans ?_
  rw [frame.markers]
  have hr : 1 ≤ r := positive
  have hd : n * d ≤ 2 * n * (d * r) ^ 2 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    · have : d ≤ (d * r) ^ 2 := by
        calc d ≤ d * r := Nat.le_mul_of_pos_right d hr
          _ ≤ (d * r) ^ 2 := by
            rw [sq]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos h hr)
      calc n * d ≤ n * (d * r) ^ 2 := Nat.mul_le_mul_left n this
        _ ≤ 2 * n * (d * r) ^ 2 := by
          rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by norm_num)
  omega

end

end SymPlGH.Evaluation.Summation
