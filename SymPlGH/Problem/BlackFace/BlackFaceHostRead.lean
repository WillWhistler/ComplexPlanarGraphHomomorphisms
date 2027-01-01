module

public import SymPlGH.Problem.BlackFace.BlackFaceHostPatchValue

/-!
# Replacing the paired-leg face contraction by its product patch

Each leaf expands in the same host matrix-unit basis. Contracting
those coefficients against the ordered patch sums exactly the
original cyclic evaluations, including repeated leaf labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open Matrix SymPlGH SymPlGH.Diagram.OrderedGadget
open scoped BigOperators

variable {K C : Type} [Field K] [Fintype C] [DecidableEq C] {d : ℕ}

private theorem hostBasisProducts_expand (index : Domain d ≃ C × C) (n : ℕ)
    (leaves : Fin (n+1) → Matrix C C K) :
    (∑ word : Fin (n+1) → Domain d,
       (∏ i, leaves i (index (word i)).1 (index (word i)).2) •
          labelledPathProduct n (fun i => hostMatrixUnit index (word i))) = labelledPathProduct n leaves := by
  induction n with
  | zero =>
    simp only [labelledPathProduct]
    calc
      _ = ∑ x : Domain d, leaves 0 (index x).1 (index x).2 • hostMatrixUnit index x :=
        by
          apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Domain d))
          intro word
          change (∏ i : Fin 1, leaves i (index (word i)).1 (index (word i)).2) •
            hostMatrixUnit index (word 0) = leaves 0 (index (word 0)).1 (index (word 0)).2 •
              hostMatrixUnit index (word 0)
          rw [Fin.prod_univ_one]
      _ = _ := hostMatrixUnit_expansion index (leaves 0)
  | succ n ih =>
    let entry (i : Fin (n+2)) (x : Domain d) := leaves i (index x).1 (index x).2
    let tailProduct (word : Fin (n+1) → Domain d) :=
      labelledPathProduct n (fun i => hostMatrixUnit (K := K) index (word i))
    let tailWeight (word : Fin (n+1) → Domain d) := ∏ i, entry i.succ (word i)
    calc
      _ = ∑ p : Domain d × (Fin (n+1) → Domain d),
          (entry 0 p.1 * tailWeight p.2) • (hostMatrixUnit index p.1 * tailProduct p.2) := by
        apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+2) => Domain d)).symm
        intro word
        dsimp only [entry,tailProduct,tailWeight]
        rw [Fin.prod_univ_succ,labelledPathProduct]
        rfl
      _ = (∑ x : Domain d, entry 0 x • hostMatrixUnit index x) *
          (∑ word : Fin (n+1) → Domain d, tailWeight word • tailProduct word) := by
        rw [Fintype.sum_prod_type,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        rw [Matrix.mul_sum]
        apply Finset.sum_congr rfl
        intro word _
        rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      _ = _ := by
        dsimp only [entry,tailWeight,tailProduct]
        rw [hostMatrixUnit_expansion,ih,labelledPathProduct]

/-- For arbitrary matrix leaves, the actual outer-plane product
patch replaces the cyclic contraction exactly in walk order. -/
theorem blackFaceClosedHostPatch_eq_cycle (index : Domain d ≃ C × C) (n : ℕ)
    (leaves : Fin (n+1) → Matrix C C K) :
    (∑ word : Fin (n+1) → Domain d,
      (blackFaceClosedHostPatch (hostProductTensor index) (hostTraceTensor index) n).evaluate word *
        (∏ i, leaves i (index (word i)).1 (index (word i)).2)) =
    ∑ colours : Fin (n+1) → C, ∏ i, leaves i (colours i) (colours (labelledCycleNext n i)) := by
  rw [labelledCycleContraction_eq_trace,← labelledPathProduct_eq_listProd]
  simp_rw [blackFaceClosedHostPatch_matrixUnit_value]
  have trace := congrArg Matrix.trace (hostBasisProducts_expand index n leaves)
  simp only [Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul] at trace
  rw [← trace]
  apply Finset.sum_congr rfl
  intro word _
  exact mul_comm _ _

end SymPlGH.Record
