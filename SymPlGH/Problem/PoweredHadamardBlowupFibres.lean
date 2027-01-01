module

public import SymPlGH.Problem.ClassDiamondPhysicalExtraction

/-!
# Uniform row fibres from the transposed Hadamard blow-up

Proportionality is detected on both shores by the actual powered
table. The two representations therefore use the same partitions,
even when their quotient classes have different names.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.HadamardBlowup

open scoped Matrix

variable {q : ℕ} {N : Fin q → Fin q → ℂ}

/-- Every column multiplicity of a Hadamard blowup is positive. -/
theorem columnMultiplicity_pos (B : HadamardBlowup N) (positive : 0 < q) :
    0 < B.columnMultiplicity := by
  let a : Fin q := ⟨0, positive⟩
  rw [← B.columnCard (B.columnClass a)]
  let _ : Nonempty {i // B.columnClass i = B.columnClass a} := ⟨⟨a, rfl⟩⟩
  exact Nat.card_pos

/-- The column class map of a Hadamard blowup is surjective when `q` is positive. -/
theorem columnClass_surjective (B : HadamardBlowup N) (positive : 0 < q) :
    Function.Surjective B.columnClass := by
  intro c
  have card : 0 < Nat.card {a // B.columnClass a = c} := by
    rw [B.columnCard]
    exact B.columnMultiplicity_pos positive
  obtain ⟨a⟩ := (Nat.card_pos_iff.mp card).1
  exact ⟨a.val, a.property⟩

/-- The row class labels detect proportionality independently of
row repetitions. -/
theorem rowClass_eq_iff_proportional (B : HadamardBlowup N) (i j : Fin q) :
    B.rowClass i = B.rowClass j ↔ RectRowProportional N i j := by
  constructor
  · intro eq
    refine ⟨B.left i / B.left j,
      div_ne_zero (nonzero_of_unitary (B.leftUnit i)) (nonzero_of_unitary (B.leftUnit j)), ?_⟩
    intro k
    rw [B.table i k, B.table j k, eq]
    field_simp [nonzero_of_unitary (B.leftUnit j)]
  · intro related
    by_contra apart
    exact (B.rowProportional_iff_pairing_ne_zero i j).mp related
      (B.pairing_of_distinct_rows i j apart)

/-- Surjectivity on the opposite shore lets every column class be
read off the same powered table by proportionality. -/
theorem columnClass_eq_iff_proportional (B : HadamardBlowup N)
    (rowOnto : Function.Surjective B.rowClass) (i j : Fin q) :
    B.columnClass i = B.columnClass j ↔ RectColumnProportional N i j := by
  constructor
  · intro eq
    obtain ⟨a, unit, read⟩ := B.columnProportional_of_sameClass i j eq
    exact ⟨a, nonzero_of_unitary unit, read⟩
  · rintro ⟨a, live, read⟩
    by_contra apart
    let b := a * B.right j / B.right i
    have liveB : b ≠ 0 := div_ne_zero (mul_ne_zero live (nonzero_of_unitary (B.rightUnit j)))
      (nonzero_of_unitary (B.rightUnit i))
    have agree (k : Fin B.order) : B.core k (B.columnClass i) = b * B.core k (B.columnClass j) := by
      obtain ⟨u, rfl⟩ := rowOnto k
      have compare := read u
      change N u i = a * N u j at compare
      rw [B.table u i, B.table u j] at compare
      dsimp [b]
      apply mul_right_cancel₀ (nonzero_of_unitary (B.rightUnit i))
      field_simp [nonzero_of_unitary (B.rightUnit i)]
      apply mul_left_cancel₀ (nonzero_of_unitary (B.leftUnit u))
      calc
        _ = B.left u * B.core (B.rowClass u) (B.columnClass i) * B.right i := by ring
        _ = _ := compare
        _ = _ := by ring
    have gram : complexRowPairing B.coreᵀ (B.columnClass i) (B.columnClass j) =
        b * complexRowPairing B.coreᵀ (B.columnClass j) (B.columnClass j) := by
      unfold complexRowPairing
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by simp only [Matrix.transpose_apply, agree k, mul_assoc])
    rw [complexRowPairing_hadamard _ B.hadamard.transpose, complexRowPairing_hadamard _ B.hadamard.transpose,
      ite_eq_right apart, ite_eq_left rfl] at gram
    exact mul_ne_zero liveB (Nat.cast_ne_zero.mpr (B.columnClass j).isLt.pos.ne') gram.symm

/-- A transposed chart supplies uniform counts for the row classes
of the original chart, with no comparison of the class label sets. -/
theorem rowCard_eq_transposeColumnMultiplicity (B : HadamardBlowup N)
    (C : HadamardBlowup (fun i j => N j i))
    (rowOnto : Function.Surjective B.rowClass) (transposeRowOnto : Function.Surjective C.rowClass)
    (a : Fin B.order) : Nat.card {i // B.rowClass i = a} = C.columnMultiplicity := by
  obtain ⟨u, rfl⟩ := rowOnto a
  have same (i : Fin q) : B.rowClass i = B.rowClass u ↔ C.columnClass i = C.columnClass u :=
    (B.rowClass_eq_iff_proportional i u).trans
      (C.columnClass_eq_iff_proportional transposeRowOnto i u).symm
  exact (Nat.card_congr (Equiv.subtypeEquivRight same)).trans (C.columnCard (C.columnClass u))

end SymPlGH.TwoSorted.HadamardBlowup
