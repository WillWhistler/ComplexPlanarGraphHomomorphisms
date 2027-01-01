module

public import SymPlGH.Even.Support.CodeMoves
public import SymPlGH.Even.Support.WordAppend

/-!
# Powers of a code are dominated by its regular frame

See Theorem 42.2 and Lemma 13.19.

For a placed code `Q` with its regular frame `K`, the merges of a code wire into the slots of the frame
(`PlacedCode.mergeK`) are native maps `K D → K` whose squares sum to the identity: at a frame point and a code point
exactly one slot carries that code point (`frameMerge_dominated`). Hence `K D^m ⪯ K` by successive merges
(`framePower_dominated`), and with the normalized unit of the frame `D^m ⪯ K` (`codePower_dominated`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.CopyPartition Matrix NativeObject
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace PlacedCode

variable (Q : PlacedCode R)

/-- **The merges identify the frame with a code wire with copies of the frame** (Lemma 13.19): `K D ⪯ K`. -/
theorem frameMerge_dominated :
    Dominated (Q.regularFrame.tensor (Q.codeObj 1)) (fun _ : Fin (Q.slots + 2) => Q.regularFrame) := by
  refine ⟨Fin (Q.slots + 2), inferInstance, id, fun i => Q.mergeK i, fun i => Q.mergeK_mem i, ?_⟩
  ext ⟨k, w⟩ ⟨k₀, w₀⟩
  have entry (i : Fin (Q.slots + 2)) :
      ((Q.mergeK i)ᴴ * Q.mergeK i) (k, w) (k₀, w₀) = (Q.rightK (w 0) i * Q.rightK (w₀ 0) i) k k₀ := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Matrix.conjTranspose_apply, Q.mergeK_apply, Q.mergeK_apply, ← Matrix.conjTranspose_apply, Q.rightK_herm]
  rw [Matrix.sum_apply]
  simp only [entry, Q.rightK_mul_points]
  have hw : (w = w₀) ↔ (w 0 = w₀ 0) := by
    constructor
    · rintro rfl; rfl
    · intro h; funext j; rw [Fin.fin_one_eq_zero j]; exact h
  by_cases h : w 0 = w₀ 0
  · simp only [h, ↓reduceIte]
    rw [← Matrix.sum_apply, Q.rightK_sum]
    have e : w = w₀ := hw.2 h
    subst e
    simp [Matrix.one_apply]
  · simp only [h, ↓reduceIte, Matrix.zero_apply, Finset.sum_const_zero]
    have e : w ≠ w₀ := fun e => h (hw.1 e)
    simp [e]

/-- **Successive merges**: `K D^m ⪯ K`. -/
theorem framePower_dominated : ∀ m : ℕ,
    Dominated (Q.regularFrame.tensor (wordObj (fun _ : Unit => Q.codeObj 1) (List.replicate m ())))
      (fun _ : Unit => Q.regularFrame)
  | 0 => by
    refine Dominated.of_isometry () (runit Q.regularFrame)ᴴ (adjoint_mem Q.mirrorData (runit_mem _)) ?_
    rw [Matrix.conjTranspose_conjTranspose]
    exact runit_coiso _
  | m + 1 => by
    have a : Dominated (Q.regularFrame.tensor ((Q.codeObj 1).tensor
        (wordObj (fun _ : Unit => Q.codeObj 1) (List.replicate m ()))))
        (fun _ : Unit => (Q.regularFrame.tensor (Q.codeObj 1)).tensor
          (wordObj (fun _ : Unit => Q.codeObj 1) (List.replicate m ()))) := by
      refine Dominated.of_isometry () (assocMat _ _ _)ᴴ (adjoint_mem Q.mirrorData (assocMat_mem _ _ _)) ?_
      rw [Matrix.conjTranspose_conjTranspose]
      exact assocMat_coiso _ _ _
    refine a.trans fun _ => ?_
    have rest : Dominated (wordObj (fun _ : Unit => Q.codeObj 1) (List.replicate m ()))
        (fun _ : Unit => wordObj (fun _ : Unit => Q.codeObj 1) (List.replicate m ())) := Dominated.single () rfl
    have b := ((Q.frameMerge_dominated).tensor rest).reindex (C := fun _ : Unit =>
      Q.regularFrame.tensor (wordObj (fun _ : Unit => Q.codeObj 1) (List.replicate m ()))) (fun _ => ()) (fun _ => rfl)
    exact b.trans fun _ => framePower_dominated m

/-- **Powers of a code are dominated by its regular frame** (Theorem 42.2): `D^m ⪯ K`, by the normalized unit of the
frame and successive merges. -/
theorem codePower_dominated (m : ℕ) :
    Dominated (wordObj (fun _ : Unit => Q.codeObj 1) (List.replicate m ())) (fun _ : Unit => Q.regularFrame) := by
  have a : Dominated (wordObj (fun _ : Unit => Q.codeObj 1) (List.replicate m ()))
      (fun _ : Unit => Q.regularFrame.tensor (wordObj (fun _ : Unit => Q.codeObj 1) (List.replicate m ()))) := by
    refine Dominated.of_isometry () ((Q.frameUnit ⊗ₖ (1 : Matrix _ _ ℂ)) * lunit _)
      (comp_mem (lunit_mem _) (tensor_mem Q.frameUnit_mem (one_mem _))) ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc,
      ← Matrix.mul_assoc (_ ⊗ₖ _), ← Matrix.mul_kronecker_mul, Q.frameUnit_iso, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.one_mul]
    exact NativeObject.lunit_iso _
  exact a.trans fun _ => Q.framePower_dominated m

end PlacedCode

end SymPlGH.Even.Support
