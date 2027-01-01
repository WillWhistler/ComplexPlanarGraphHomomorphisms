module

public import SymPlGH.Evaluation.Frames.FrameAppendUnitLeft
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedSplit
public import SymPlGH.Evaluation.Odd.Structure.OuterMergedPositionReading

/-!
# The right multiplications by points at the new wires (Lemmas 13.19 and 15.17)

Lemma 13.19 (opened points: the merges copy slots into new wires), Lemma 15.17.

In the frame with the pairs `J` adjoined after the old slots, read through `adjoinedSplit` with no first pairs:

* `adjoinedTupEquiv_eq_split`: the old tuple and the points of the pairs are the two parts of the split;
* `rightMulM_adjoined_tailVec`: the right multiplication by an element depending only on the labels of the pairs is
  the identity on the old tuples beside the right multiplication of the frame of the pairs;
* `tupSlotPoint_newWire`: a point at a wire of a pair is such an element;
* `adjoinedIota_tailVec`, `newWireReading_eq`: **compressed to the coordinates `ι ⊗ 1` of the frame with the pairs,
  the right multiplication by a point at a new wire is `1 ⊗ Q`**: it does not read the old reference.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F)

/-- **The old tuple and the points of the pairs of a tuple of the frame with the pairs** are the two parts of its
split with no first pairs. -/
theorem adjoinedTupEquiv_eq_split (p : ℕ) (z : F.Tup (adjoinedSort F O p)) :
    adjoinedTupEquiv F O p z = ((adjoinedSplit F O (Nat.zero_add p).symm z).1,
      pairsTupEquiv F p (adjoinedSplit F O (Nat.zero_add p).symm z).2) := by
  refine Prod.ext (adjoinedTupEquiv_split_old F O (Nat.zero_add p).symm z) (funext fun j => ?_)
  have h := adjoinedTupEquiv_split_last F O (Nat.zero_add p).symm z j
  refine (congrArg (adjoinedTupEquiv F O p z).2 (Fin.ext (Nat.zero_add j.val).symm)).trans h

/-- **The right multiplication by an element depending only on the labels of the pairs** is the identity on the old
tuples beside the right multiplication of the frame of the pairs. -/
theorem rightMulM_adjoined_tailVec (p : ℕ) (v : F.Tup (pairSorts p) → ℂ) (z z' : F.Tup (adjoinedSort F O p)) :
    rightMulM (F.frameMul (adjoinedSort F O p)) (fun y => v (adjoinedSplit F O (Nat.zero_add p).symm y).2) z z' =
      (if (adjoinedSplit F O (Nat.zero_add p).symm z).1 = (adjoinedSplit F O (Nat.zero_add p).symm z').1 then 1
        else 0) *
        rightMulM (F.frameMul (pairSorts p)) v (adjoinedSplit F O (Nat.zero_add p).symm z).2
          (adjoinedSplit F O (Nat.zero_add p).symm z').2 := by
  set R := F.tupRenumber (adjoinedSort_add_len F O (Nat.zero_add p).symm)
    (adjoinedSort_add_apply F O (Nat.zero_add p).symm) with hR
  have hs : ∀ y, adjoinedSplit F O (Nat.zero_add p).symm y = F.tupSplit (pairSorts p) (adjoinedSort F O 0) (R y) :=
    fun y => rfl
  have e1 : rightMulM (F.frameMul (adjoinedSort F O p)) (fun y => v (adjoinedSplit F O (Nat.zero_add p).symm y).2)
      z z' = rightMulM (F.frameMul (CodeFamily.appendSort (pairSorts p) (adjoinedSort F O 0)))
        (fun w => v (F.tupSplit (pairSorts p) (adjoinedSort F O 0) w).2) (R z) (R z') := by
    simp only [rightMulM, of_apply]
    rw [← R.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact congrArg₂ (· * ·) (F.frameMul_tupRenumber _ _ z z' y).symm rfl
  rw [e1, ← F.tupJoin_tupSplit (pairSorts p) (adjoinedSort F O 0) (R z),
    ← F.tupJoin_tupSplit (pairSorts p) (adjoinedSort F O 0) (R z'), F.rightMulM_tailVec]
  rfl

/-- **A point at the wire `i` of the pairs** depends only on the labels of the pairs. -/
theorem tupSlotPoint_newWire (p : ℕ) (i : Fin (2 * p)) (t : F.Pt) :
    tupSlotPoint F (adjoinedSort F O p) ⟨O.n + 2 * 0 + 2 + i.val, by omega⟩ t =
      fun y => tupSlotPoint F (pairSorts p) i t (adjoinedSplit F O (Nat.zero_add p).symm y).2 := by
  funext y
  have h := adjoinedSplit_snd_sigma F O (Nat.zero_add p).symm y i
  simp only [tupSlotPoint]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h.trans h1) h2
  · exact absurd (h.symm.trans h2) h1
  · rfl

/-- **Compressed to the coordinates of the frame with the pairs, the right multiplication by an element depending only
on the labels of the pairs is `1 ⊗ Q`.** -/
theorem adjoinedIota_tailVec (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin (Fintype.card J))
    (v : F.Tup (pairSorts (Fintype.card J)) → ℂ) :
    (adjoinedIota F O J e)ᴴ * rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J)))
        (fun y => v (adjoinedSplit F O (Nat.zero_add (Fintype.card J)).symm y).2) * adjoinedIota F O J e =
      (1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
        (rightMulM (F.frameMul (pairSorts (Fintype.card J))) v).submatrix
          (fun f => (pairsTupEquiv F (Fintype.card J)).symm (fun j => f (e.symm j)))
          (fun f => (pairsTupEquiv F (Fintype.card J)).symm (fun j => f (e.symm j))) := by
  set E := adjoinedTupEquivOf F O J e with hE
  set φ : (J → F.X false × F.X true) → F.Tup (pairSorts (Fintype.card J)) :=
    fun f => (pairsTupEquiv F (Fintype.card J)).symm (fun j => f (e.symm j)) with hφ
  set Rw := rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J)))
    (fun y => v (adjoinedSplit F O (Nat.zero_add (Fintype.card J)).symm y).2) with hRw
  have hsplit : ∀ o f, adjoinedSplit F O (Nat.zero_add (Fintype.card J)).symm (E.symm (o, f)) = (o, φ f) := by
    intro o f
    have h := adjoinedTupEquiv_eq_split F O (Fintype.card J) (E.symm (o, f))
    have h2 : E (E.symm (o, f)) = (o, f) := E.apply_symm_apply _
    have h3 : E (E.symm (o, f)) = ((adjoinedSplit F O (Nat.zero_add (Fintype.card J)).symm (E.symm (o, f))).1,
        fun j => pairsTupEquiv F (Fintype.card J)
          (adjoinedSplit F O (Nat.zero_add (Fintype.card J)).symm (E.symm (o, f))).2 (e j)) := by
      rw [show E (E.symm (o, f)) = ((adjoinedTupEquiv F O (Fintype.card J) (E.symm (o, f))).1,
        fun j => (adjoinedTupEquiv F O (Fintype.card J) (E.symm (o, f))).2 (e j)) from rfl, h]
      rfl
    have h4 := h3.symm.trans h2
    have h5 : (fun j => pairsTupEquiv F (Fintype.card J)
        (adjoinedSplit F O (Nat.zero_add (Fintype.card J)).symm (E.symm (o, f))).2 (e j)) = f := congrArg Prod.snd h4
    have h6 : (adjoinedSplit F O (Nat.zero_add (Fintype.card J)).symm (E.symm (o, f))).1 = o :=
      congrArg Prod.fst h4
    have h7 : (adjoinedSplit F O (Nat.zero_add (Fintype.card J)).symm (E.symm (o, f))).2 = φ f := by
      set x := (adjoinedSplit F O (Nat.zero_add (Fintype.card J)).symm (E.symm (o, f))).2 with hx
      show x = (pairsTupEquiv F (Fintype.card J)).symm (fun j => f (e.symm j))
      apply (pairsTupEquiv F (Fintype.card J)).injective
      rw [Equiv.apply_symm_apply]
      funext j
      rw [← h5]
      simp
    exact Prod.ext h6 h7
  have hR : Rw.submatrix E.symm E.symm = (1 : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) ⊗ₖ
      (rightMulM (F.frameMul (pairSorts (Fintype.card J))) v).submatrix φ φ := by
    ext ⟨o, f⟩ ⟨o', f'⟩
    simp only [submatrix_apply, kroneckerMap_apply, Matrix.one_apply, hRw]
    rw [rightMulM_adjoined_tailVec, hsplit, hsplit]
    rfl
  have hA : adjoinedIota F O J e = (O.res.ι ⊗ₖ (1 : Matrix (J → F.X false × F.X true)
      (J → F.X false × F.X true) ℂ)).submatrix E id := rfl
  calc (adjoinedIota F O J e)ᴴ * Rw * adjoinedIota F O J e
      = (O.res.ι ⊗ₖ (1 : Matrix (J → F.X false × F.X true) (J → F.X false × F.X true) ℂ))ᴴ *
          Rw.submatrix E.symm E.symm *
          (O.res.ι ⊗ₖ (1 : Matrix (J → F.X false × F.X true) (J → F.X false × F.X true) ℂ)) := by
        rw [hA, conjTranspose_submatrix]
        ext a b
        simp only [Matrix.mul_apply, submatrix_apply, id]
        rw [← E.symm.sum_comp]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul, ← E.symm.sum_comp]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Equiv.apply_symm_apply]
    _ = _ := by
        rw [hR, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
          Matrix.mul_one, O.res.iso, Matrix.one_mul, Matrix.mul_one]

end SymPlGH.Evaluation.Odd
