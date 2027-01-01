module

public import SymPlGH.Source.Permutation.PermutationNonloopEdgeRotation
public import SymPlGH.Source.Permutation.PermutationMarkedWordErasure
public import PlanarHom.RotationRowEnding

/-!
# The cyclic word after contracting a nonloop edge

The old cyclic words start at the two paired ports. Splicing their
successors and erasing both ports gives the left tail followed by the
right tail, with the unaffected cycles left at their original darts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.Permutation

open PlanarHom.FinitePermutationCycles

variable {A : Type} [decA : DecidableEq A]

private theorem eraseReturnPoint_mul_of_fixed (P Q : Equiv.Perm A) (a : A) (h : Q a = a) :
    eraseReturnPoint (P * Q) a = eraseReturnPoint P a * Q := by
  unfold eraseReturnPoint
  rw [Equiv.Perm.mul_apply, h, mul_assoc]

private theorem eraseReturnPoint_formPerm_snoc (initial : List A) (a : A)
    (nodup : (initial ++ [a]).Nodup) :
    eraseReturnPoint (initial ++ [a]).formPerm a = initial.formPerm := by
  cases initial with
  | nil => simp [eraseReturnPoint]; rfl
  | cons h t =>
      simpa only [List.cons_append] using eraseReturnPoint_formPerm_last h a t nodup

/-- Full-carrier return-point erasure agrees with deleting the two
distinct points on their actual survivor subtype. -/
theorem erasePair_apply_val_eq_eraseReturnPoint (P : Equiv.Perm A) (a b : A)
    (distinct : a ≠ b) (x : PairSurvivor a b) :
    (erasePair P a b distinct x).val = eraseReturnPoint (eraseReturnPoint P a) b x.val := by
  let Q := eraseReturnPoint P a
  have hvalue (y : {j : A // j ≠ a}) : (erasePoint P a y).val = Q y.val := rfl
  rw [erasePair_apply_val]
  by_cases he : Q x.val = b
  · have hstage : erasePoint P a (pairSurvivorAfterFirst x) = secondAfterFirst distinct :=
      Subtype.ext ((hvalue _).trans he)
    rw [ite_eq_left hstage, hvalue]
    change Q b = Equiv.swap b (Q b) (Q x.val)
    rw [he, Equiv.swap_apply_left]
  · have hstage : erasePoint P a (pairSurvivorAfterFirst x) ≠ secondAfterFirst distinct := by
      intro eq
      exact he ((hvalue _).symm.trans (congrArg Subtype.val eq))
    rw [ite_eq_right hstage, hvalue]
    change Q x.val = Equiv.swap b (Q b) (Q x.val)
    exact (Equiv.swap_apply_of_ne_of_ne he (fun eq => x.prop.2 (Q.injective eq))).symm

private theorem formPerm_move_head_to_last (a : A) (xs : List A) (nodup : (a :: xs).Nodup) :
    (xs ++ [a]).formPerm = (a :: xs).formPerm := by
  symm
  exact List.formPerm_eq_of_isRotated nodup
    (by simpa only [List.singleton_append] using
      (List.isRotated_append : ([a] ++ xs) ~r (xs ++ [a])))

variable [Fintype A]

/-- When two rows are merged along their heads, the actual survivor
rotation is the concatenation of their tails in that order. The
permutation on the other rows is transported without change. -/
theorem contractNonloopRotation_apply_val_of_contour_heads
    (left right : List A) (a b : A) (distinct : a ≠ b)
    (nodup : ((a :: left) ++ (b :: right)).Nodup)
    (other : Equiv.Perm A) (ha : other a = a) (hb : other b = b)
    (x : PairSurvivor a b) :
    let P := ((a :: left).formPerm * (b :: right).formPerm) * other
    (contractNonloopRotation P a b distinct x).val = ((left ++ right).formPerm * other) x.val := by
  have hdec : decA = Classical.decEq A := Subsingleton.elim _ _
  subst decA
  classical
  let O := (a :: left).formPerm * (b :: right).formPerm
  let P := O * other
  let joined := left ++ [a] ++ right ++ [b]
  have hswap : other * Equiv.swap a b = Equiv.swap a b * other := by
    rw [Equiv.mul_swap_eq_swap_mul, ha, hb]
  have hnot : a ∉ right ++ [b] := by
    have hdisj := List.disjoint_of_nodup_append nodup
    intro h
    exact hdisj (show a ∈ a :: left from List.mem_cons_self)
      (by simpa only [List.mem_append, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, false_or, or_comm] using h)
  have hmerge : joined.formPerm = O * Equiv.swap a b := by
    have h := formPerm_append_endings left right a b hnot
    rw [formPerm_move_head_to_last a left (List.nodup_append.mp nodup).1,
      formPerm_move_head_to_last b right (List.nodup_append.mp nodup).2.1] at h
    exact h
  have hjoined : Equiv.swap (P a) (P b) * P = joined.formPerm * other := by
    rw [← Equiv.mul_swap_eq_swap_mul, hmerge]
    change (O * other) * Equiv.swap a b = (O * Equiv.swap a b) * other
    rw [mul_assoc, hswap, ← mul_assoc]
  have hrotation : ((left ++ [a]) ++ (right ++ [b])).Nodup := by
    have hleft : (left ++ [a]).Perm (a :: left) := List.perm_append_comm
    have hright : (right ++ [b]).Perm (b :: right) := List.perm_append_comm
    exact (hleft.append hright).nodup_iff.mpr nodup
  have hotherOrder : (right ++ [b] ++ left ++ [a]).Nodup := by
    simpa only [List.append_assoc] using List.nodup_append_comm.mp hrotation
  have hjoinedCut : joined.formPerm = (right ++ [b] ++ left ++ [a]).formPerm := by
    simpa only [joined, List.append_assoc] using
      List.formPerm_eq_of_isRotated hrotation List.isRotated_append
  have hsecond : (right ++ b :: left).Nodup := by
    simpa only [List.append_assoc, List.singleton_append] using (List.nodup_append.mp hotherOrder).1
  have hcut : (right ++ b :: left).formPerm = (b :: left ++ right).formPerm :=
    List.formPerm_eq_of_isRotated hsecond
      (by simpa only [List.cons_append] using
        (List.isRotated_append : (right ++ (b :: left)) ~r ((b :: left) ++ right)))
  have hcutNodup : (b :: left ++ right).Nodup := by
    simpa only [List.cons_append] using
      (List.nodup_append_comm.mp hsecond)
  have hremove : eraseReturnPoint (eraseReturnPoint joined.formPerm a) b = (left ++ right).formPerm := by
    rw [hjoinedCut, eraseReturnPoint_formPerm_snoc (right ++ [b] ++ left) a hotherOrder,
      show right ++ [b] ++ left = right ++ b :: left by simp, hcut]
    exact eraseReturnPoint_formPerm_head b (left ++ right) hcutNodup
  change (contractNonloopRotation P a b distinct x).val = _
  rw [contractNonloopRotation, erasePair_apply_val_eq_eraseReturnPoint, hjoined,
    eraseReturnPoint_mul_of_fixed _ _ _ ha, eraseReturnPoint_mul_of_fixed _ _ _ hb, hremove]

end SymPlGH.Source.Permutation
