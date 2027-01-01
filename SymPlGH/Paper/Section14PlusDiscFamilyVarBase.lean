module

public import SymPlGH.Paper.Section14PlusDiscFamilySyncLookup

/-! # The variable offset of a position is determined by its first leaf -/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {c d f : CExpr S} {o i j a b v v' : ℕ}

private theorem leaves_width (d : CExpr S) (o : ℕ) :
    (leavesFrom d o).length = leafCount d ∧
    ((leavesFrom d o).map fun u => nVars u.2).sum = nVars d := by
  induction d generalizing o with
  | comp f g hf hg | tensor f g hf hg =>
    simp only [leavesFrom, leafCount, List.length_append, (hf _).1, (hg _).1, List.map_append,
      List.sum_append, (hf _).2, (hg _).2]
    simp [nVars, CExpr.varKinds]
  | _ => simp [leavesFrom, leafCount]

theorem PosAt.leaf_prefix (h : PosAt c d o i v) :
    ∃ l r, leavesFrom c 0 = l ++ leavesFrom d o ++ r ∧ l.length = o ∧
      (l.map fun u => nVars u.2).sum = v := by
  induction h with
  | refl => exact ⟨[],[],by simp, rfl, rfl⟩
  | @compL x y p _ _ _ ih | @tens_l x y p _ _ _ ih =>
    obtain ⟨l,r,he,ho,hv⟩ := ih
    exact ⟨l,leavesFrom y (p + leafCount x) ++ r, by simpa only [leavesFrom, List.append_assoc] using he, ho,hv⟩
  | @compR x y p _ _ _ ih | @tens_r x y p _ _ _ ih =>
    obtain ⟨l,r,he,ho,hv⟩ := ih
    refine ⟨l ++ leavesFrom x p,r, by simpa only [leavesFrom, List.append_assoc] using he, ?_,?_⟩
    · rw [List.length_append, ho, (leaves_width _ _).1]
    · rw [List.map_append, List.sum_append, hv, (leaves_width _ _).2]

theorem PosAt.var_base (h : PosAt c d o i v) :
    (((leavesFrom c 0).take o).map fun u => nVars u.2).sum = v := by
  obtain ⟨l,r,he,ho,hv⟩ := h.leaf_prefix
  rw [he, List.append_assoc, ← ho, List.take_left, hv]

theorem PosAt.vb_eq_of_leaf (h : PosAt c d a i v) (h' : PosAt c f b j v') (he : a = b) : v = v' := by
  rw [← h.var_base, ← h'.var_base, he]

/-- Matching one common address forces equality of the variable bases. -/
theorem PosAt.vb_eq_of_read (h : PosAt c d a i v) (h' : PosAt c f b j v') {r t : ℕ} {z : ℕ × ℕ}
    (h₁ : z = (a + r,t)) (h₂ : z = (b + r,t)) : v = v' :=
  h.vb_eq_of_leaf h' (Nat.add_right_cancel (congrArg Prod.fst (h₁.symm.trans h₂)))

end SymPlGH.Paper.Section14Record
