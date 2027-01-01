module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeVerts

/-!
# The unshaded bigon on records: the darts after the merge (Theorem 14.10)

The state after the merge is enumerated by `wbCode` (`merge_darts`): its rotation, pairing, shores and colours are
those of the code at the ranks, and the names of its black corners are those of the code, the merged corners taking
the names of the surviving `P` and `Q`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **The darts after the merge are enumerated by `wbCode`**, by rank, with the names of the black corners. -/
theorem merge_darts {st : OState D} {pl : MergePlan D} (inv : StateInv Kt letters decs PM st)
    (dat : MergeData st pl) (move : BigonAt st.S st.OuterP pl.d) {c : DartCode} (e : D ≃ Fin c.count)
    (hL : ∀ x, (e (st.S.left x)).val = c.left.getD (e x) 0) (hR : ∀ x, (e (st.S.right x)).val = c.right.getD (e x) 0)
    (hS : ∀ x, st.C.shore x = c.shore.getD (e x) false) (hC : ∀ x, st.C.faceColour x = c.shaded.getD (e x) false)
    (hN : ∀ x, st.black x = true → st.cname x = c.cornerNames.getD (e x) 0) :
    ∃ e' : (move.cut st.C).Dart ≃ Fin (wbCode c (e pl.d)).count,
      (∀ y, (e' y).val = rankBelow (ubKeep c (e pl.d)) (e ((move.cut st.C).flag y))) ∧
      (∀ y, (e' ((st.mgNext Kt move).S.left y)).val = (wbCode c (e pl.d)).left.getD (e' y) 0) ∧
      (∀ y, (e' ((st.mgNext Kt move).S.right y)).val = (wbCode c (e pl.d)).right.getD (e' y) 0) ∧
      (∀ y, (st.mgNext Kt move).C.shore y = (wbCode c (e pl.d)).shore.getD (e' y) false) ∧
      (∀ y, (st.mgNext Kt move).C.faceColour y = (wbCode c (e pl.d)).shaded.getD (e' y) false) ∧
      (∀ y, (st.mgNext Kt move).black y = true →
        (st.mgNext Kt move).cname y = (wbCode c (e pl.d)).cornerNames.getD (e' y) 0) := by
  set flag := (move.cut st.C).flag
  have hkeep : ∀ x, (∃ y, flag y = x) → ubKeep c (e pl.d) (e x) = true := fun x hx =>
    (ubKeep_flag move c e hL hR (Or.inl rfl) x).1 hx
  have hz : c.Linv (c.Linv (e pl.d)) < c.count ∧ ubKeep c (e pl.d) (c.Linv (c.Linv (e pl.d))) = true := by
    have h : c.Linv (c.Linv (e pl.d).val) = (e (st.mgKz pl)).val := by
      rw [DartCode.Linv_enum e hL, DartCode.Linv_enum e hL]; rfl
    rw [h]
    exact ⟨(e _).isLt, hkeep _ (dat.surv_x inv move List.mem_cons_self)⟩
  have hb : c.Linv (c.R (e pl.d)) < c.count ∧ ubKeep c (e pl.d) (c.Linv (c.R (e pl.d))) = true := by
    have h : c.Linv (c.R (e pl.d).val) = (e (st.mgKb pl)).val := by
      have : c.R (e pl.d).val = (e (st.S.right pl.d)).val := (hR pl.d).symm
      rw [this, DartCode.Linv_enum e hL]; rfl
    rw [h]
    exact ⟨(e _).isLt, hkeep _ (dat.surv_y inv move List.mem_cons_self)⟩
  obtain ⟨e', h₁, h₂, h₃, h₄, h₅, h₆⟩ := wbCode_cut move c e hL hR hS hC (Or.inl rfl) hz hb
  refine ⟨e', h₁, h₂, h₃, h₄, h₅, fun y hy => ?_⟩
  rw [h₆]
  have hby : st.black (flag y) = true := by rw [← OState.onCut_black]; exact hy
  show st.mgCname pl (flag y) = _
  rw [wbName_enum e hL hR pl.d (flag y)]
  unfold OState.mgCname
  by_cases hx : flag y = st.S.left⁻¹ (st.S.left⁻¹ pl.d)
  · rw [if_pos hx, hx]
    show Function.update _ (st.mgKz pl) _ (st.mgKz pl) = _
    rw [Function.update_self, hN _ (dat.black_d inv)]
  · rw [if_neg hx]
    have hx' : flag y ≠ st.mgKz pl := hx
    rw [Function.update_of_ne hx']
    by_cases hy' : flag y = st.S.left⁻¹ (st.S.right pl.d)
    · rw [if_pos hy', hy']
      show Function.update _ (st.mgKb pl) _ (st.mgKb pl) = _
      rw [Function.update_self, hN _ (dat.black_e inv)]
    · rw [if_neg hy']
      have hy'' : flag y ≠ st.mgKb pl := hy'
      rw [Function.update_of_ne hy'', hN _ hby]

end SymPlGH.Paper.Section14Record
