module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeInvFaces

/-!
# The unshaded bigon on records: the items after the merge (Theorem 14.10, `The diagram`)

The items of the readings after the merge on records (`Record.mergeOp`) are those before it without the far side of
the crossing of the deleted `P` and its near side (when `P` has its crossing); the items of the trees after the merge
are those before it without the items of the chain of `P`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-! ## Lists -/

theorem eraseIdx_append_cons {α : Type} : ∀ (A : List α) (x : α) (B : List α),
    (A ++ x :: B).eraseIdx A.length = A ++ B
  | [], _, _ => rfl
  | a :: A, x, B => by simp [eraseIdx_append_cons A x B]

theorem modify_append_cons {α : Type} (φ : α → α) : ∀ (A : List α) (x : α) (B : List α),
    (A ++ x :: B).modify A.length φ = A ++ φ x :: B
  | [], _, _ => rfl
  | a :: A, x, B => by simp [List.modify_succ_cons, modify_append_cons φ A x B]

/-- A list is its part before an index, the element there, and the rest. -/
theorem split_at {α : Type} (l : List α) {k : ℕ} (hk : k < l.length) :
    l = l.take k ++ (l[k]'hk) :: l.drop (k + 1) ∧ (l.take k).length = k := by
  refine ⟨by rw [← List.drop_eq_getElem_cons hk, List.take_append_drop], by simp; omega⟩

theorem perm_flatMap_eraseIdx {α β : Type} (h : α → List β) (A : List α) (x : α) (B : List α) :
    (((A ++ x :: B).eraseIdx A.length).flatMap h ++ h x).Perm ((A ++ x :: B).flatMap h) := by
  rw [eraseIdx_append_cons]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

theorem perm_flatMap_modify {α β : Type} (h : α → List β) (φ : α → α) (A : List α) (x : α) (B : List α) :
    (((A ++ x :: B).modify A.length φ).flatMap h ++ h x).Perm ((A ++ x :: B).flatMap h ++ h (φ x)) := by
  rw [modify_append_cons]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  refine List.Perm.append_left _ ?_
  refine (List.Perm.append_left _ List.perm_append_comm).trans ?_
  rw [← List.append_assoc, ← List.append_assoc]
  refine List.Perm.append_right _ List.perm_append_comm |>.trans ?_
  simp only [List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

/-! ## The items of a tree without the chain -/

theorem RForest.collapseR_ritems (cs : RForest) : (cs.collapseR).ritems = cs.ritems ∧
    (cs.collapseR).crossingKeys = cs.crossingKeys := by
  match cs with
  | .nil => exact ⟨rfl, rfl⟩
  | .cons t .nil => simp [RForest.collapseR, RForest.ritems, RForest.crossingKeys]
  | .cons t (.cons u rest) => exact ⟨rfl, rfl⟩

/-- **The items and crossing keys of a vertex tree without the chain of `P`**, beside those of the chain, are those of
the tree. -/
theorem dropAt_wrapRoot_perm {k : ℕ} {body Ar : RTree} {rest : RForest}
    (hb : body = .equality (.cons Ar rest) ∨ body = Ar) (hA : Ar.chainTo k = true) (ρ : Option (ℕ × ℕ × Bool)) :
    ((((wrapRoot ρ body).dropAt ρ.isSome k).ritems ++ Ar.ritems).Perm (wrapRoot ρ body).ritems) ∧
      ((((wrapRoot ρ body).dropAt ρ.isSome k).crossingKeys ++ Ar.crossingKeys).Perm
        (wrapRoot ρ body).crossingKeys) := by
  rw [dropAt_wrapRoot]
  have hbody : ((body.dropEq k).ritems ++ Ar.ritems).Perm body.ritems ∧
      ((body.dropEq k).crossingKeys ++ Ar.crossingKeys).Perm body.crossingKeys := by
    rcases hb with rfl | rfl
    · simp only [RTree.dropEq, hA, if_true, (RForest.collapseR_ritems rest).1, (RForest.collapseR_ritems rest).2,
        RTree.ritems, RForest.ritems, RTree.crossingKeys, RForest.crossingKeys]
      exact ⟨List.perm_append_comm, List.perm_append_comm⟩
    · rw [RTree.dropEq_chain hA]
      simp [RTree.ritems, RForest.ritems, RTree.crossingKeys, RForest.crossingKeys]
  rcases ρ with _ | ⟨κ, p, inv⟩
  · exact hbody
  · simp only [wrapRoot, RTree.ritems, RTree.crossingKeys, List.cons_append, List.append_assoc]
    refine ⟨List.Perm.cons _ ?_, List.Perm.cons _ hbody.2⟩
    simp only [List.nil_append]
    exact List.perm_middle.trans ((List.perm_append_comm (l₁ := [_])).trans (hbody.1.append_right _))

end SymPlGH.Paper.Section14Record
