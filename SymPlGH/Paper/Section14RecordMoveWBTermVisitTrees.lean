module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitRec
public import SymPlGH.Paper.Section14RecordMoveWBBareMerged

/-!
# The unshaded bigon on records: the trees after the visit (Theorem 14.10, `The diagram`)

A record tree matches a tree of the state as soon as it has the structure of the cleaned state tree
(`CTree.matches_of_merged`: the agreement follows from the structure). The visit takes the stack off the leg of the
deleted corner: a chain of strips ending at a leaf is cut off down to the leaf (`CTree.unstackAt`), on the record and
on the state alike (`CTree.Merged.unstackAt`, `CTree.clean_unstackAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Matching from the structure -/

/-- A tree agrees with its cleaning. -/
theorem CTree.agrees_clean (Kt : OpenKit) (s : Bool) (T : CTree) : CTree.Agrees Kt s T T.clean :=
  ⟨(CTree.items_clean T).symm, (CTree.word_clean _ T).symm, fun p hp κ ℓ =>
    (CTree.val_clean (Kt.strand s) T p (by simpa [OpenKit.strand_q] using hp) κ ℓ).symm⟩

/-- **A record tree with the structure of the cleaned state tree matches it.** -/
theorem CTree.matches_of_merged (Kt : OpenKit) (s : Bool) {T t : CTree} (h : CTree.Merged t T.clean) :
    CTree.Matches Kt s T t :=
  ⟨(CTree.agrees_clean Kt s T).trans (h.agrees Kt s), h⟩

/-! ## A chain of strips ending at a leaf -/

/-- **A chain of strips ending at the leaf `k`** (the leaf itself included). -/
def CTree.chainTo (k : ℕ) : CTree → Bool
  | .leaf j => j == k
  | .strip _ _ _ c => CTree.chainTo k c
  | _ => false

mutual
/-- **The chains of strips ending at the leaf `k` cut down to the leaf.** -/
def CTree.unstackAt (k : ℕ) : CTree → CTree
  | .copy cs => .copy (CForest.unstackAt k cs)
  | .strip W a b c => if CTree.chainTo k c then .leaf k else .strip W a b (CTree.unstackAt k c)
  | .decoder d a => .decoder d a
  | .leaf j => .leaf j

/-- The chains ending at the leaf `k` cut down to the leaf, in a forest. -/
def CForest.unstackAt (k : ℕ) : CForest → CForest
  | .nil => .nil
  | .cons t rest => .cons (CTree.unstackAt k t) (CForest.unstackAt k rest)
end

theorem chainTo_stackOn (k : ℕ) : ∀ (ps : StripStack) (C : CTree), CTree.chainTo k (stackOn ps C) = CTree.chainTo k C
  | [], _ => rfl
  | (_, _, _) :: ps, C => chainTo_stackOn k ps C

theorem unstackAt_of_chainTo (k : ℕ) : ∀ {c : CTree}, CTree.chainTo k c = true → CTree.unstackAt k c = .leaf k
  | .leaf j, h => by simp [CTree.chainTo] at h; subst h; rfl
  | .strip _ _ _ c, h => by simp only [CTree.chainTo] at h; simp [CTree.unstackAt, h]
  | .copy _, h => by simp [CTree.chainTo] at h
  | .decoder _ _, h => by simp [CTree.chainTo] at h

theorem unstackAt_stackOn (k : ℕ) : ∀ (ps : StripStack) (C : CTree), ps ≠ [] →
    CTree.unstackAt k (stackOn ps C) =
      if CTree.chainTo k C then .leaf k else stackOn ps (CTree.unstackAt k C)
  | [], _, h => absurd rfl h
  | [(W, a, b)], C, _ => by simp [stackOn, CTree.unstackAt]
  | (W, a, b) :: x :: ps, C, _ => by
    have ih := unstackAt_stackOn k (x :: ps) C (List.cons_ne_nil _ _)
    simp only [stackOn] at ih ⊢
    rw [CTree.unstackAt]
    have hc : CTree.chainTo k (stackOn (x :: ps) C) = CTree.chainTo k C := chainTo_stackOn k _ C
    simp only [stackOn] at hc
    rw [hc]
    by_cases h : CTree.chainTo k C = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ite_false] at ih ⊢
      rw [ih]

/-- A record tree with the structure of a state tree ends in a chain at the leaf `k` exactly when the state tree
does. -/
theorem CTree.Merged.chainTo (k : ℕ) : ∀ {t T : CTree}, CTree.Merged t T → CTree.chainTo k t = CTree.chainTo k T
  | _, _, .leaf j => rfl
  | _, _, .decoder d a => rfl
  | _, _, .strip ps c C _ _ h => by
    simp only [CTree.chainTo]
    rw [chainTo_stackOn, CTree.Merged.chainTo k h]
  | _, _, .copy cs CS _ => rfl

theorem forestApp_unstackAt (k : ℕ) : ∀ (xs ys : CForest),
    forestApp (CForest.unstackAt k xs) (CForest.unstackAt k ys) = CForest.unstackAt k (forestApp xs ys)
  | .nil, _ => rfl
  | .cons t rest, ys => by
    simp only [forestApp, CForest.unstackAt]
    rw [forestApp_unstackAt k rest ys]

mutual
/-- **The structure survives cutting the chains at a leaf.** -/
theorem CTree.Merged.unstackAt (k : ℕ) : ∀ {t T : CTree}, CTree.Merged t T →
    CTree.Merged (CTree.unstackAt k t) (CTree.unstackAt k T)
  | _, _, .leaf j => .leaf j
  | _, _, .decoder d a => .decoder d a
  | _, _, .strip ps c C hne hok h => by
    rw [unstackAt_stackOn k ps C hne, CTree.unstackAt, h.chainTo k]
    by_cases hc : CTree.chainTo k C = true
    · simp only [hc, ite_true]; exact .leaf k
    · simp only [hc, Bool.false_eq_true, ite_false]
      exact .strip ps _ _ hne hok (CTree.Merged.unstackAt k h)
  | _, _, .copy cs CS h => by
    simp only [CTree.unstackAt]
    exact .copy _ _ (CForest.MergedF.unstackAt k h)

theorem CForest.MergedF.unstackAt (k : ℕ) : ∀ {cs CS : CForest}, CForest.MergedF cs CS →
    CForest.MergedF (CForest.unstackAt k cs) (CForest.unstackAt k CS)
  | _, _, .nil => .nil
  | _, _, .cons t T ts TS h hr => .cons _ _ _ _ (CTree.Merged.unstackAt k h) (CForest.MergedF.unstackAt k hr)
  | _, _, .splice cs inner rest hne h => by
    simp only [CForest.unstackAt, CTree.unstackAt]
    refine .splice _ _ _ ?_ ?_
    · cases inner with
      | nil => exact absurd rfl hne
      | cons _ _ => simp [CForest.unstackAt]
    · rw [forestApp_unstackAt]
      exact CForest.MergedF.unstackAt k h
end

end SymPlGH.Paper.Section14Record
