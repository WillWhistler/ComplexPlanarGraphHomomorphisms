module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetterChains

/-!
# Chains of letters from paths of joins (Lemma 14.40; Lemma 14.47)

A join of two letters of an expression is a join at a composite (the place `k` of one of its composites, in the order
of `compPairs`) or a join inside one of its leaves (`runJoins_cases`). A path of joins at composites and of passing
letters of crossings is a chain of letters (`letterChainOK_of_reach`, `stepJoins_of_runJoins`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH
open PlanarCounting.Statement (ExactFieldPresentation)

section Joins

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **A join is at a composite or inside a leaf.** -/
theorem runJoins_cases : ∀ (c : CExpr S) (o : ℕ) {x y : ℕ × ℕ} {φ : Bool}, RunJoins ws c o x y φ →
    (∃ (i : ℕ) (T Sr : List (ℕ × ℕ)) (k : ℕ), (compPairs ws c o)[i]? = some (T, Sr) ∧ T[k]? = some x ∧
        Sr[k]? = some y) ∨
      ∃ o' e, (o', e) ∈ leavesFrom c o ∧ RunJoins ws e o' x y φ
  | .comp f g, o, x, y, φ, h => by
      rcases h with h | h | ⟨k, a, b, hx, hy, -⟩
      · rcases runJoins_cases f o h with ⟨i, T, Sr, k, hi, hT, hS⟩ | ⟨o', e, he, hj⟩
        · left
          refine ⟨i + 1, T, Sr, k, ?_, hT, hS⟩
          simp only [compPairs, List.getElem?_cons_succ]
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
          exact hi
        · exact Or.inr ⟨o', e, by simp only [leavesFrom, List.mem_append]; exact Or.inl he, hj⟩
      · rcases runJoins_cases g _ h with ⟨i, T, Sr, k, hi, hT, hS⟩ | ⟨o', e, he, hj⟩
        · left
          refine ⟨(compPairs ws f o).length + i + 1, T, Sr, k, ?_, hT, hS⟩
          simp only [compPairs, List.getElem?_cons_succ]
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
          exact hi
        · exact Or.inr ⟨o', e, by simp only [leavesFrom, List.mem_append]; exact Or.inr he, hj⟩
      · left
        refine ⟨0, _, _, k, rfl, ?_, ?_⟩
        · simp [List.getElem?_map, hx]
        · simp [List.getElem?_map, hy]
  | .tensor f g, o, x, y, φ, h => by
      rcases h with h | h
      · rcases runJoins_cases f o h with ⟨i, T, Sr, k, hi, hT, hS⟩ | ⟨o', e, he, hj⟩
        · left
          refine ⟨i, T, Sr, k, ?_, hT, hS⟩
          simp only [compPairs]
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
          exact hi
        · exact Or.inr ⟨o', e, by simp only [leavesFrom, List.mem_append]; exact Or.inl he, hj⟩
      · rcases runJoins_cases g _ h with ⟨i, T, Sr, k, hi, hT, hS⟩ | ⟨o', e, he, hj⟩
        · left
          refine ⟨(compPairs ws f o).length + i, T, Sr, k, ?_, hT, hS⟩
          simp only [compPairs]
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
          exact hi
        · exact Or.inr ⟨o', e, by simp only [leavesFrom, List.mem_append]; exact Or.inr he, hj⟩
  | .table l s t, o, x, y, φ, h => Or.inr ⟨o, _, by simp [leavesFrom], h⟩
  | .read a, o, x, y, φ, h => Or.inr ⟨o, _, by simp [leavesFrom], h⟩
  | .select ls, o, x, y, φ, h => Or.inr ⟨o, _, by simp [leavesFrom], h⟩
  | .occ _, _, _, _, _, h => by simp [RunJoins] at h
  | .identity _, _, _, _, _, h => by simp [RunJoins] at h
  | .cup _, _, _, _, _, h => by simp [RunJoins] at h
  | .cap _, _, _, _, _, h => by simp [RunJoins] at h

end Joins

section Chains

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)

/-- **A join at a composite, or a passing letter of a crossing, is a step of a chain of letters**, in one direction or
the other. -/
theorem stepJoins_of_runJoins {c : CExpr R₀.signature} {x y : ℕ × ℕ} {φ : Bool} (h : RunJoins ws c 0 x y φ)
    (hleaf : ∀ o' e, (o', e) ∈ leavesFrom c 0 → RunJoins ws e o' x y φ →
      ∃ l s t, e = .table l s t ∧ ∀ j < (portWordAt ws t).length, x = (o', (portWordAt ws s).length + j) →
        passes l s t j) :
    (∃ st, StepJoins ws passes c st x y) ∨ (∃ st, StepJoins ws passes c st y x) := by
  rcases runJoins_cases ws c 0 h with ⟨i, T, Sr, k, hi, hT, hS⟩ | ⟨o', e, he, hj⟩
  · exact Or.inl ⟨.band i k, T, Sr, hi, hT, hS⟩
  · obtain ⟨l, s, t, rfl, hp⟩ := hleaf o' e he hj
    obtain ⟨j, hjt, rfl, rfl, -⟩ := hj
    exact Or.inr ⟨.cross o' j, l, s, t, he, hjt, hp j hjt rfl, rfl, rfl⟩

/-- **A path of steps is a chain of letters.** -/
theorem letterChainOK_of_reach {c : CExpr R₀.signature} {x y : ℕ × ℕ}
    (h : Relation.ReflTransGen (fun a b => (∃ st, StepJoins ws passes c st a b) ∨ (∃ st, StepJoins ws passes c st b a))
      x y) : ∃ steps, LetterChainOK ws passes c x steps y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl⟩
  | head hab _ ih =>
      obtain ⟨steps, hs⟩ := ih
      rcases hab with ⟨st, hst⟩ | ⟨st, hst⟩
      · exact ⟨(st, true) :: steps, _, hst, hs⟩
      · exact ⟨(st, false) :: steps, _, hst, hs⟩

end Chains

end SymPlGH.Paper.Section14Record
