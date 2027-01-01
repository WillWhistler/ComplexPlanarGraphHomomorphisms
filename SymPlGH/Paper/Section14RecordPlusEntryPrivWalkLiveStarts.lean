module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveSteps

/-!
# The starts of chains read unsummed letters (Section 14.10, Lemmas 14.46 and 14.47;
Lemma 14.37)

A letter of a text variable is the letter of the target of a reader or of a selection (`varLetters_readerLeaf`). So the
starts of a family of chains with share steps are read unsummed (`StartsUnsummedS`) as soon as the readers and the
selections at their start variables read unsummed letters (`startsUnsummedS_of_starts`), in particular when every
reader and every selection of the expression does (`startsUnsummedS_of_reads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Vars

variable {n : ℕ} {S : CouponSignature n}

/-- **A letter of a text variable is the letter of the target of a reader or of a selection.** -/
theorem varLetters_readerLeaf : ∀ (c : CExpr S) (vb o : ℕ) (x : ℕ × ℕ) (v : ℕ), (x, v) ∈ varLetters c vb o →
    (∃ a, (x.1, CExpr.read a) ∈ leavesFrom c o ∧ x.2 = 1) ∨
      ∃ ls j, (x.1, CExpr.select ls) ∈ leavesFrom c o ∧ x.2 = ls.length + j
  | .comp f g, vb, o, x, v, h => by
      rcases List.mem_append.mp h with h | h
      · rcases varLetters_readerLeaf f vb o x v h with ⟨a, hm, he⟩ | ⟨ls, j, hm, he⟩
        · exact Or.inl ⟨a, List.mem_append_left _ hm, he⟩
        · exact Or.inr ⟨ls, j, List.mem_append_left _ hm, he⟩
      · rcases varLetters_readerLeaf g _ _ x v h with ⟨a, hm, he⟩ | ⟨ls, j, hm, he⟩
        · exact Or.inl ⟨a, List.mem_append_right _ hm, he⟩
        · exact Or.inr ⟨ls, j, List.mem_append_right _ hm, he⟩
  | .tensor f g, vb, o, x, v, h => by
      rcases List.mem_append.mp h with h | h
      · rcases varLetters_readerLeaf f vb o x v h with ⟨a, hm, he⟩ | ⟨ls, j, hm, he⟩
        · exact Or.inl ⟨a, List.mem_append_left _ hm, he⟩
        · exact Or.inr ⟨ls, j, List.mem_append_left _ hm, he⟩
      · rcases varLetters_readerLeaf g _ _ x v h with ⟨a, hm, he⟩ | ⟨ls, j, hm, he⟩
        · exact Or.inl ⟨a, List.mem_append_right _ hm, he⟩
        · exact Or.inr ⟨ls, j, List.mem_append_right _ hm, he⟩
  | .read a, vb, o, x, v, h => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact Or.inl ⟨a, by simp [leavesFrom], rfl⟩
  | .select ls, vb, o, x, v, h => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨j, -, rfl, -⟩ := h
      exact Or.inr ⟨ls, j, by simp [leavesFrom], rfl⟩
  | .occ _, _, _, _, _, h | .table _ _ _, _, _, _, _, h | .identity _, _, _, _, _, h | .cup _, _, _, _, _, h
  | .cap _, _, _, _, _, h => by simp [varLetters] at h

end Vars

section Starts

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {sm : Fin R₀.letters → Bool}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}

/-- **A letter of a text variable whose reader or selection reads unsummed letters is read unsummed.** -/
theorem tgtUnsummed_of_var {c : CExpr R₀.signature} {x : ℕ × ℕ} {v : ℕ} (hx : (x, v) ∈ varLetters c 0 0)
    (hR : ∀ a, (x.1, CExpr.read a) ∈ leavesFrom c 0 → sm a = false)
    (hS : ∀ ls, (x.1, CExpr.select ls) ∈ leavesFrom c 0 → ∀ a ∈ ls, sm a = false) : TgtUnsummed sm X ws c 0 x := by
  rcases varLetters_readerLeaf c 0 0 x v hx with ⟨a, hm, he⟩ | ⟨ls, j, hm, he⟩
  · obtain ⟨p, k⟩ := x
    simp only at he hm hR
    subst he
    exact tgtUnsummed_read sm X ws hm (hR a hm)
  · obtain ⟨p, k⟩ := x
    simp only at he hm hS
    rw [he]
    exact tgtUnsummed_select sm X ws hm (hS ls hm) j

/-- **The starts of a family of chains with share steps are read unsummed** when the readers and the selections of
their start variables read unsummed letters. -/
theorem startsUnsummedS_of_starts (c : CExpr R₀.signature) (Ch : ℕ → ℕ × List (Option FlowStep × Bool))
    (h : ∀ k < nTurns X ws letterCup c, ∀ x, (x, (Ch k).1) ∈ varLetters c 0 0 →
      (∀ a, (x.1, CExpr.read a) ∈ leavesFrom c 0 → sm a = false) ∧
        ∀ ls, (x.1, CExpr.select ls) ∈ leavesFrom c 0 → ∀ a ∈ ls, sm a = false) :
    StartsUnsummedS sm X ws letterCup c Ch :=
  fun k hk x hx => tgtUnsummed_of_var hx (h k hk x hx).1 (h k hk x hx).2

/-- **The starts of every family of chains with share steps are read unsummed** when every reader and every
selection of the expression reads unsummed letters. -/
theorem startsUnsummedS_of_reads (c : CExpr R₀.signature)
    (hR : ∀ o a, (o, CExpr.read a) ∈ leavesFrom c 0 → sm a = false)
    (hS : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom c 0 → ∀ a ∈ ls, sm a = false)
    (Ch : ℕ → ℕ × List (Option FlowStep × Bool)) : StartsUnsummedS sm X ws letterCup c Ch :=
  startsUnsummedS_of_starts c Ch fun _ _ x _ => ⟨hR x.1, hS x.1⟩

end Starts

end SymPlGH.Paper.Section14Record
