module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedNewLetters

/-!
# The runs of the shaded doubled leaf: the letters written along the box (proof of Lemma 14.23)

The normal form of a tree writes concatenations and duals only (`RTree.norm_noLetters`), and so do the rotations of a
content by items (`slRotItems_noLetters`), the regrouping of a box (`slRegroup_noLetters`) and the cups of the removed
crossings (`slCupChain_noLetters`); the box of a closed tree writes one letter, the string of its bank wire. So the only
letter of the program of the box with its cups written after the program handed to the normal forms is the letter of
the box (`Record.slCoarse_letter_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **A list of nodes of a program with no letter.** -/
def NoLetters (m : WordProgram) : Prop := ∀ x ∈ m, ∀ c o, x ≠ .letter c o

theorem noLetters_nil : NoLetters [] := fun _ h => absurd h List.not_mem_nil

theorem noLetters_append {a b : WordProgram} (ha : NoLetters a) (hb : NoLetters b) : NoLetters (a ++ b) := by
  intro x hx c o
  rcases List.mem_append.mp hx with h | h
  · exact ha x h c o
  · exact hb x h c o

/-- A node of a program with no letter after a prefix that is a letter lies in the prefix. -/
theorem letter_lt_of_noLetters {ws m : WordProgram} (hm : NoLetters m) {q : ℕ}
    (h : ∃ c o, (ws ++ m).getD q .empty = .letter c o) : q < ws.length ∧ ∃ c o, ws.getD q .empty = .letter c o := by
  obtain ⟨c, o, h⟩ := h
  by_cases hq : q < ws.length
  · refine ⟨hq, c, o, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hq] at h
    rw [List.getD_eq_getElem?_getD]; exact h
  · exfalso
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)] at h
    cases hx : m[q - ws.length]? with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      exact hm x (List.mem_of_getElem? hx) c o h

/-- **The rule of the normal form on a crossing writes no letter.** -/
theorem crossOn_noLetters (key p : ℕ) (inv : Bool) :
    ∀ (t : RTree) (s : WordProgram × ℕ), ∃ m, (RTree.crossOn key p inv t s).2.1.1 = s.1 ++ m ∧ NoLetters m
  | .equality .nil, s => ⟨[], by simp [RTree.crossOn], noLetters_nil⟩
  | .equality (.cons _ _), s => ⟨[], by simp [RTree.crossOn], noLetters_nil⟩
  | .corner _, s => ⟨[], by simp [RTree.crossOn], noLetters_nil⟩
  | .readout kr k z d, s => ⟨absorbNodes s.1 p z inv, rfl, by
      intro x hx c o; unfold absorbNodes at hx; split at hx <;> simp at hx <;> rcases hx with rfl | rfl | rfl <;>
        simp⟩
  | .crossing k₂ p₂ inv₂ c₂, s => by
      simp only [RTree.crossOn]
      unfold mergeNodes
      split
      · exact ⟨[mergeNode p p₂ inv], rfl, by
          intro x hx c o; simp only [List.mem_singleton] at hx; subst hx; unfold mergeNode; split <;> simp⟩
      · split
        · exact ⟨[.dual p, .cat p₂ s.1.length], rfl, by intro x hx c o; simp at hx; rcases hx with rfl | rfl <;> simp⟩
        · exact ⟨[.dual p₂, .cat s.1.length p], rfl, by intro x hx c o; simp at hx; rcases hx with rfl | rfl <;> simp⟩

mutual
/-- **The normal form of a tree writes no letter.** -/
theorem RTree.norm_noLetters : ∀ (t : RTree) (s : WordProgram × ℕ),
    ∃ m, (t.norm s).2.1.1 = s.1 ++ m ∧ NoLetters m
  | .equality cs, s => RForest.norm_noLetters cs s
  | .crossing key p inv c, s => by
      obtain ⟨m₁, h₁, n₁⟩ := RTree.norm_noLetters c s
      obtain ⟨m₂, h₂, n₂⟩ := crossOn_noLetters key p inv (c.norm s).1 (c.norm s).2.1
      refine ⟨m₁ ++ m₂, ?_, noLetters_append n₁ n₂⟩
      simp only [RTree.norm]; rw [h₂, h₁, List.append_assoc]
  | .readout _ _ _ _, s => ⟨[], by simp [RTree.norm], noLetters_nil⟩
  | .corner _, s => ⟨[], by simp [RTree.norm], noLetters_nil⟩

theorem RForest.norm_noLetters : ∀ (cs : RForest) (s : WordProgram × ℕ),
    ∃ m, (RTree.norm (.equality cs) s).2.1.1 = s.1 ++ m ∧ NoLetters m
  | .nil, s => ⟨[], by simp [RTree.norm, RForest.norm], noLetters_nil⟩
  | .cons t rest, s => by
      obtain ⟨m₁, h₁, n₁⟩ := RTree.norm_noLetters t s
      obtain ⟨m₂, h₂, n₂⟩ := RForest.norm_noLetters rest (t.norm s).2.1
      refine ⟨m₁ ++ m₂, ?_, noLetters_append n₁ n₂⟩
      simp only [RTree.norm, RForest.norm] at h₂ ⊢
      rw [h₂, h₁, List.append_assoc]
end

theorem slNearNode_noLetters (ws : WordProgram) (p : ℕ) (inv : Bool) :
    ∃ m, (slNearNode ws p inv).2 = ws ++ m ∧ NoLetters m := by
  unfold slNearNode
  split
  · exact ⟨[], by simp, noLetters_nil⟩
  · exact ⟨[.dual p], rfl, by intro x hx c o; simp at hx; subst hx; simp⟩

theorem slRegroupNodes_noLetters : ∀ (ws : WordProgram) (cs : List (ℕ × Bool)),
    ∃ m, (slRegroupNodes ws cs).2 = ws ++ m ∧ NoLetters m
  | ws, [] => ⟨[], by simp [slRegroupNodes], noLetters_nil⟩
  | ws, x :: xs => by
      obtain ⟨m₁, h₁, n₁⟩ := slNearNode_noLetters ws x.1 x.2
      obtain ⟨m₂, h₂, n₂⟩ := slRegroupNodes_noLetters (slNearNode ws x.1 x.2).2 xs
      refine ⟨m₁ ++ m₂, ?_, noLetters_append n₁ n₂⟩
      simp only [slRegroupNodes]; rw [h₂, h₁, List.append_assoc]

theorem slRegroup_noLetters (cs : List (ℕ × Bool)) (rf : Record × BVForm) :
    ∃ m, (slRegroup cs rf).1.program = rf.1.program ++ m ∧ NoLetters m := by
  unfold slRegroup
  split
  · exact ⟨[], by simp, noLetters_nil⟩
  · obtain ⟨m, h, n⟩ := slRegroupNodes_noLetters rf.1.program cs
    exact ⟨m, by rw [Record.pushExprs_program]; exact h, n⟩

theorem slCupChain_noLetters (ws : WordProgram) : ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) (rf : Record × BVForm),
    ∃ m, (slCupChain ws cs rf).1.program = rf.1.program ++ m ∧ NoLetters m
  | [], rf => ⟨[], by simp [slCupChain], noLetters_nil⟩
  | (_, k, p, inv) :: rest, rf => by
      obtain ⟨m₁, h₁, n₁⟩ := slNearNode_noLetters rf.1.program p inv
      obtain ⟨m₂, h₂, n₂⟩ := slCupChain_noLetters ws rest
        (cupAtStep k (slNearNode rf.1.program p inv).1 ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2))
      refine ⟨m₁ ++ m₂, ?_, noLetters_append n₁ n₂⟩
      simp only [slCupChain]
      rw [h₂]
      simp only [cupAtStep, Record.pushExprs_program]
      rw [h₁, List.append_assoc]

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

theorem slRotItems_noLetters : ∀ (xs : List (ℕ × Bool)) (rf : Record × BVForm),
    ∃ m, (slRotItems ops xs rf).1.program = rf.1.program ++ m ∧ NoLetters m
  | [], rf => ⟨[], by simp [slRotItems], noLetters_nil⟩
  | x :: xs, rf => by
      obtain ⟨m₁, h₁, n₁⟩ := slNearNode_noLetters rf.1.program x.1 x.2
      obtain ⟨m₂, h₂, n₂⟩ := slRotItems_noLetters xs (slRotItem ops x rf)
      refine ⟨m₁ ++ m₂, ?_, noLetters_append n₁ n₂⟩
      simp only [slRotItems]
      rw [h₂]
      simp only [slRotItem, Record.pushExprs_program]
      rw [h₁, List.append_assoc]

/-- **The normal forms write no letter after the program handed to them.** -/
theorem slProgram_noLetters (r : Record) (d : ℕ) :
    ∃ m, r.slProgram d = (r.sbParts d).sLL.2 ++ m ∧ NoLetters m := by
  have key : ∀ (t₁ t₂ : RTree) (s : WordProgram × ℕ),
      ∃ m, (t₂.norm (t₁.norm s).2.1).2.1.1 = s.1 ++ m ∧ NoLetters m := by
    intro t₁ t₂ s
    obtain ⟨m₁, h₁, n₁⟩ := RTree.norm_noLetters t₁ s
    obtain ⟨m₂, h₂, n₂⟩ := RTree.norm_noLetters t₂ (t₁.norm s).2.1
    exact ⟨m₁ ++ m₂, by rw [h₂, h₁, List.append_assoc], noLetters_append n₁ n₂⟩
  unfold Record.slProgram Record.slParts
  exact key _ _ _

/-- **The rotated content of `W` writes no letter after the normal forms.** -/
theorem slRf₂_noLetters (r : Record) (d : ℕ) :
    ∃ m, (r.slRf₂ ops d).1.program = r.slProgram d ++ m ∧ NoLetters m := by
  obtain ⟨m₁, h₁, n₁⟩ := slRotItems_noLetters ops ((r.slY₀ d).map r.slItemFlag) (r.slRf₀ d)
  obtain ⟨m₂, h₂, n₂⟩ := slRotItems_noLetters ops ((r.slA d).map r.slItemFlag)
    (slRotItems ops ((r.slY₀ d).map r.slItemFlag) (r.slRf₀ d))
  refine ⟨m₁ ++ m₂, ?_, noLetters_append n₁ n₂⟩
  unfold Record.slRf₂
  rw [h₂, h₁, List.append_assoc]; rfl

/-- **The only letter of the box with its cups written after the program handed to the normal forms is the letter of
the box**, the node after the rotated content of `W`, for a closed tree of the leaf other than the empty equality. -/
theorem slCoarse_letter_eq (r : Record) (d N : ℕ) {q : ℕ} (hq : (r.sbParts d).sLL.2.length ≤ q)
    (hl : ∃ c o, (r.slCoarse ops scale d N).1.program.getD q .empty = .letter c o) :
    q = (r.slRf₂ ops d).1.program.length ∧ (r.slLeafTree d).isEmptyEquality = false := by
  obtain ⟨mN, hN, nN⟩ := slProgram_noLetters r d
  obtain ⟨mR, hR, nR⟩ := slRf₂_noLetters ops r d
  set B := slBoxOf ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1 with hB
  obtain ⟨mG, hG, nG⟩ := slRegroup_noLetters (r.slTu₀ d).clearStubs.contour.reverse B
  obtain ⟨mC, hC, nC⟩ := slCupChain_noLetters (r.slRf₂ ops d).1.program (slStubCups (r.slRf₂ ops d).1.program
    (r.slTu₀ d) (r.slStubs d)) (slRegroup (r.slTu₀ d).clearStubs.contour.reverse B)
  have hc : (r.slCoarse ops scale d N).1.program =
      (slCupChain (r.slRf₂ ops d).1.program (slStubCups (r.slRf₂ ops d).1.program (r.slTu₀ d) (r.slStubs d))
        (slRegroup (r.slTu₀ d).clearStubs.contour.reverse B)).1.program := rfl
  rw [hc, hC, hG] at hl
  obtain ⟨-, hl⟩ := letter_lt_of_noLetters nC hl
  obtain ⟨hlt, hl⟩ := letter_lt_of_noLetters nG hl
  have hsl : (r.slProgram d).length ≥ (r.sbParts d).sLL.2.length := by rw [hN]; simp
  cases he : (r.slLeafTree d).isEmptyEquality
  · have hBp : B.1.program = (r.slRf₂ ops d).1.program ++
        [.letter (K.wire N).1 (K.wire N).2] := by
      rw [hB]; unfold slBoxOf; rw [if_neg (by simp [he])]
      simp [slBoxStep, Record.pushExprs_program]
    rw [hBp] at hlt hl
    simp only [List.length_append, List.length_singleton] at hlt
    refine ⟨?_, rfl⟩
    by_contra hne
    have hq2 : q < (r.slRf₂ ops d).1.program.length := by omega
    have hl' : ∃ c o, ((r.slRf₂ ops d).1.program).getD q .empty = .letter c o := by
      obtain ⟨c, o, h⟩ := hl
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hq2] at h
      exact ⟨c, o, by rw [List.getD_eq_getElem?_getD]; exact h⟩
    rw [hR] at hl'
    obtain ⟨hq3, hl'⟩ := letter_lt_of_noLetters nR hl'
    rw [hN] at hl' hq3
    obtain ⟨hq4, -⟩ := letter_lt_of_noLetters nN hl'
    omega
  · exfalso
    have hBp : B.1.program = (r.slRf₂ ops d).1.program := by
      rw [hB]; unfold slBoxOf; rw [if_pos (by simp [he])]
      simp [slUnitBox, Record.pushExprs_program]
    rw [hBp, hR] at hl
    obtain ⟨-, hl⟩ := letter_lt_of_noLetters nR hl
    rw [hN] at hl
    obtain ⟨hq4, -⟩ := letter_lt_of_noLetters nN hl
    omega

end Record

end SymPlGH.Paper.Section14Record
