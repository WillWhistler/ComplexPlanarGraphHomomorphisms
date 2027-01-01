module

public import SymPlGH.Paper.Section14RecordNodesClearVertex
public import SymPlGH.Paper.Section14RecordMoveM2InvProgram

/-!
# The normal form of a tree is reached by operations of Table 20 (Lemma 14.39 (b))

The normal form of a tree (`RTree.norm`, Section 14) is made bottom up by operations of Table 20 (`RTree.TableStep`):
a crossing on a leg that ends nowhere is removed (a crossing moved across an equality tensor without further leg);
two crossings on a branch are merged; a crossing is absorbed into the readout leaf below it; an equality tensor with
two legs is removed and an equality tensor at a further leg of an equality tensor is merged into it. Every node that
the normal form writes reads, through its children, nodes standing together in a run of the contour of the tree just
before it is written (`RTree.norm_tableSteps`, `RForest.norm_tableSteps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {W : WordProgram} {N : ℕ}

/-- **A step that writes no node.** -/
theorem PathTo.of_step {a b : RTree} {hi : ℕ} (h : RTree.TableStep W N a b) : PathTo W N a b hi hi :=
  PathTo.step h fun _ h₁ h₂ _ => absurd (lt_of_lt_of_le h₂ h₁) (lt_irrefl _)

/-- **An equality tensor with its further legs, made a tree**: removed when it has two legs. -/
theorem RTree.collapse_path {hi : ℕ} : ∀ L : List RTree,
    PathTo W N (.equality (RForest.ofTrees L)) (RTree.collapse L) hi hi
  | [] => PathTo.refl _ le_rfl
  | [t] => PathTo.of_step (.collapse t)
  | _ :: _ :: _ => PathTo.refl _ le_rfl

/-- **A leg of an equality tensor that is an equality tensor is merged into it.** -/
theorem RTree.splice_path {hi : ℕ} (u : RTree) (l₁ l₂ : List RTree) :
    PathTo W N (.equality (RForest.ofTrees (l₁ ++ u :: l₂))) (.equality (RForest.ofTrees (l₁ ++ u.spliceOne ++ l₂)))
      hi hi := by
  cases u with
  | equality cs =>
    have h := RTree.TableStep.splice (ws := W) (N := N) l₁ cs.trees l₂
    rw [RForest.ofTrees_trees'] at h
    simpa only [RTree.spliceOne] using PathTo.of_step (hi := hi) h
  | crossing k p inv c => simpa [RTree.spliceOne] using PathTo.refl (ws := W) (N := N) _ (le_refl hi)
  | readout k k' p d => simpa [RTree.spliceOne] using PathTo.refl (ws := W) (N := N) _ (le_refl hi)
  | corner c => simpa [RTree.spliceOne] using PathTo.refl (ws := W) (N := N) _ (le_refl hi)

/-- **A crossing over a tree in normal form is brought to normal form by operations of Table 20**: removed on a
leg that ends nowhere, merged with the crossing below it, absorbed into the readout leaf below it, or kept; every node
written reads, through its children, nodes standing together in a run of the contour before the operation. -/
theorem RTree.crossOn_tableSteps (key p : ℕ) (inv : Bool) (c : RTree) (s : WordProgram × ℕ)
    (hW : (RTree.crossOn key p inv c s).2.1.1 <+: W) (hN : N ≤ s.1.length) :
    PathTo W N (.crossing key p inv c) (RTree.crossOn key p inv c s).1 s.1.length
      (RTree.crossOn key p inv c s).2.1.1.length := by
  match c, inv with
  | .equality .nil, inv =>
    simp only [RTree.crossOn]
    exact PathTo.of_step (.moveDown key p inv [] [] rfl)
  | .equality (.cons t rest), inv =>
    simp only [RTree.crossOn]; exact PathTo.refl _ le_rfl
  | .corner c, inv =>
    simp only [RTree.crossOn]; exact PathTo.refl _ le_rfl
  | .crossing k₂ p₂ inv₂ c₂, false =>
    cases inv₂
    · -- both read by their passages: one concatenation of the far sides
      have hW' : s.1 ++ [WordNode.cat p₂ p] <+: W := by
        simpa [RTree.crossOn, mergeNodes, mergeNode] using hW
      have g₀ : W.getD s.1.length .empty = .cat p₂ p := by
        simpa using getD_prefix_at_cv hW' (i := 0) (by simp)
      have hP : WReads W N s.1.length [(p₂, false), (p, false)] := by
        simpa using WReads.cat hN g₀ (WReads.atom p₂) (WReads.atom p)
      simp only [RTree.crossOn, mergeNodes, mergeNode, ite_true, List.length_append, List.length_singleton]
      refine PathTo.step (.merge key p k₂ p₂ s.2 s.1.length false false c₂ hP) fun q h₁ h₂ _ => ?_
      have : q = s.1.length := by omega
      subst this
      refine ⟨_, .inl ⟨p₂, p, _, _, g₀, .atom p₂, .atom p, rfl⟩, InRun.of_contour
        ⟨[Sum.inl (p, true), Sum.inl (p₂, true)] ++ c₂.contourPairs, [], ?_⟩⟩
      simp [RTree.contourPairs]
    · -- the inner one against its passage: its dual, then the concatenation
      have hW' : s.1 ++ [WordNode.dual p₂, .cat s.1.length p] <+: W := by
        simpa [RTree.crossOn, mergeNodes, mergeNode] using hW
      have g₀ : W.getD s.1.length .empty = .dual p₂ := by
        simpa using getD_prefix_at_cv hW' (i := 0) (by simp)
      have g₁ : W.getD (s.1.length + 1) .empty = .cat s.1.length p := by
        simpa using getD_prefix_at_cv hW' (i := 1) (by simp)
      have hd : WReads W N s.1.length [(p₂, true)] := by
        have := WReads.dual hN g₀ (WReads.atom p₂); simpa [wlpDualPairs] using this
      have hP : WReads W N (s.1.length + 1) [(p₂, true), (p, false)] := by
        simpa using WReads.cat (by omega) g₁ hd (WReads.atom p)
      simp only [RTree.crossOn, mergeNodes, mergeNode, Bool.false_eq_true, ite_false, List.length_append,
        List.length_cons, List.length_nil]
      refine PathTo.step (.merge key p k₂ p₂ s.2 (s.1.length + 1) false true c₂ hP) fun q h₁ h₂ _ => ?_
      have : q = s.1.length ∨ q = s.1.length + 1 := by omega
      rcases this with rfl | rfl
      · refine ⟨_, .inr ⟨p₂, [(p₂, false)], g₀, .atom p₂, rfl⟩, InRun.of_contour
          ⟨[Sum.inl (p, true), Sum.inl (p₂, false)] ++ c₂.contourPairs, [Sum.inl (p, false)], ?_⟩⟩
        simp [RTree.contourPairs, wlpDualPairs]
      · refine ⟨_, .inl ⟨s.1.length, p, _, _, g₁, hd, .atom p, rfl⟩, InRun.of_contour
          ⟨[Sum.inl (p, true), Sum.inl (p₂, false)] ++ c₂.contourPairs, [], ?_⟩⟩
        simp [RTree.contourPairs]
  | .crossing k₂ p₂ inv₂ c₂, true =>
    cases inv₂
    · -- the outer one against its passage: its dual, then the concatenation
      have hW' : s.1 ++ [WordNode.dual p, .cat p₂ s.1.length] <+: W := by
        simpa [RTree.crossOn, mergeNodes, mergeNode] using hW
      have g₀ : W.getD s.1.length .empty = .dual p := by
        simpa using getD_prefix_at_cv hW' (i := 0) (by simp)
      have g₁ : W.getD (s.1.length + 1) .empty = .cat p₂ s.1.length := by
        simpa using getD_prefix_at_cv hW' (i := 1) (by simp)
      have hd : WReads W N s.1.length [(p, true)] := by
        have := WReads.dual hN g₀ (WReads.atom p); simpa [wlpDualPairs] using this
      have hP : WReads W N (s.1.length + 1) [(p₂, false), (p, true)] := by
        simpa using WReads.cat (by omega) g₁ (WReads.atom p₂) hd
      simp only [RTree.crossOn, mergeNodes, mergeNode, Bool.true_eq_false, ite_false, ite_true, List.length_append,
        List.length_cons, List.length_nil]
      refine PathTo.step (.merge key p k₂ p₂ s.2 (s.1.length + 1) true false c₂ hP) fun q h₁ h₂ _ => ?_
      have : q = s.1.length ∨ q = s.1.length + 1 := by omega
      rcases this with rfl | rfl
      · refine ⟨_, .inr ⟨p, [(p, false)], g₀, .atom p, rfl⟩, InRun.of_contour
          ⟨[Sum.inl (p, false), Sum.inl (p₂, true)] ++ c₂.contourPairs ++ [Sum.inl (p₂, false)], [], ?_⟩⟩
        simp [RTree.contourPairs, wlpDualPairs]
      · refine ⟨_, .inl ⟨p₂, s.1.length, _, _, g₁, .atom p₂, hd, rfl⟩, InRun.of_contour
          ⟨[Sum.inl (p, false), Sum.inl (p₂, true)] ++ c₂.contourPairs, [], ?_⟩⟩
        simp [RTree.contourPairs]
    · -- both against their passages: one concatenation of the near sides
      have hW' : s.1 ++ [WordNode.cat p p₂] <+: W := by
        simpa [RTree.crossOn, mergeNodes, mergeNode] using hW
      have g₀ : W.getD s.1.length .empty = .cat p p₂ := by
        simpa using getD_prefix_at_cv hW' (i := 0) (by simp)
      have hP : WReads W N s.1.length [(p, false), (p₂, false)] := by
        simpa using WReads.cat hN g₀ (WReads.atom p) (WReads.atom p₂)
      simp only [RTree.crossOn, mergeNodes, mergeNode, ite_true, List.length_append, List.length_singleton]
      refine PathTo.step (.mergeInv key p k₂ p₂ s.2 s.1.length c₂ hP) fun q h₁ h₂ _ => ?_
      have : q = s.1.length := by omega
      subst this
      refine ⟨_, .inl ⟨p, p₂, _, _, g₀, .atom p, .atom p₂, rfl⟩, InRun.of_contour
        ⟨[], c₂.contourPairs ++ [Sum.inl (p₂, true), Sum.inl (p, true)], ?_⟩⟩
      simp [RTree.contourPairs]
  | .readout kr k z d, false =>
    have hW' : s.1 ++ [WordNode.dual p, .cat s.1.length z, .cat (s.1.length + 1) p] <+: W := by
      simpa [RTree.crossOn, absorbNodes] using hW
    have g₀ : W.getD s.1.length .empty = .dual p := by
      simpa using getD_prefix_at_cv hW' (i := 0) (by simp)
    have g₁ : W.getD (s.1.length + 1) .empty = .cat s.1.length z := by
      simpa using getD_prefix_at_cv hW' (i := 1) (by simp)
    have g₂ : W.getD (s.1.length + 2) .empty = .cat (s.1.length + 1) p := by
      simpa using getD_prefix_at_cv hW' (i := 2) (by simp)
    have hd : WReads W N s.1.length [(p, true)] := by
      have := WReads.dual hN g₀ (WReads.atom p); simpa [wlpDualPairs] using this
    have h₁ : WReads W N (s.1.length + 1) [(p, true), (z, false)] := by
      simpa using WReads.cat (by omega) g₁ hd (WReads.atom z)
    have h₂ : WReads W N (s.1.length + 2) [(p, true), (z, false), (p, false)] := by
      simpa using WReads.cat (by omega) g₂ h₁ (WReads.atom p)
    simp only [RTree.crossOn, absorbNodes, Bool.false_eq_true, ite_false, List.length_append, List.length_cons,
      List.length_nil]
    refine PathTo.step (.absorb key p false kr k z d s.2 (s.1.length + 2) (by simpa using h₂))
      fun q h₁' h₂' _ => ?_
    have hc : ((p, true) :: (z, false) :: [(p, false)]).map Sum.inl <:+:
        (RTree.crossing key p false (.readout kr k z d)).contourPairs := by
      simp [RTree.contourPairs]
    have hq : q = s.1.length ∨ q = s.1.length + 1 ∨ q = s.1.length + 2 := by omega
    rcases hq with rfl | rfl | rfl
    · exact ⟨_, .inr ⟨p, [(p, false)], g₀, .atom p, rfl⟩, InRun.of_contour
        ((by simp [wlpDualPairs] : (wlpDualPairs [(p, false)]).map Sum.inl <+: _).isInfix.trans hc)⟩
    · exact ⟨_, .inl ⟨s.1.length, z, _, _, g₁, hd, .atom z, rfl⟩, InRun.of_contour
        ((by simp : ([(p, true)] ++ [(z, false)]).map Sum.inl <+: _).isInfix.trans hc)⟩
    · exact ⟨_, .inl ⟨s.1.length + 1, p, _, _, g₂, h₁, .atom p, rfl⟩, InRun.of_contour (by simpa using hc)⟩
  | .readout kr k z d, true =>
    have hW' : s.1 ++ [WordNode.dual p, .cat p z, .cat (s.1.length + 1) s.1.length] <+: W := by
      simpa [RTree.crossOn, absorbNodes] using hW
    have g₀ : W.getD s.1.length .empty = .dual p := by
      simpa using getD_prefix_at_cv hW' (i := 0) (by simp)
    have g₁ : W.getD (s.1.length + 1) .empty = .cat p z := by
      simpa using getD_prefix_at_cv hW' (i := 1) (by simp)
    have g₂ : W.getD (s.1.length + 2) .empty = .cat (s.1.length + 1) s.1.length := by
      simpa using getD_prefix_at_cv hW' (i := 2) (by simp)
    have hd : WReads W N s.1.length [(p, true)] := by
      have := WReads.dual hN g₀ (WReads.atom p); simpa [wlpDualPairs] using this
    have h₁ : WReads W N (s.1.length + 1) [(p, false), (z, false)] := by
      simpa using WReads.cat (by omega) g₁ (WReads.atom p) (WReads.atom z)
    have h₂ : WReads W N (s.1.length + 2) [(p, false), (z, false), (p, true)] := by
      simpa using WReads.cat (by omega) g₂ h₁ hd
    simp only [RTree.crossOn, absorbNodes, ite_true, List.length_append, List.length_cons, List.length_nil]
    refine PathTo.step (.absorb key p true kr k z d s.2 (s.1.length + 2) (by simpa using h₂))
      fun q h₁' h₂' _ => ?_
    have hc : ((p, false) :: (z, false) :: [(p, true)]).map Sum.inl <:+:
        (RTree.crossing key p true (.readout kr k z d)).contourPairs := by
      simp [RTree.contourPairs]
    have hq : q = s.1.length ∨ q = s.1.length + 1 ∨ q = s.1.length + 2 := by omega
    rcases hq with rfl | rfl | rfl
    · exact ⟨_, .inr ⟨p, [(p, false)], g₀, .atom p, rfl⟩, InRun.of_contour
        ((show (wlpDualPairs [(p, false)]).map Sum.inl <:+ ((p, false) :: (z, false) :: [(p, true)]).map Sum.inl from
          ⟨[Sum.inl (p, false), Sum.inl (z, false)], by simp [wlpDualPairs]⟩).isInfix.trans hc)⟩
    · exact ⟨_, .inl ⟨p, z, _, _, g₁, .atom p, .atom z, rfl⟩, InRun.of_contour
        ((by simp : ([(p, false)] ++ [(z, false)]).map Sum.inl <+: _).isInfix.trans hc)⟩
    · exact ⟨_, .inl ⟨s.1.length + 1, s.1.length, _, _, g₂, h₁, hd, rfl⟩, InRun.of_contour (by simpa using hc)⟩

mutual
/-- **The normal form of a tree is reached by operations of Table 20** (Lemma 14.39 (b)): from the tree to its
normal form, every concatenation and every dual that the normal form writes reads, through its children, nodes
standing together in a run of the contour of a tree on the way (the tree just before the node is written). -/
theorem RTree.norm_tableSteps : ∀ (t : RTree) (s : WordProgram × ℕ), (t.norm s).2.1.1 <+: W → N ≤ s.1.length →
    PathTo W N t (t.norm s).1 s.1.length (t.norm s).2.1.1.length
  | .equality cs, s, hW, hN => by
    simp only [RTree.norm] at hW ⊢
    have h := RForest.norm_tableSteps cs s [] [] hW hN
    simp only [List.nil_append, List.append_nil, RForest.ofTrees_trees'] at h
    exact h.trans (RTree.collapse_path _)
  | .crossing key p inv c, s, hW, hN => by
    simp only [RTree.norm] at hW ⊢
    obtain ⟨m₂, h₂⟩ := RTree.crossOn_grow key p inv (c.norm s).1 (c.norm s).2.1
    obtain ⟨m₁, h₁⟩ := RTree.norm_grow c s
    have hWc : (c.norm s).2.1.1 <+: W := List.IsPrefix.trans ⟨m₂, h₂.symm⟩ hW
    have hNc : N ≤ (c.norm s).2.1.1.length := by rw [h₁]; simp; omega
    exact (PathTo.under key p inv (RTree.norm_tableSteps c s hWc hN)).trans
      (RTree.crossOn_tableSteps key p inv _ _ hW hNc)
  | .readout key k p d, s, _, _ => by simp only [RTree.norm]; exact PathTo.refl _ le_rfl
  | .corner c, s, _, _ => by simp only [RTree.norm]; exact PathTo.refl _ le_rfl

/-- **The normal form of the further legs of an equality tensor is reached by operations of Table 20**, among
other legs, every node written certified as for a tree. -/
theorem RForest.norm_tableSteps : ∀ (cs : RForest) (s : WordProgram × ℕ) (l₁ l₂ : List RTree),
    (cs.norm s).2.1.1 <+: W → N ≤ s.1.length →
      PathTo W N (.equality (RForest.ofTrees (l₁ ++ cs.trees ++ l₂)))
        (.equality (RForest.ofTrees (l₁ ++ (cs.norm s).1 ++ l₂))) s.1.length (cs.norm s).2.1.1.length
  | .nil, s, l₁, l₂, _, _ => by simp only [RForest.norm, RForest.trees]; exact PathTo.refl _ le_rfl
  | .cons t rest, s, l₁, l₂, hW, hN => by
    simp only [RForest.norm, RForest.trees] at hW ⊢
    obtain ⟨m₁, hm₁⟩ := RForest.norm_grow rest (t.norm s).2.1
    obtain ⟨m₀, hm₀⟩ := RTree.norm_grow t s
    have hW₁ : (t.norm s).2.1.1 <+: W := List.IsPrefix.trans ⟨m₁, hm₁.symm⟩ hW
    have hN₁ : N ≤ (t.norm s).2.1.1.length := by rw [hm₀]; simp; omega
    have hP := (RTree.norm_tableSteps t s hW₁ hN).leg l₁ (rest.trees ++ l₂)
    have hS := RTree.splice_path (W := W) (N := N) (hi := (t.norm s).2.1.1.length) (t.norm s).1 l₁
      (rest.trees ++ l₂)
    have hQ := RForest.norm_tableSteps rest (t.norm s).2.1 (l₁ ++ (t.norm s).1.spliceOne) l₂ hW hN₁
    simp only [List.append_assoc, List.cons_append] at hP hS hQ ⊢
    exact hP.trans (hS.trans hQ)
end

end SymPlGH.Paper.Section14Record
