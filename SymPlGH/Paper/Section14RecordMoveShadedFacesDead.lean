module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesPairs
public import SymPlGH.Paper.Section14RecordNormMerged
public import SymPlGH.Paper.Section14RecordMoveWBBareMerged

/-!
# The crossings that the normal form removes and the strips over legs that end nowhere (proof of Lemma 14.23)

The normal form of a tree of a record removes exactly the crossings over subtrees without leaves, in contour order of
their ends (`RTree.deadCross`, `RTree.stubs_norm`). In the diagram a crossing stands for a stack of strips; a tree of
the diagram with the structure of a tree of the state (`CTree.Merged`) has its strips over trees without leaves and
decoders (`CTree.deadPairs`) made of strip pairs of the state tree with the same names on their sides and the same
atoms (`CTree.Merged.deadPairs`). So the pairs of sides of the removed crossings of a record tree are, up to order and
atoms, strip pairs of every state tree it has the structure of (`RTree.dead_strips`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

mutual
/-- **The strips over trees without leaves and decoders** of a tree of the diagram, with their names. -/
def CTree.deadPairs : CTree → List (List ℕ × List ℕ)
  | .copy cs => CForest.deadPairs cs
  | .strip _ a b c => CTree.deadPairs c ++ (if SymPlGH.Paper.Section14Record.CTree.live c then [] else [(a, b)])
  | .decoder _ _ => []
  | .leaf _ => []

/-- The strips over trees without leaves and decoders of a forest. -/
def CForest.deadPairs : CForest → List (List ℕ × List ℕ)
  | .nil => []
  | .cons t rest => CTree.deadPairs t ++ CForest.deadPairs rest
end

end SymPlGH.Decision.Even.Open

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## Strips over trees without leaves and decoders -/


theorem stripPairs_stackOn : ∀ (P : StripStack) (C : CTree),
    (stackOn P C).stripPairs = P.map (fun x => x.2) ++ C.stripPairs
  | [], _ => rfl
  | (W, a, b) :: P, C => by
    simp only [stackOn, CTree.stripPairs, List.map_cons, List.cons_append, stripPairs_stackOn P C]

theorem stripPairs_forestApp : ∀ a b : CForest, (forestApp a b).stripPairs = a.stripPairs ++ b.stripPairs
  | .nil, _ => rfl
  | .cons t rest, b => by
    simp only [forestApp, CForest.stripPairs, stripPairs_forestApp rest b, List.append_assoc]

/-- The one strip that a stack is has the names of the sides of its strips. -/
theorem pairSides_stack : ∀ P : StripStack,
    (stackA P ++ stackB P).Perm (pairSides (P.map fun x => x.2))
  | [] => by simp [stackA, stackB, pairSides]
  | (W, a, b) :: P => by
    have ih := pairSides_stack P
    have e1 : pairSides (((W, a, b) :: P).map fun x => x.2) = a ++ (b ++ pairSides (P.map fun x => x.2)) := by
      simp [pairSides]
    rw [e1]
    simp only [stackA, stackB]
    rw [show a ++ stackA P ++ (stackB P ++ b) = a ++ ((stackA P ++ stackB P) ++ b) by simp]
    exact (List.perm_append_comm.append_left a).trans ((ih.append_left b).append_left a)

theorem readoutC_deadPairs (nm : Naming) (key k : ℕ) :
    ∀ (Xs : List Word) (start len : ℕ), (readoutC nm key k Xs start len).deadPairs = []
  | [], _, _ => rfl
  | X :: Xs, start, len => by
    simp only [readoutC, CTree.deadPairs, readoutC_live, readoutC_deadPairs nm key k Xs, ite_true, List.append_nil]

mutual
/-- **The strips over dead trees of a tree with the structure of a state tree are strip pairs of the state tree**,
with the same names and atoms. -/
theorem CTree.Merged.deadPairs : ∀ {x Y : CTree}, CTree.Merged x Y →
    ∃ qs : List (List ℕ × List ℕ), (∀ q ∈ qs, q ∈ Y.stripPairs) ∧
      (atomsOf x.deadPairs).Perm (atomsOf qs) ∧ (pairSides x.deadPairs).Perm (pairSides qs)
  | _, _, .leaf _ => ⟨[], by simp, by simp [CTree.deadPairs, atomsOf], by simp [CTree.deadPairs, pairSides]⟩
  | _, _, .decoder _ _ => ⟨[], by simp, by simp [CTree.deadPairs, atomsOf], by simp [CTree.deadPairs, pairSides]⟩
  | _, _, .strip P c C _ hs hm => by
    obtain ⟨qs, hq, ha, hsd⟩ := CTree.Merged.deadPairs hm
    have hlen : ∀ x ∈ P, x.2.1.length = x.2.2.length := fun x hx => by rw [(hs x hx).1, (hs x hx).2]
    rw [stripPairs_stackOn]
    by_cases hl : CTree.live c = true
    · refine ⟨qs, fun q h => List.mem_append_right _ (hq q h), ?_, ?_⟩
      · simpa [CTree.deadPairs, hl] using ha
      · simpa [CTree.deadPairs, hl] using hsd
    · refine ⟨qs ++ P.map (fun x => x.2), fun q h => ?_, ?_, ?_⟩
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_right _ (hq q h)
        · exact List.mem_append_left _ h
      · simp only [CTree.deadPairs, hl, Bool.false_eq_true, ite_false, atomsOf, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact ha.append (pairAtoms_stack P hlen)
      · simp only [CTree.deadPairs, hl, Bool.false_eq_true, ite_false, pairSides, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsd ⊢
        exact hsd.append (pairSides_stack P)
  | _, _, .copy _ _ hF => by
    obtain ⟨qs, hq, ha, hsd⟩ := CForest.MergedF.deadPairs hF
    exact ⟨qs, hq, ha, hsd⟩

theorem CForest.MergedF.deadPairs : ∀ {cs CS : CForest}, CForest.MergedF cs CS →
    ∃ qs : List (List ℕ × List ℕ), (∀ q ∈ qs, q ∈ CS.stripPairs) ∧
      (atomsOf (CForest.deadPairs cs)).Perm (atomsOf qs) ∧ (pairSides (CForest.deadPairs cs)).Perm (pairSides qs)
  | _, _, .nil => ⟨[], by simp, by simp [CForest.deadPairs, atomsOf], by simp [CForest.deadPairs, pairSides]⟩
  | _, _, .cons _ _ _ _ hm hr => by
    obtain ⟨q₁, h₁, a₁, s₁⟩ := CTree.Merged.deadPairs hm
    obtain ⟨q₂, h₂, a₂, s₂⟩ := CForest.MergedF.deadPairs hr
    refine ⟨q₁ ++ q₂, fun q h => ?_, ?_, ?_⟩
    · simp only [CForest.stripPairs, List.mem_append] at h ⊢
      rcases h with h | h
      · exact .inl (h₁ q h)
      · exact .inr (h₂ q h)
    · simp only [CForest.deadPairs, atomsOf, List.flatMap_append] at a₁ a₂ ⊢
      exact a₁.append a₂
    · simp only [CForest.deadPairs, pairSides, List.flatMap_append] at s₁ s₂ ⊢
      exact s₁.append s₂
  | _, _, .splice _ inner rest _ hr => by
    obtain ⟨qs, hq, ha, hsd⟩ := CForest.MergedF.deadPairs hr
    refine ⟨qs, fun q h => ?_, ha, hsd⟩
    have := hq q h
    rw [stripPairs_forestApp] at this
    simpa [CForest.stripPairs, CTree.stripPairs] using this
end

/-! ## The crossings that the normal form removes -/

mutual
/-- **The crossings over subtrees without leaves** of a tree of a record: key, node and orientation, each after the
crossings below it. -/
def RTree.deadCross : RTree → List (ℕ × ℕ × Bool)
  | .equality cs => RForest.deadCross cs
  | .crossing key p inv c => RTree.deadCross c ++ (if c.leaves = 0 then [(key, p, inv)] else [])
  | .readout _ _ _ _ => []
  | .corner _ => []

/-- The crossings over subtrees without leaves of a forest. -/
def RForest.deadCross : RForest → List (ℕ × ℕ × Bool)
  | .nil => []
  | .cons t rest => RTree.deadCross t ++ RForest.deadCross rest
end

theorem stubs_append (s₁ s₂ : List NormStep) :
    NormStep.stubs (s₁ ++ s₂) = NormStep.stubs s₁ ++ NormStep.stubs s₂ := List.filterMap_append

/-- The empty equality tensor. -/
def RTree.isNilEq : RTree → Bool
  | .equality .nil => true
  | _ => false

theorem RTree.leaves_of_isNilEq : ∀ {t : RTree}, t.isNilEq = true → t.leaves = 0
  | .equality .nil, _ => rfl

theorem stubs_crossOn (key p : ℕ) (inv : Bool) (c : RTree) (s : WordProgram × ℕ) :
    NormStep.stubs (RTree.crossOn key p inv c s).2.2 = if c.isNilEq then [(key, p, inv)] else [] := by
  match c with
  | .equality .nil => rfl
  | .equality (.cons _ _) => rfl
  | .crossing _ _ _ _ => rfl
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

mutual
/-- **The normal form removes exactly the crossings over subtrees without leaves.** -/
theorem RTree.stubs_norm : ∀ (t : RTree) (s : WordProgram × ℕ), NormStep.stubs (t.norm s).2.2 = t.deadCross
  | .equality cs, s => by
    simp only [RTree.norm, RTree.deadCross]
    exact RForest.stubs_norm cs s
  | .crossing key p inv c, s => by
    simp only [RTree.norm, RTree.deadCross, stubs_append, RTree.stubs_norm c s, stubs_crossOn]
    congr 1
    by_cases hl : c.leaves = 0
    · rw [(RTree.norm_leafless c s hl).1, if_pos hl]
      rfl
    · rw [if_neg hl]
      have : (c.norm s).1.isNilEq = false := by
        cases h : (c.norm s).1.isNilEq
        · rfl
        · exact absurd (by rw [← RTree.norm_leaves c s]; exact RTree.leaves_of_isNilEq h) hl
      rw [this]
      rfl
  | .readout _ _ _ _, _ => rfl
  | .corner _, _ => rfl

theorem RForest.stubs_norm : ∀ (cs : RForest) (s : WordProgram × ℕ), NormStep.stubs (cs.norm s).2.2 = cs.deadCross
  | .nil, _ => rfl
  | .cons t rest, s => by
    simp only [RForest.norm, RForest.deadCross, stubs_append, RTree.stubs_norm t s, RForest.stubs_norm rest]
end

/-- The pair of sides of a crossing. -/
def crossPair (ws : WordProgram) (nm : Naming) (x : ℕ × ℕ × Bool) : List ℕ × List ℕ :=
  (names nm x.1 nearSide 0 (ws.word x.2.1).length, names nm x.1 farSide 0 (ws.word x.2.1).length)

mutual
theorem RTree.deadPairs_toCTree (ws : WordProgram) (nm : Naming) :
    ∀ t : RTree, (t.toCTree ws nm).deadPairs = t.deadCross.map (crossPair ws nm)
  | .equality cs => by
    simp only [RTree.toCTree, CTree.deadPairs, RTree.deadCross]
    exact RForest.deadPairs_toCForest ws nm cs
  | .crossing key p inv c => by
    simp only [RTree.toCTree, CTree.deadPairs, RTree.deadCross, List.map_append, RTree.deadPairs_toCTree ws nm c,
      RTree.live_toCTree, length_crossWord]
    congr 1
    by_cases hl : c.leaves = 0 <;> simp [hl, crossPair]
  | .readout _ _ _ _ => by
    simp only [RTree.toCTree, RTree.deadCross, List.map_nil]
    exact readoutC_deadPairs _ _ _ _ _ _
  | .corner _ => rfl

theorem RForest.deadPairs_toCForest (ws : WordProgram) (nm : Naming) :
    ∀ cs : RForest, CForest.deadPairs (cs.toCForest ws nm) = cs.deadCross.map (crossPair ws nm)
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.toCForest, CForest.deadPairs, RForest.deadCross, List.map_append,
      RTree.deadPairs_toCTree ws nm t, RForest.deadPairs_toCForest ws nm rest]
end

theorem closePairs_eq_reverse (ws : WordProgram) (nm : Naming) :
    ∀ l : List (ℕ × ℕ × Bool), closePairs ws nm l = (l.map (crossPair ws nm)).reverse
  | [] => rfl
  | x :: l => by
    simp only [closePairs, closePairs_eq_reverse ws nm l, List.map_cons, List.reverse_cons]
    rfl

/-- **The removed crossings of a record tree against a state tree it has the structure of**: the pairs of sides of
the crossings over subtrees without leaves have, up to order, the names and the atoms of some strip pairs of the
state tree. -/
theorem RTree.dead_strips {ws : WordProgram} {nm : Naming} {t : RTree} {T : CTree}
    (h : CTree.Merged (t.toCTree ws nm) T) :
    ∃ qs : List (List ℕ × List ℕ), (∀ q ∈ qs, q ∈ T.stripPairs) ∧
      (atomsOf (closePairs ws nm t.deadCross)).Perm (atomsOf qs) ∧
      (closeNames ws nm t.deadCross).Perm (pairSides qs) := by
  obtain ⟨qs, hq, ha, hs⟩ := h.deadPairs
  rw [RTree.deadPairs_toCTree] at ha hs
  refine ⟨qs, hq, ?_, ?_⟩
  · rw [closePairs_eq_reverse]
    exact ((List.reverse_perm _).flatMap_right _).trans ha
  · rw [closeNames_eq, closePairs_eq_reverse]
    exact ((List.reverse_perm _).flatMap_right _).trans hs

end SymPlGH.Paper.Section14Record