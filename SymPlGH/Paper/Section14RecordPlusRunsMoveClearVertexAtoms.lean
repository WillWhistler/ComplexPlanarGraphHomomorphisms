module

public import SymPlGH.Paper.Section14RecordMoveClearVertexInvAtoms

/-!
# The atoms of a cleared tree with the stacks of their cups (Theorem 14.10, Lemma 14.23, Lemma 14.39)

The contour of a cleared tree spells atoms (`RTree.midA`): items of the old tree and the two halves of the cup of
the string of a stack at the gap between two chains below it. On the runs of the diagram a letter of a half of such
a cup lies on the run of a letter of the near side of one crossing of the stack. This file records, at every half
of a cup, the near sides of the crossings of its stack as atoms (`PAtom`, `RTree.midP`): the string of the near
sides read in turn is the dual of the string of the cup (`RTree.midP_cups`), and the atoms without the stacks are
those of `RTree.midA` (`RTree.midP_erase`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **An atom of a cleared contour with the stack of its cup**: as `CAtom`, a half of a cup carrying the near sides
`S` of the crossings of its stack. -/
inductive PAtom
  | old (it : RItem) (inv : Bool)
  | cupA (P : ℕ) (S : List CAtom)
  | cupB (P : ℕ) (S : List CAtom)
  | gapM (g : Option ℕ)
  | corner (c : ℕ)

/-- The atom without the stack. -/
def PAtom.erase : PAtom → CAtom
  | .old it inv => .old it inv
  | .cupA P _ => .cupA P
  | .cupB P _ => .cupB P
  | .gapM g => .gapM g
  | .corner c => .corner c

/-- The atoms between two chains below a stack, with the near sides of the stack. -/
def junctionP (S : List CAtom) : Option ℕ → List PAtom
  | some P => [.cupA P S, .gapM (some P), .cupB P S]
  | none => [.gapM none]

theorem junctionP_erase (S : List CAtom) (acc : Option ℕ) : (junctionP S acc).map PAtom.erase = junction acc := by
  cases acc <;> rfl

mutual
/-- **The atoms of the clearing of a tree below a stack**, the halves of the cups with the near sides `S` of the
crossings of their stacks. -/
def RTree.midP : List CAtom → Option ℕ → RTree → BState → List PAtom
  | _, _, .equality .nil, _ => []
  | S, acc, .equality (.cons t rest), s => RForest.midP S acc (.cons t rest) s
  | S, acc, .crossing key p inv c, s =>
    .old ⟨key, some false, p⟩ inv ::
      (RTree.midP (S ++ [.old ⟨key, some false, p⟩ inv]) (some (pushNode s.1 acc p inv).1) c
          ((pushNode s.1 acc p inv).2, s.2) ++
        [.old ⟨key, some true, p⟩ inv])
  | _, _, .readout key _ z _, _ => [.old ⟨key, none, z⟩ false]
  | _, _, .corner c, _ => [.corner c]

/-- The atoms of the clearing of a forest below a stack, with the stacks of the cups. -/
def RForest.midP : List CAtom → Option ℕ → RForest → BState → List PAtom
  | _, _, .nil, _ => []
  | S, acc, .cons t .nil, s => RTree.midP S acc t s
  | S, acc, .cons t (.cons t' rest), s =>
    RTree.midP S acc t s ++ junctionP S acc ++ RForest.midP S acc (.cons t' rest) (RTree.bare acc t s).2
end

mutual
/-- **Without the stacks, the atoms are those of `RTree.midA`.** -/
theorem RTree.midP_erase : ∀ (S : List CAtom) (acc : Option ℕ) (t : RTree) (s : BState),
    (t.midP S acc s).map PAtom.erase = t.midA acc s
  | _, _, .equality .nil, _ => rfl
  | S, acc, .equality (.cons t rest), s => by
    rw [RTree.midP, RTree.midA]; exact RForest.midP_erase S acc (.cons t rest) s
  | S, acc, .crossing key p inv c, s => by
    rw [RTree.midP, RTree.midA]
    simp only [List.map_cons, List.map_append, RTree.midP_erase _ _ c _]
    rfl
  | _, _, .readout _ _ _ _, _ => rfl
  | _, _, .corner _, _ => rfl

theorem RForest.midP_erase : ∀ (S : List CAtom) (acc : Option ℕ) (cs : RForest) (s : BState),
    (cs.midP S acc s).map PAtom.erase = cs.midA acc s
  | _, _, .nil, _ => rfl
  | S, acc, .cons t .nil, s => by rw [RForest.midP, RForest.midA]; exact RTree.midP_erase S acc t s
  | S, acc, .cons t (.cons t' rest), s => by
    rw [RForest.midP, RForest.midA]
    simp only [List.map_append, RTree.midP_erase, junctionP_erase, RForest.midP_erase]
end

/-- The halves of the cups among a list of atoms, with their stacks. -/
def PAtom.cupOf : PAtom → Option (ℕ × List CAtom)
  | .cupA P S => some (P, S)
  | .cupB P S => some (P, S)
  | _ => none

/-- An atom of the near side of a crossing. -/
def CAtom.IsNear : CAtom → Prop
  | .old it _ => it.side = some false
  | _ => False

theorem itemWordS_near (ws : WordProgram) (key p : ℕ) (inv : Bool) :
    itemWordS ws ⟨key, some false, p⟩ inv = WordNode.dualWord (crossWord ws p inv) := rfl

mutual
/-- **The stack of a half of a cup**: the near sides of the crossings of its stack, read in turn, spell the dual of
the string of the cup; each of them is a near side given at the start or of a crossing of the tree. -/
theorem RTree.midP_cups : ∀ (t : RTree) (acc : Option ℕ) (s : BState) (W : WordProgram) (S : List CAtom),
    Backward s.1 → t.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, W = (t.bare acc s).2.1 ++ more) →
    atomsWord W S = WordNode.dualWord (accWord W acc) →
    ∀ a ∈ t.midP S acc s, ∀ P S', a.cupOf = some (P, S') →
      atomsWord W S' = WordNode.dualWord (W.word P) ∧ ∀ b ∈ S', b ∈ S ∨ (b ∈ t.oatoms ∧ b.IsNear)
  | .equality .nil, _, _, _, _, _, _, _, _, _ => by intro a ha; simp [RTree.midP] at ha
  | .equality (.cons t rest), acc, s, W, S, hB, hn, hacc, hW, wS => by
    intro a ha P S' haP
    rw [RTree.midP] at ha
    rw [RTree.bare_equality_cons] at hW
    obtain ⟨h₁, h₂⟩ := RForest.midP_cups (.cons t rest) acc s W S (fun h => by cases h) hB hn hacc hW wS a ha P S' haP
    refine ⟨h₁, fun b hb => ?_⟩
    rcases h₂ b hb with h | h
    · exact .inl h
    · exact .inr ⟨by rw [RTree.oatoms]; exact h.1, h.2⟩
  | .crossing key p inv c, acc, s, W, S, hB, hn, hacc, hW, wS => by
    intro a ha P S' haP
    obtain ⟨hpe, hB₁, hlt, hw, -⟩ := pushNode_spec hB acc inv hn.1 hacc
    have hl : s.1.length ≤ (pushNode s.1 acc p inv).2.length := by obtain ⟨m, hm⟩ := hpe; rw [hm]; simp
    rw [RTree.bare_crossing] at hW
    have hc := RTree.bare_ext c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2) hB₁
      (RTree.nodesBelow_mono hl c hn.2) (fun P hP => by cases hP; exact hlt)
    have hW₁ : ∃ more, W = (pushNode s.1 acc p inv).2 ++ more := ext_trans hW hc.2.1
    have hW₀ : ∃ more, W = s.1 ++ more := ext_trans hW₁ hpe
    have ePn : W.word (pushNode s.1 acc p inv).1 = crossWord W p inv ++ accWord W acc := by
      rw [word_ext hW₁ hlt, hw, accWord_ext hW₀ hacc]
      simp [crossWord, word_ext hW₀ hn.1]
    rw [RTree.midP] at ha
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | ha | rfl
    · simp [PAtom.cupOf] at haP
    · have wS' : atomsWord W (S ++ [.old ⟨key, some false, p⟩ inv]) =
          WordNode.dualWord (accWord W (some (pushNode s.1 acc p inv).1)) := by
        rw [atomsWord_append, wS]
        simp only [accWord, ePn, WordNode.dualWord_append, atomsWord, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, CAtom.word, itemWordS_near]
      obtain ⟨h₁, h₂⟩ := RTree.midP_cups c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2) W
        (S ++ [.old ⟨key, some false, p⟩ inv]) hB₁ (RTree.nodesBelow_mono hl c hn.2)
        (fun P hP => by cases hP; exact hlt) hW wS' a ha P S' haP
      refine ⟨h₁, fun b hb => ?_⟩
      rcases h₂ b hb with h | h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · simp only [List.mem_singleton] at h
          subst h
          exact .inr ⟨by simp [RTree.oatoms], rfl⟩
      · exact .inr ⟨by simp [RTree.oatoms, h.1], h.2⟩
    · simp [PAtom.cupOf] at haP
  | .readout _ _ _ _, _, _, _, _, _, _, _, _, _ => by
    intro a ha P S' haP
    simp only [RTree.midP, List.mem_singleton] at ha
    subst ha; simp [PAtom.cupOf] at haP
  | .corner _, _, _, _, _, _, _, _, _, _ => by
    intro a ha P S' haP
    simp only [RTree.midP, List.mem_singleton] at ha
    subst ha; simp [PAtom.cupOf] at haP

theorem RForest.midP_cups : ∀ (cs : RForest) (acc : Option ℕ) (s : BState) (W : WordProgram) (S : List CAtom),
    cs ≠ .nil → Backward s.1 → cs.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, W = (cs.bare acc s).2.1 ++ more) →
    atomsWord W S = WordNode.dualWord (accWord W acc) →
    ∀ a ∈ cs.midP S acc s, ∀ P S', a.cupOf = some (P, S') →
      atomsWord W S' = WordNode.dualWord (W.word P) ∧ ∀ b ∈ S', b ∈ S ∨ (b ∈ cs.oatoms ∧ b.IsNear)
  | .nil, _, _, _, _, h, _, _, _, _, _ => absurd rfl h
  | .cons t .nil, acc, s, W, S, _, hB, hn, hacc, hW, wS => by
    intro a ha P S' haP
    rw [RForest.bare_cons] at hW
    simp only [RForest.bare, List.append_nil] at hW
    rw [RForest.midP] at ha
    obtain ⟨h₁, h₂⟩ := RTree.midP_cups t acc s W S hB hn.1 hacc hW wS a ha P S' haP
    refine ⟨h₁, fun b hb => ?_⟩
    rcases h₂ b hb with h | h
    · exact .inl h
    · exact .inr ⟨by simp [RForest.oatoms, h.1], h.2⟩
  | .cons t (.cons t' rest), acc, s, W, S, _, hB, hn, hacc, hW, wS => by
    intro a ha P S' haP
    rw [RForest.bare_cons] at hW
    obtain ⟨hB₁, hm₁, -⟩ := RTree.bare_ext t acc s hB hn.1 hacc
    have hl₁ : s.1.length ≤ (t.bare acc s).2.1.length := by obtain ⟨m, hm⟩ := hm₁; rw [hm]; simp
    have hrest := RForest.bare_ext (.cons t' rest) acc (t.bare acc s).2 hB₁ (RForest.nodesBelow_mono hl₁ _ hn.2)
      (fun P hP => by have := hacc P hP; omega)
    have hWt : ∃ more, W = (t.bare acc s).2.1 ++ more := ext_trans hW hrest.2.1
    have hW₀ : ∃ more, W = s.1 ++ more := ext_trans hWt hm₁
    rw [RForest.midP] at ha
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · obtain ⟨h₁, h₂⟩ := RTree.midP_cups t acc s W S hB hn.1 hacc hWt wS a ha P S' haP
      refine ⟨h₁, fun b hb => ?_⟩
      rcases h₂ b hb with h | h
      · exact .inl h
      · exact .inr ⟨by simp [RForest.oatoms, h.1], h.2⟩
    · cases acc with
      | none => simp [junctionP] at ha; subst ha; simp [PAtom.cupOf] at haP
      | some Q =>
        simp only [junctionP, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
        have hQ := word_ext hW₀ (hacc Q rfl)
        rcases ha with rfl | rfl | rfl
        · simp only [PAtom.cupOf, Option.some.injEq, Prod.mk.injEq] at haP
          obtain ⟨rfl, rfl⟩ := haP
          exact ⟨by simpa [accWord] using wS, fun b hb => .inl hb⟩
        · simp [PAtom.cupOf] at haP
        · simp only [PAtom.cupOf, Option.some.injEq, Prod.mk.injEq] at haP
          obtain ⟨rfl, rfl⟩ := haP
          exact ⟨by simpa [accWord] using wS, fun b hb => .inl hb⟩
    · obtain ⟨h₁, h₂⟩ := RForest.midP_cups (.cons t' rest) acc (t.bare acc s).2 W S (fun h => by cases h) hB₁
        (RForest.nodesBelow_mono hl₁ _ hn.2) (fun P hP => by have := hacc P hP; omega) hW wS a ha P S' haP
      refine ⟨h₁, fun b hb => ?_⟩
      rcases h₂ b hb with h | h
      · exact .inl h
      · exact .inr ⟨by rw [RForest.oatoms, List.mem_append]; exact .inr h.1, h.2⟩
end

end SymPlGH.Paper.Section14Record
