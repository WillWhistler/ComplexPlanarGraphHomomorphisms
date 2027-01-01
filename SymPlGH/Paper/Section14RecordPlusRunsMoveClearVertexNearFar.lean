module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexCups

/-!
# The near side of a new crossing comes first (Theorem 14.10, Lemma 14.23, Lemma 14.39)

In the contour of a cleared tree with the atoms of its tokens, the near item of a new crossing comes before its far
item (`RTree.ptoks_nearFar`). In the contour of the cleared tree of a vertex every half of a cup in the atoms of an
item stands at a gap, between an item ending with the first half and an item starting with the second
(`hubTok_cupB`, `hubTok_cupA`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The near item of a new crossing comes before its far item.** -/
def NearFar (T : List (CTok × List PAtom)) : Prop :=
  ∀ κ P Lc, (CTok.item ⟨κ, some false, P⟩, Lc) ∈ T → ∃ pre mid post Rc,
    T = pre ++ (CTok.item ⟨κ, some false, P⟩, Lc) :: mid ++ (CTok.item ⟨κ, some true, P⟩, Rc) :: post

theorem NearFar.append {A B : List (CTok × List PAtom)} (hA : NearFar A) (hB : NearFar B) : NearFar (A ++ B) := by
  intro κ P Lc h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨pre, mid, post, Rc, e⟩ := hA κ P Lc h
    exact ⟨pre, mid, post ++ B, Rc, by rw [e]; simp⟩
  · obtain ⟨pre, mid, post, Rc, e⟩ := hB κ P Lc h
    exact ⟨A ++ pre, mid, post, Rc, by rw [e]; simp⟩

mutual
theorem RTree.ptoks_nearFar : ∀ (S : List CAtom) (L R : List PAtom) (acc : Option ℕ) (t : RTree) (s : BState),
    NearFar (t.ptoks S L R acc s)
  | _, _, _, none, .equality .nil, _ => by intro _ _ _ h; simp [RTree.ptoks] at h
  | _, L, R, some Q, .equality .nil, s => by
    intro κ P Lc h
    simp only [RTree.ptoks, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq,
      CTok.item.injEq, RItem.mk.injEq] at h
    rcases h with ⟨⟨rfl, -, rfl⟩, rfl⟩ | ⟨⟨-, h, -⟩, -⟩
    · exact ⟨[], [], [], R, rfl⟩
    · cases h
  | S, L, R, acc, .equality (.cons t rest), s => by rw [RTree.ptoks]; exact RForest.ptoks_nearFar _ _ _ _ _ _
  | S, L, R, acc, .crossing key p inv c, s => by rw [RTree.ptoks]; exact RTree.ptoks_nearFar _ _ _ _ _ _
  | _, _, _, none, .readout _ _ _ _, _ => by intro _ _ _ h; simp [RTree.ptoks] at h
  | _, _, _, some _, .readout _ _ _ _, _ => by intro _ _ _ h; simp [RTree.ptoks] at h
  | _, _, _, none, .corner _, _ => by intro _ _ _ h; simp [RTree.ptoks] at h
  | _, L, R, some Q, .corner c, s => by
    intro κ P Lc h
    simp only [RTree.ptoks, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq,
      CTok.item.injEq, RItem.mk.injEq, reduceCtorEq, false_and] at h
    rcases h with ⟨⟨rfl, -, rfl⟩, rfl⟩ | h | ⟨⟨-, h, -⟩, -⟩
    · exact ⟨[], [(CTok.corner c, [.corner c])], [], R, rfl⟩
    · simp at h
    · cases h

theorem RForest.ptoks_nearFar : ∀ (S : List CAtom) (L R : List PAtom) (acc : Option ℕ) (cs : RForest) (s : BState),
    NearFar (cs.ptoks S L R acc s)
  | _, _, _, _, .nil, _ => by intro _ _ _ h; simp [RForest.ptoks] at h
  | S, L, R, acc, .cons t .nil, s => by rw [RForest.ptoks]; exact RTree.ptoks_nearFar _ _ _ _ _ _
  | S, L, R, acc, .cons t (.cons t' rest), s => by
    rw [RForest.ptoks, ← List.singleton_append]
    refine (RTree.ptoks_nearFar _ _ _ _ _ _).append ((?_ : NearFar _).append (RForest.ptoks_nearFar _ _ _ _ _ _))
    intro _ _ _ h; simp at h
end

section Hub

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ}
  {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}

theorem hubTok_cupAdj : CupBAdj (r.hubTok x) [] ∧ CupAAdj (r.hubTok x) [] :=
  RTree.ptoks_cupAdj [] [] [] none (r.cvTree x) r.cvState (fun _ => ⟨rfl, rfl⟩) ⟨by simp, by simp⟩ ⟨by simp, by simp⟩

/-- **A second half of a cup of an item stands after a gap.** -/
theorem hubTok_cupB {it : RItem} {Ch : List PAtom} {P : ℕ} {S : List CAtom} (h : (CTok.item it, Ch) ∈ r.hubTok x)
    (hc : PAtom.cupB P S ∈ Ch) : ∃ B, (Ch = .cupB P S :: B ∧ ∀ P' S', PAtom.cupB P' S' ∉ B) ∧
      ∃ pre post itA A, r.hubTok x =
      pre ++ (CTok.item itA, A ++ [.cupA P S]) :: (CTok.gap (some P), [.gapM (some P)]) :: (CTok.item it, Ch) :: post := by
  obtain ⟨⟨B, hB⟩, h' | h'⟩ := hubTok_cupAdj.1 it Ch P S h hc
  · obtain ⟨L', hL', -⟩ := h'; cases hL'
  · exact ⟨B, hB, h'⟩

/-- **A first half of a cup of an item stands before a gap.** -/
theorem hubTok_cupA {it : RItem} {Ch : List PAtom} {P : ℕ} {S : List CAtom} (h : (CTok.item it, Ch) ∈ r.hubTok x)
    (hc : PAtom.cupA P S ∈ Ch) : ∃ A, (Ch = A ++ [.cupA P S] ∧ ∀ P' S', PAtom.cupA P' S' ∉ A) ∧
      ∃ pre post itB B, r.hubTok x =
      pre ++ (CTok.item it, Ch) :: (CTok.gap (some P), [.gapM (some P)]) :: (CTok.item itB, .cupB P S :: B) :: post := by
  obtain ⟨⟨A, hA⟩, h' | h'⟩ := hubTok_cupAdj.2 it Ch P S h hc
  · obtain ⟨R', hR', -⟩ := h'; cases R' <;> simp at hR'
  · exact ⟨A, hA, h'⟩

theorem hubTok_nearFar : NearFar (r.hubTok x) := RTree.ptoks_nearFar _ _ _ _ _ _

end Hub

end SymPlGH.Paper.Section14Record
