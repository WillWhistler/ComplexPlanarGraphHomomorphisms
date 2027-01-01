module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitDefs
public import SymPlGH.Paper.Section14RecordPlusRuns

/-!
# The crossings of the trees after the visit (Theorem 14.10, `The diagram`)

The trees after the visit of the unshaded bigon drop the crossing `κQ` (`RTree.dropKey`) and put a crossing by the
dual of the string of `PQ` on the leg of every visited corner leaf (`RTree.visitLeaves`), with the inverse passage.
So the crossings of a tree after these two operations are its crossings but that of `κQ`, and the new crossings at
its corner leaves (`RTree.mem_crossingsKN_visit`, `RTree.mem_crossingsKI_visit`); its readout leaves stay
(`RTree.readoutsKND_visit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {κ : ℕ}

mutual
theorem RTree.mem_crossingsKN_dropKey : ∀ (t : RTree) (x : ℕ × ℕ),
    x ∈ (RTree.dropKey κ t).crossingsKN ↔ x ∈ t.crossingsKN ∧ x.1 ≠ κ
  | .equality cs, x => by simp only [RTree.dropKey, RTree.crossingsKN, RForest.mem_crossingsKN_dropKey cs x]
  | .crossing k p b c, x => by
    unfold RTree.dropKey
    split
    · next hk =>
      have ih := RTree.mem_crossingsKN_dropKey c x
      rw [ih]
      simp only [RTree.crossingsKN, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨.inr h1, h2⟩
      · rintro ⟨h | h1, h2⟩
        · exact absurd (by rw [h]; exact hk) h2
        · exact ⟨h1, h2⟩
    · next hk =>
      simp only [RTree.crossingsKN, List.mem_cons, RTree.mem_crossingsKN_dropKey c x]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨.inl rfl, hk⟩
        · exact ⟨.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact .inl rfl
        · exact .inr ⟨h1, h2⟩
  | .readout _ _ _ _, x => by simp [RTree.dropKey, RTree.crossingsKN]
  | .corner _, x => by simp [RTree.dropKey, RTree.crossingsKN]
theorem RForest.mem_crossingsKN_dropKey : ∀ (cs : RForest) (x : ℕ × ℕ),
    x ∈ (RForest.dropKey κ cs).crossingsKN ↔ x ∈ cs.crossingsKN ∧ x.1 ≠ κ
  | .nil, x => by simp [RForest.dropKey, RForest.crossingsKN]
  | .cons t rest, x => by
    simp only [RForest.dropKey, RForest.crossingsKN, List.mem_append, RTree.mem_crossingsKN_dropKey t x,
      RForest.mem_crossingsKN_dropKey rest x]
    tauto
end

mutual
theorem RTree.mem_crossingsKI_dropKey : ∀ (t : RTree) (x : ℕ × Bool),
    x ∈ (RTree.dropKey κ t).crossingsKI ↔ x ∈ t.crossingsKI ∧ x.1 ≠ κ
  | .equality cs, x => by simp only [RTree.dropKey, RTree.crossingsKI, RForest.mem_crossingsKI_dropKey cs x]
  | .crossing k p b c, x => by
    unfold RTree.dropKey
    split
    · next hk =>
      have ih := RTree.mem_crossingsKI_dropKey c x
      rw [ih]
      simp only [RTree.crossingsKI, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨.inr h1, h2⟩
      · rintro ⟨h | h1, h2⟩
        · exact absurd (by rw [h]; exact hk) h2
        · exact ⟨h1, h2⟩
    · next hk =>
      simp only [RTree.crossingsKI, List.mem_cons, RTree.mem_crossingsKI_dropKey c x]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨.inl rfl, hk⟩
        · exact ⟨.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact .inl rfl
        · exact .inr ⟨h1, h2⟩
  | .readout _ _ _ _, x => by simp [RTree.dropKey, RTree.crossingsKI]
  | .corner _, x => by simp [RTree.dropKey, RTree.crossingsKI]
theorem RForest.mem_crossingsKI_dropKey : ∀ (cs : RForest) (x : ℕ × Bool),
    x ∈ (RForest.dropKey κ cs).crossingsKI ↔ x ∈ cs.crossingsKI ∧ x.1 ≠ κ
  | .nil, x => by simp [RForest.dropKey, RForest.crossingsKI]
  | .cons t rest, x => by
    simp only [RForest.dropKey, RForest.crossingsKI, List.mem_append, RTree.mem_crossingsKI_dropKey t x,
      RForest.mem_crossingsKI_dropKey rest x]
    tauto
end

mutual
theorem RTree.readoutsKND_dropKey : ∀ t : RTree, (RTree.dropKey κ t).readoutsKND = t.readoutsKND
  | .equality cs => by simp only [RTree.dropKey, RTree.readoutsKND, RForest.readoutsKND_dropKey cs]
  | .crossing k p b c => by
    unfold RTree.dropKey
    split
    · exact RTree.readoutsKND_dropKey c
    · simp only [RTree.readoutsKND, RTree.readoutsKND_dropKey c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.readoutsKND_dropKey : ∀ cs : RForest, (RForest.dropKey κ cs).readoutsKND = cs.readoutsKND
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.dropKey, RForest.readoutsKND, RTree.readoutsKND_dropKey t, RForest.readoutsKND_dropKey rest]
end

variable {g : ℕ → Option ℕ} {P : ℕ}

mutual
theorem RTree.mem_crossingsKN_visitLeaves : ∀ (t : RTree) (x : ℕ × ℕ),
    x ∈ (RTree.visitLeaves g P t).crossingsKN ↔ x ∈ t.crossingsKN ∨ ∃ c ∈ t.cornerNames, ∃ k, g c = some k ∧ x = (k, P)
  | .equality cs, x => by
    simp only [RTree.visitLeaves, RTree.crossingsKN, RTree.cornerNames, RForest.mem_crossingsKN_visitLeaves cs x]
  | .crossing k p b c, x => by
    simp only [RTree.visitLeaves, RTree.crossingsKN, RTree.cornerNames, List.mem_cons,
      RTree.mem_crossingsKN_visitLeaves c x]
    tauto
  | .readout _ _ _ _, x => by simp [RTree.visitLeaves, RTree.crossingsKN, RTree.cornerNames]
  | .corner c, x => by
    simp only [RTree.visitLeaves, RTree.cornerNames, List.mem_singleton]
    cases h : g c with
    | none => simp [RTree.crossingsKN, h]
    | some k =>
      simp only [RTree.crossingsKN, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro rfl; exact .inr ⟨c, rfl, k, h, rfl⟩
      · rintro (h' | ⟨c', rfl, k', h', rfl⟩)
        · cases h'
        · rw [h] at h'; cases h'; rfl
theorem RForest.mem_crossingsKN_visitLeaves : ∀ (cs : RForest) (x : ℕ × ℕ),
    x ∈ (RForest.visitLeaves g P cs).crossingsKN ↔
      x ∈ cs.crossingsKN ∨ ∃ c ∈ cs.cornerNames, ∃ k, g c = some k ∧ x = (k, P)
  | .nil, x => by simp [RForest.visitLeaves, RForest.crossingsKN, RForest.cornerNames]
  | .cons t rest, x => by
    simp only [RForest.visitLeaves, RForest.crossingsKN, RForest.cornerNames, List.mem_append,
      RTree.mem_crossingsKN_visitLeaves t x, RForest.mem_crossingsKN_visitLeaves rest x]
    constructor
    · rintro ((h | ⟨c, hc, k, h1, h2⟩) | (h | ⟨c, hc, k, h1, h2⟩))
      · exact .inl (.inl h)
      · exact .inr ⟨c, .inl hc, k, h1, h2⟩
      · exact .inl (.inr h)
      · exact .inr ⟨c, .inr hc, k, h1, h2⟩
    · rintro ((h | h) | ⟨c, hc | hc, k, h1, h2⟩)
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · exact .inl (.inr ⟨c, hc, k, h1, h2⟩)
      · exact .inr (.inr ⟨c, hc, k, h1, h2⟩)
end

mutual
theorem RTree.mem_crossingsKI_visitLeaves : ∀ (t : RTree) (x : ℕ × Bool),
    x ∈ (RTree.visitLeaves g P t).crossingsKI ↔
      x ∈ t.crossingsKI ∨ ∃ c ∈ t.cornerNames, ∃ k, g c = some k ∧ x = (k, true)
  | .equality cs, x => by
    simp only [RTree.visitLeaves, RTree.crossingsKI, RTree.cornerNames, RForest.mem_crossingsKI_visitLeaves cs x]
  | .crossing k p b c, x => by
    simp only [RTree.visitLeaves, RTree.crossingsKI, RTree.cornerNames, List.mem_cons,
      RTree.mem_crossingsKI_visitLeaves c x]
    tauto
  | .readout _ _ _ _, x => by simp [RTree.visitLeaves, RTree.crossingsKI, RTree.cornerNames]
  | .corner c, x => by
    simp only [RTree.visitLeaves, RTree.cornerNames, List.mem_singleton]
    cases h : g c with
    | none => simp [RTree.crossingsKI, h]
    | some k =>
      simp only [RTree.crossingsKI, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro rfl; exact .inr ⟨c, rfl, k, h, rfl⟩
      · rintro (h' | ⟨c', rfl, k', h', rfl⟩)
        · cases h'
        · rw [h] at h'; cases h'; rfl
theorem RForest.mem_crossingsKI_visitLeaves : ∀ (cs : RForest) (x : ℕ × Bool),
    x ∈ (RForest.visitLeaves g P cs).crossingsKI ↔
      x ∈ cs.crossingsKI ∨ ∃ c ∈ cs.cornerNames, ∃ k, g c = some k ∧ x = (k, true)
  | .nil, x => by simp [RForest.visitLeaves, RForest.crossingsKI, RForest.cornerNames]
  | .cons t rest, x => by
    simp only [RForest.visitLeaves, RForest.crossingsKI, RForest.cornerNames, List.mem_append,
      RTree.mem_crossingsKI_visitLeaves t x, RForest.mem_crossingsKI_visitLeaves rest x]
    constructor
    · rintro ((h | ⟨c, hc, k, h1, h2⟩) | (h | ⟨c, hc, k, h1, h2⟩))
      · exact .inl (.inl h)
      · exact .inr ⟨c, .inl hc, k, h1, h2⟩
      · exact .inl (.inr h)
      · exact .inr ⟨c, .inr hc, k, h1, h2⟩
    · rintro ((h | h) | ⟨c, hc | hc, k, h1, h2⟩)
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · exact .inl (.inr ⟨c, hc, k, h1, h2⟩)
      · exact .inr (.inr ⟨c, hc, k, h1, h2⟩)
end

mutual
theorem RTree.readoutsKND_visitLeaves : ∀ t : RTree, (RTree.visitLeaves g P t).readoutsKND = t.readoutsKND
  | .equality cs => by simp only [RTree.visitLeaves, RTree.readoutsKND, RForest.readoutsKND_visitLeaves cs]
  | .crossing k p b c => by simp only [RTree.visitLeaves, RTree.readoutsKND, RTree.readoutsKND_visitLeaves c]
  | .readout _ _ _ _ => rfl
  | .corner c => by
    simp only [RTree.visitLeaves]
    cases g c <;> rfl
theorem RForest.readoutsKND_visitLeaves : ∀ cs : RForest, (RForest.visitLeaves g P cs).readoutsKND = cs.readoutsKND
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.visitLeaves, RForest.readoutsKND, RTree.readoutsKND_visitLeaves t,
      RForest.readoutsKND_visitLeaves rest]
end

end SymPlGH.Paper.Section14Record
