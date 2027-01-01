module

public import SymPlGH.Paper.Section14RecordMoveM2Op

/-!
# The program of the contraction grows by appended nodes (Lemma 14.8 on records)

The string of the moved interval is written by appending nodes (`writePieces_grow`), and the normal form appends the
nodes of merged and absorbed crossings (`RTree.norm_grow`). So the program of the record after the contraction is the
old program with nodes appended (`m2Core_program`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem writePiece_grow (s : WordProgram × ℕ) (x : ℕ × Bool) : ∃ more, (writePiece s x).1 = s.1 ++ more := by
  unfold writePiece
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem foldl_writePiece_grow : ∀ (ps : List (ℕ × Bool)) (s : WordProgram × ℕ),
    ∃ more, (ps.foldl writePiece s).1 = s.1 ++ more
  | [], s => ⟨[], by simp⟩
  | x :: ps, s => by
    obtain ⟨m₁, h₁⟩ := writePiece_grow s x
    obtain ⟨m₂, h₂⟩ := foldl_writePiece_grow ps (writePiece s x)
    exact ⟨m₁ ++ m₂, by rw [List.foldl_cons, h₂, h₁, List.append_assoc]⟩

theorem firstPiece_grow (ws : WordProgram) (x : ℕ × Bool) : ∃ more, (firstPiece ws x).1 = ws ++ more := by
  unfold firstPiece
  split
  · exact ⟨_, rfl⟩
  · exact ⟨[], by simp⟩

/-- **Writing the string of the pieces appends nodes to the program.** -/
theorem writePieces_grow (ws : WordProgram) : ∀ ps : List (ℕ × Bool), ∃ more, (writePieces ws ps).1 = ws ++ more
  | [] => ⟨_, rfl⟩
  | x :: ps => by
    obtain ⟨m₁, h₁⟩ := firstPiece_grow ws x
    obtain ⟨m₂, h₂⟩ := foldl_writePiece_grow ps (firstPiece ws x)
    exact ⟨m₁ ++ m₂, by rw [writePieces, h₂, h₁, List.append_assoc]⟩

theorem mergeNodes_grow (ws : WordProgram) (p₁ : ℕ) (inv₁ : Bool) (p₂ : ℕ) (inv₂ : Bool) :
    ∃ more, (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2 = ws ++ more := by
  unfold mergeNodes
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem RTree.crossOn_grow (key p : ℕ) (inv : Bool) (c : RTree) (s : WordProgram × ℕ) :
    ∃ more, (RTree.crossOn key p inv c s).2.1.1 = s.1 ++ more := by
  match c with
  | .equality .nil => exact ⟨[], by simp [RTree.crossOn]⟩
  | .crossing k₂ p₂ inv₂ c₂ => simpa [RTree.crossOn] using mergeNodes_grow s.1 p inv p₂ inv₂
  | .readout kr k z d => exact ⟨_, rfl⟩
  | .equality (.cons t rest) => exact ⟨[], by simp [RTree.crossOn]⟩
  | .corner c => exact ⟨[], by simp [RTree.crossOn]⟩

mutual
/-- **The normal form appends nodes to the program.** -/
theorem RTree.norm_grow : ∀ (t : RTree) (s : WordProgram × ℕ), ∃ more, (t.norm s).2.1.1 = s.1 ++ more
  | .equality cs, s => by simpa [RTree.norm] using RForest.norm_grow cs s
  | .crossing key p inv c, s => by
    obtain ⟨m₁, h₁⟩ := RTree.norm_grow c s
    obtain ⟨m₂, h₂⟩ := RTree.crossOn_grow key p inv (c.norm s).1 (c.norm s).2.1
    exact ⟨m₁ ++ m₂, by simp only [RTree.norm]; rw [h₂, h₁, List.append_assoc]⟩
  | .readout _ _ _ _, s => ⟨[], by simp [RTree.norm]⟩
  | .corner _, s => ⟨[], by simp [RTree.norm]⟩

/-- The normal form of a forest appends nodes to the program. -/
theorem RForest.norm_grow : ∀ (cs : RForest) (s : WordProgram × ℕ), ∃ more, (cs.norm s).2.1.1 = s.1 ++ more
  | .nil, s => ⟨[], by simp [RForest.norm]⟩
  | .cons t rest, s => by
    obtain ⟨m₁, h₁⟩ := RTree.norm_grow t s
    obtain ⟨m₂, h₂⟩ := RForest.norm_grow rest (t.norm s).2.1
    exact ⟨m₁ ++ m₂, by simp only [RForest.norm]; rw [h₂, h₁, List.append_assoc]⟩
end

theorem m2Write_grow (ws : WordProgram) (ps : List (ℕ × Bool)) : ∃ more, (m2Write ws ps).1 = ws ++ more := by
  unfold m2Write
  split
  · exact ⟨[], by simp⟩
  · exact writePieces_grow ws ps

/-- **The program after the contraction is the old program with nodes appended.** -/
theorem m2Core_program {r r' : Record} {d : ℕ} (h : m2Core r d = some r') : ∃ more, r'.program = r.program ++ more := by
  unfold m2Core at h
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨m₁, h₁⟩ := m2Write_grow r.program (intervalPieces (r.m2Interval (r.m2z d)))
  obtain ⟨m₂, h₂⟩ := RTree.norm_grow (m2Merge (intervalPieces (r.m2Interval (r.m2z d))) (2 * r.keyBound)
    (m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).2
    (r.rerootAt r.keyBound (r.graph.m2ra (r.m2z d)))
    (r.rerootAt r.keyBound (r.graph.R (r.graph.L (r.m2z d)))))
    ((m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).1, 2 * r.keyBound + 1)
  exact ⟨m₁ ++ m₂, by simp only at h₂ ⊢; rw [h₂, h₁, List.append_assoc]⟩

end SymPlGH.Paper.Section14Record
