module

public import SymPlGH.Paper.Section14RecordMoveM2InvProgram

/-!
# The strings of the program after the contraction are nonempty (proof of Lemma 14.23)

A program that refers backwards and has no empty node has nonempty strings at all its nodes
(`words_nonempty_of_noEmpty`); a program with nonempty strings has no empty node (`noEmpty_of_words_nonempty`).
Writing the string of a nonempty list of pieces (`writePieces_noEmpty`) and the normal form (`RTree.norm_noEmpty`)
append concatenations and duals only.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- A program without empty nodes. -/
def NoEmpty (ws : WordProgram) : Prop := ∀ n ∈ ws, n ≠ .empty

theorem NoEmpty.append {a b : WordProgram} (ha : NoEmpty a) (hb : NoEmpty b) : NoEmpty (a ++ b) := by
  intro n hn
  rcases List.mem_append.mp hn with h | h
  · exact ha n h
  · exact hb n h

theorem word_snoc_read (ws : WordProgram) (nd : WordNode ℕ ℕ) : (ws ++ [nd]).word ws.length = nd.read ws.word := by
  unfold WordProgram.word WordProgram.reads
  rw [WordProgram.readsFrom_append]
  simp only [WordProgram.readsFrom]
  have hl : (WordProgram.readsFrom [] ws).length = ws.length := by simp [WordProgram.length_readsFrom]
  rw [List.getD_eq_getElem _ _ (by simp [hl])]
  simp [hl]

/-- **The string of a node** reads its children in the program before it. -/
theorem word_eq_read_take (ws : WordProgram) (j : ℕ) (hj : j < ws.length) :
    ws.word j = (ws[j]).read (WordProgram.word (ws.take j)) := by
  have split : ws = ws.take j ++ ([ws[j]] ++ ws.drop (j + 1)) := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hlen : (ws.take j).length = j := by simp [Nat.min_eq_left hj.le]
  calc ws.word j = WordProgram.word (ws.take j ++ ([ws[j]] ++ ws.drop (j + 1))) j :=
        congrArg (fun l : WordProgram => l.word j) split
    _ = WordProgram.word ((ws.take j ++ [ws[j]]) ++ ws.drop (j + 1)) j := by rw [List.append_assoc]
    _ = WordProgram.word (ws.take j ++ [ws[j]]) j := WordProgram.word_append _ _ (by simp; omega)
    _ = WordProgram.word (ws.take j ++ [ws[j]]) (ws.take j).length := by rw [hlen]
    _ = _ := word_snoc_read _ _

/-- **A program that refers backwards and has no empty node has nonempty strings.** -/
theorem words_nonempty_of_noEmpty {ws : WordProgram} (hB : Backward ws) (hN : NoEmpty ws) :
    ∀ p < ws.length, ws.word p ≠ [] := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp
    rw [word_eq_read_take ws p hp]
    have hb := hB p hp
    have hn := hN _ (List.getElem_mem hp)
    have htake : ∀ x < p, WordProgram.word (ws.take p) x = ws.word x := by
      intro x hx
      conv_rhs => rw [← List.take_append_drop p ws]
      rw [WordProgram.word_append _ _ (by simp; omega)]
    revert hb hn
    cases ws[p] with
    | empty => intro _ hn; exact absurd rfl hn
    | letter a o => intro _ _; simp [WordNode.read]
    | cat x y =>
      intro hb _
      simp only [WordNode.read, ne_eq, List.append_eq_nil_iff, not_and]
      intro h0
      exact absurd (by rw [← htake x hb.1]; exact h0) (ih x hb.1 (by omega))
    | dual x =>
      intro hb _
      simp only [WordNode.read, WordNode.dualWord, ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff]
      intro h0
      exact ih x hb (by omega) (by rw [← htake x hb]; exact h0)

/-- **A program with nonempty strings has no empty node.** -/
theorem noEmpty_of_words_nonempty {ws : WordProgram} (h : ∀ p < ws.length, ws.word p ≠ []) : NoEmpty ws := by
  intro n hn he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
  apply h j hj
  rw [word_eq_read_take ws j hj, he]
  rfl

/-! ## The nodes the move writes -/

theorem writePiece_noEmpty (s : WordProgram × ℕ) (x : ℕ × Bool) :
    ∃ more, (writePiece s x).1 = s.1 ++ more ∧ NoEmpty more := by
  unfold writePiece
  split
  · exact ⟨_, rfl, by simp [NoEmpty]⟩
  · exact ⟨_, rfl, by simp [NoEmpty]⟩

theorem foldl_writePiece_noEmpty : ∀ (ps : List (ℕ × Bool)) (s : WordProgram × ℕ),
    ∃ more, (ps.foldl writePiece s).1 = s.1 ++ more ∧ NoEmpty more
  | [], s => ⟨[], by simp, by simp [NoEmpty]⟩
  | x :: ps, s => by
    obtain ⟨m₁, h₁, n₁⟩ := writePiece_noEmpty s x
    obtain ⟨m₂, h₂, n₂⟩ := foldl_writePiece_noEmpty ps (writePiece s x)
    exact ⟨m₁ ++ m₂, by rw [List.foldl_cons, h₂, h₁, List.append_assoc], n₁.append n₂⟩

/-- **Writing the string of a nonempty list of pieces appends no empty node.** -/
theorem writePieces_noEmpty (ws : WordProgram) (ps : List (ℕ × Bool)) (hne : ps ≠ []) :
    ∃ more, (writePieces ws ps).1 = ws ++ more ∧ NoEmpty more := by
  match ps, hne with
  | x :: ps, _ =>
    have h₁ : ∃ m, (firstPiece ws x).1 = ws ++ m ∧ NoEmpty m := by
      unfold firstPiece
      split
      · exact ⟨_, rfl, by simp [NoEmpty]⟩
      · exact ⟨[], by simp, by simp [NoEmpty]⟩
    obtain ⟨m₁, h₁, n₁⟩ := h₁
    obtain ⟨m₂, h₂, n₂⟩ := foldl_writePiece_noEmpty ps (firstPiece ws x)
    exact ⟨m₁ ++ m₂, by rw [writePieces, h₂, h₁, List.append_assoc], n₁.append n₂⟩

theorem mergeNodes_noEmpty (ws : WordProgram) (p₁ : ℕ) (inv₁ : Bool) (p₂ : ℕ) (inv₂ : Bool) :
    ∃ more, (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2 = ws ++ more ∧ NoEmpty more := by
  unfold mergeNodes
  split
  · refine ⟨_, rfl, ?_⟩
    simp only [NoEmpty, List.mem_singleton, mergeNode]
    rintro n rfl; split <;> simp
  · split
    · exact ⟨_, rfl, by simp [NoEmpty]⟩
    · exact ⟨_, rfl, by simp [NoEmpty]⟩

theorem RTree.crossOn_noEmpty (key p : ℕ) (inv : Bool) (c : RTree) (s : WordProgram × ℕ) :
    ∃ more, (RTree.crossOn key p inv c s).2.1.1 = s.1 ++ more ∧ NoEmpty more := by
  match c with
  | .equality .nil => exact ⟨[], by simp [RTree.crossOn], by simp [NoEmpty]⟩
  | .crossing k₂ p₂ inv₂ c₂ => simpa [RTree.crossOn] using mergeNodes_noEmpty s.1 p inv p₂ inv₂
  | .readout kr k z d =>
    refine ⟨_, rfl, ?_⟩
    unfold absorbNodes
    split <;> simp [NoEmpty]
  | .equality (.cons t rest) => exact ⟨[], by simp [RTree.crossOn], by simp [NoEmpty]⟩
  | .corner c => exact ⟨[], by simp [RTree.crossOn], by simp [NoEmpty]⟩

mutual
/-- **The normal form appends no empty node.** -/
theorem RTree.norm_noEmpty : ∀ (t : RTree) (s : WordProgram × ℕ),
    ∃ more, (t.norm s).2.1.1 = s.1 ++ more ∧ NoEmpty more
  | .equality cs, s => by simpa [RTree.norm] using RForest.norm_noEmpty cs s
  | .crossing key p inv c, s => by
    obtain ⟨m₁, h₁, n₁⟩ := RTree.norm_noEmpty c s
    obtain ⟨m₂, h₂, n₂⟩ := RTree.crossOn_noEmpty key p inv (c.norm s).1 (c.norm s).2.1
    exact ⟨m₁ ++ m₂, by simp only [RTree.norm]; rw [h₂, h₁, List.append_assoc], n₁.append n₂⟩
  | .readout _ _ _ _, s => ⟨[], by simp [RTree.norm], by simp [NoEmpty]⟩
  | .corner _, s => ⟨[], by simp [RTree.norm], by simp [NoEmpty]⟩

/-- The normal form of a forest appends no empty node. -/
theorem RForest.norm_noEmpty : ∀ (cs : RForest) (s : WordProgram × ℕ),
    ∃ more, (cs.norm s).2.1.1 = s.1 ++ more ∧ NoEmpty more
  | .nil, s => ⟨[], by simp [RForest.norm], by simp [NoEmpty]⟩
  | .cons t rest, s => by
    obtain ⟨m₁, h₁, n₁⟩ := RTree.norm_noEmpty t s
    obtain ⟨m₂, h₂, n₂⟩ := RForest.norm_noEmpty rest (t.norm s).2.1
    exact ⟨m₁ ++ m₂, by simp only [RForest.norm]; rw [h₂, h₁, List.append_assoc], n₁.append n₂⟩
end

theorem m2Write_noEmpty (ws : WordProgram) (ps : List (ℕ × Bool)) :
    ∃ more, (m2Write ws ps).1 = ws ++ more ∧ NoEmpty more := by
  unfold m2Write
  split
  · exact ⟨[], by simp, by simp [NoEmpty]⟩
  · rename_i hne; exact writePieces_noEmpty ws ps hne

/-- **The program after the contraction has no empty node** when the old one has none. -/
theorem m2Core_noEmpty {r r' : Record} {d : ℕ} (h : m2Core r d = some r') (hold : NoEmpty r.program) :
    NoEmpty r'.program := by
  unfold m2Core at h
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨m₁, h₁, n₁⟩ := m2Write_noEmpty r.program (intervalPieces (r.m2Interval (r.m2z d)))
  obtain ⟨m₂, h₂, n₂⟩ := RTree.norm_noEmpty (m2Merge (intervalPieces (r.m2Interval (r.m2z d))) (2 * r.keyBound)
    (m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).2
    (r.rerootAt r.keyBound (r.graph.m2ra (r.m2z d)))
    (r.rerootAt r.keyBound (r.graph.R (r.graph.L (r.m2z d)))))
    ((m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).1, 2 * r.keyBound + 1)
  show NoEmpty (RTree.norm _ _).2.1.1
  simp only at h₂ ⊢
  rw [h₂, h₁]
  exact (hold.append n₁).append n₂

end SymPlGH.Paper.Section14Record
