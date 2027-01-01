module

public import SymPlGH.Paper.Section14RecordMoveWBBareSpec

/-!
# The string of the interval of a contraction (Lemma 14.8)

The contraction moves the interval `F_b j(T_z) F_c` of hanging trees across the corner of the first neighbour, which
leaves a crossing by the string `Y` of the interval. `Y` is the contour word of the trees of the interval: a crossing
by the string `W` shows `W^∨` on its near side and `W` on its far side, a readout leaf shows the string of its node
(`RTree.pieces`). The program writes `Y` as one concatenation per piece after an empty node, with a dual for the
side of each crossing that is read reversed (`writePieces`, repair (b) of the count of Lemma 14.23): `#pieces - 1 + #duals` more nodes, no node with
the empty string, and as many duals as crossings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## The pieces of a contour -/

mutual
/-- **The pieces of the contour of a tree**: a node of the program and whether it is read as its dual. -/
def RTree.pieces : RTree → List (ℕ × Bool)
  | .equality cs => cs.pieces
  | .crossing _ p inv c => (p, !inv) :: (c.pieces ++ [(p, inv)])
  | .readout _ _ p _ => [(p, false)]
  | .corner _ => []

/-- The pieces of the contour of a forest. -/
def RForest.pieces : RForest → List (ℕ × Bool)
  | .nil => []
  | .cons t rest => t.pieces ++ rest.pieces
end

/-- The pieces of an interval of hanging trees. -/
def intervalPieces (fs : List (Bool × RTree)) : List (ℕ × Bool) := fs.flatMap fun f => f.2.pieces

/-- The string of a piece. -/
def pieceWord (ws : WordProgram) (x : ℕ × Bool) : Word := crossWord ws x.1 x.2

/-- The string of a list of pieces. -/
def piecesWord (ws : WordProgram) (ps : List (ℕ × Bool)) : Word := ps.flatMap (pieceWord ws)

mutual
/-- **The readout leaves of a tree read the strings of their nodes** in the strand `K`. -/
def RTree.ReadWords (K : StrandKit) (ws : WordProgram) (nm : Naming) : RTree → Prop
  | .equality cs => RForest.ReadWords K ws nm cs
  | .crossing _ _ _ c => RTree.ReadWords K ws nm c
  | t@(.readout _ _ p _) => (t.toCTree ws nm).word K = ws.word p
  | .corner _ => True

/-- The readout leaves of a forest read the strings of their nodes. -/
def RForest.ReadWords (K : StrandKit) (ws : WordProgram) (nm : Naming) : RForest → Prop
  | .nil => True
  | .cons t rest => RTree.ReadWords K ws nm t ∧ RForest.ReadWords K ws nm rest
end

mutual
/-- **The contour word of a tree is the string of its pieces.** -/
theorem RTree.word_pieces (K : StrandKit) (ws : WordProgram) (nm : Naming) :
    ∀ t : RTree, t.ReadWords K ws nm → (t.toCTree ws nm).word K = piecesWord ws t.pieces
  | .equality cs, h => by
    simp only [RTree.toCTree, CTree.word, RTree.pieces]
    exact RForest.word_pieces K ws nm cs h
  | .crossing _ p inv c, h => by
    simp only [RTree.toCTree, CTree.word, RTree.pieces, piecesWord, List.flatMap_cons, List.flatMap_append,
      List.flatMap_nil, List.append_nil, pieceWord]
    rw [RTree.word_pieces K ws nm c h, crossWord_not]
    rfl
  | .readout _ _ p _, h => by
    simp only [RTree.ReadWords] at h
    simp [h, RTree.pieces, piecesWord, pieceWord, crossWord]
  | .corner _, _ => rfl

/-- The contour word of a forest is the string of its pieces. -/
theorem RForest.word_pieces (K : StrandKit) (ws : WordProgram) (nm : Naming) :
    ∀ cs : RForest, cs.ReadWords K ws nm → (cs.toCForest ws nm).word K = piecesWord ws cs.pieces
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [RForest.toCForest, CForest.word, RForest.pieces, piecesWord, List.flatMap_append]
    rw [RTree.word_pieces K ws nm t h.1, RForest.word_pieces K ws nm rest h.2]
    rfl
end

/-! ## Writing the pieces -/

/-- **One piece written after the accumulated node `acc`**: a concatenation, after a dual when the piece is read
reversed. -/
def writePiece (s : WordProgram × ℕ) (x : ℕ × Bool) : WordProgram × ℕ :=
  if x.2 then (s.1 ++ [.dual x.1, .cat s.2 s.1.length], s.1.length + 1)
  else (s.1 ++ [.cat s.2 x.1], s.1.length)

/-- The first piece: its node, or its dual written. -/
def firstPiece (ws : WordProgram) (x : ℕ × Bool) : WordProgram × ℕ :=
  if x.2 then (ws ++ [.dual x.1], ws.length) else (ws, x.1)

/-- **The node of the string of a list of pieces**: the first piece (its dual written when it is read reversed), then
one concatenation per further piece (an empty node for no piece). -/
def writePieces (ws : WordProgram) : List (ℕ × Bool) → WordProgram × ℕ
  | [] => (ws ++ [.empty], ws.length)
  | x :: ps => ps.foldl writePiece (firstPiece ws x)

/-- The duals among the pieces. -/
def dualCount (ps : List (ℕ × Bool)) : ℕ := (ps.filter fun x => x.2).length

theorem word_snoc_two (ws : WordProgram) (n₀ n₁ : WordNode ℕ ℕ) :
    (ws ++ [n₀, n₁]).word (ws.length + 1) =
      n₁.read (fun i => if i = ws.length then n₀.read ws.word else ws.word i) := by
  have l₁ : (ws ++ [n₀]).length = ws.length + 1 := by simp
  rw [show ws ++ [n₀, n₁] = (ws ++ [n₀]) ++ [n₁] by simp, ← l₁, word_snoc]
  congr 1
  funext i
  split_ifs with h
  · subst h; rw [word_snoc]
  · by_cases hi : i < ws.length
    · rw [WordProgram.word_append _ _ hi]
    · rw [word_ge _ (by simp; omega), word_ge _ (by omega)]

/-- **The invariant of the writing**: the program extends the old one and refers backwards, the accumulated node is
in it and reads the string of the pieces written. -/
theorem writePiece_spec {ws₀ : WordProgram} (hB₀ : Backward ws₀) :
    ∀ (ps : List (ℕ × Bool)) (s : WordProgram × ℕ) (W : Word), (∀ x ∈ ps, x.1 < ws₀.length) →
      (∃ more, s.1 = ws₀ ++ more) → Backward s.1 → s.2 < s.1.length → s.1.word s.2 = W →
      (∃ more, (ps.foldl writePiece s).1 = ws₀ ++ more) ∧ Backward (ps.foldl writePiece s).1 ∧
        (ps.foldl writePiece s).2 < (ps.foldl writePiece s).1.length ∧
        (ps.foldl writePiece s).1.word (ps.foldl writePiece s).2 = W ++ piecesWord ws₀ ps ∧
        (ps.foldl writePiece s).1.length = s.1.length + ps.length + dualCount ps
  | [], s, W, _, h₁, h₂, h₃, h₄ => ⟨h₁, h₂, h₃, by simpa [piecesWord] using h₄, by simp [dualCount]⟩
  | x :: ps, s, W, hps, ⟨more, hm⟩, hB, hacc, hW => by
    have hx : x.1 < s.1.length := by
      have := hps x List.mem_cons_self; rw [hm, List.length_append]; omega
    have hxw : s.1.word x.1 = ws₀.word x.1 := by
      rw [hm]; exact WordProgram.word_append _ _ (hps x List.mem_cons_self)
    have step : (∃ more', (writePiece s x).1 = ws₀ ++ more') ∧ Backward (writePiece s x).1 ∧
        (writePiece s x).2 < (writePiece s x).1.length ∧
        (writePiece s x).1.word (writePiece s x).2 = W ++ pieceWord ws₀ x ∧
        (writePiece s x).1.length = s.1.length + 1 + (if x.2 then 1 else 0) := by
      unfold writePiece
      split_ifs with h2
      · refine ⟨⟨more ++ [.dual x.1, .cat s.2 s.1.length], by rw [hm]; simp⟩, ?_, by simp, ?_, by simp⟩
        · have h₁ := backward_snoc_dual hB hx
          have h₂ := backward_snoc_cat h₁ (x := s.2) (y := s.1.length) (by simp; omega) (by simp)
          simpa using h₂
        · rw [word_snoc_two]
          simp only [WordNode.read, show s.2 ≠ s.1.length by omega, ite_false, ite_true, hW, pieceWord, crossWord,
            h2, hxw]
      · refine ⟨⟨more ++ [.cat s.2 x.1], by rw [hm]; simp⟩, backward_snoc_cat hB hacc hx, by simp, ?_, by simp⟩
        rw [word_snoc]
        simp only [WordNode.read, hW, pieceWord, crossWord, Bool.not_eq_true] at h2 ⊢
        simp [h2, hxw]
    obtain ⟨s1, s2, s3, s4, s5⟩ := step
    obtain ⟨r1, r2, r3, r4, r5⟩ := writePiece_spec hB₀ ps (writePiece s x) (W ++ pieceWord ws₀ x)
      (fun y hy => hps y (List.mem_cons_of_mem _ hy)) s1 s2 s3 s4
    refine ⟨r1, r2, r3, ?_, ?_⟩
    · rw [List.foldl_cons, r4]; simp [piecesWord, List.append_assoc]
    · rw [List.foldl_cons, r5, s5]
      cases h : x.2 <;> simp [dualCount, h] <;> omega

/-- The first piece written: the program extends the old one, refers backwards, and the node reads the piece. -/
theorem firstPiece_spec {ws : WordProgram} (hB : Backward ws) (x : ℕ × Bool) (hx : x.1 < ws.length) :
    (∃ more, (firstPiece ws x).1 = ws ++ more) ∧ Backward (firstPiece ws x).1 ∧
      (firstPiece ws x).2 < (firstPiece ws x).1.length ∧
      (firstPiece ws x).1.word (firstPiece ws x).2 = pieceWord ws x ∧
      (firstPiece ws x).1.length = ws.length + (if x.2 then 1 else 0) := by
  unfold firstPiece
  split_ifs with h
  · exact ⟨⟨_, rfl⟩, backward_snoc_dual hB hx, by simp, by simp [word_snoc, WordNode.read, pieceWord, crossWord, h],
      by simp⟩
  · exact ⟨⟨[], by simp⟩, hB, hx, by simp [pieceWord, crossWord, h], by simp⟩

/-- **The node of the string of the pieces**: the program extends the old one by `#pieces - 1 + #duals` nodes,
refers backwards, and the node reads the string of the pieces. -/
theorem writePieces_spec {ws : WordProgram} (hB : Backward ws) (ps : List (ℕ × Bool)) (hne : ps ≠ [])
    (hps : ∀ x ∈ ps, x.1 < ws.length) :
    (∃ more, (writePieces ws ps).1 = ws ++ more) ∧ Backward (writePieces ws ps).1 ∧
      (writePieces ws ps).2 < (writePieces ws ps).1.length ∧
      (writePieces ws ps).1.word (writePieces ws ps).2 = piecesWord ws ps ∧
      (writePieces ws ps).1.length + 1 = ws.length + ps.length + dualCount ps := by
  match ps, hne with
  | x :: ps, _ =>
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := firstPiece_spec hB x (hps x List.mem_cons_self)
    have h := writePiece_spec hB ps (firstPiece ws x) (pieceWord ws x)
      (fun y hy => hps y (List.mem_cons_of_mem _ hy)) f₁ f₂ f₃ f₄
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
    refine ⟨h₁, h₂, h₃, ?_, ?_⟩
    · show (ps.foldl writePiece (firstPiece ws x)).1.word (ps.foldl writePiece (firstPiece ws x)).2 = _
      rw [h₄]; simp [piecesWord]
    · show (ps.foldl writePiece (firstPiece ws x)).1.length + 1 = _
      rw [h₅, f₅]
      cases hx : x.2 <;> simp [dualCount, List.filter_cons, hx] <;> omega

/-! ## The nodes of the pieces -/

/-- **The node of each piece** when the pieces are written from a program of `n` nodes: the dual written for a
piece read reversed, the node itself otherwise. -/
def pieceNodesFrom : ℕ → List (ℕ × Bool) → List ℕ
  | _, [] => []
  | n, x :: ps => if x.2 then n :: pieceNodesFrom (n + 2) ps else x.1 :: pieceNodesFrom (n + 1) ps

/-- The nodes of the pieces written by `writePieces`. -/
def pieceNodes (ws : WordProgram) : List (ℕ × Bool) → List ℕ
  | [] => []
  | x :: ps => (firstPiece ws x).2 :: pieceNodesFrom (firstPiece ws x).1.length ps

theorem length_pieceNodesFrom : ∀ (n : ℕ) (ps : List (ℕ × Bool)), (pieceNodesFrom n ps).length = ps.length
  | _, [] => rfl
  | n, x :: ps => by
    unfold pieceNodesFrom
    split_ifs <;> simp [length_pieceNodesFrom]

theorem foldl_writePiece_extends : ∀ (ps : List (ℕ × Bool)) (s : WordProgram × ℕ),
    ∃ more, (ps.foldl writePiece s).1 = s.1 ++ more
  | [], s => ⟨[], by simp⟩
  | x :: ps, s => by
    obtain ⟨m, hm⟩ := foldl_writePiece_extends ps (writePiece s x)
    refine ⟨?_, ?_⟩
    · exact (if x.2 then [.dual x.1, .cat s.2 s.1.length] else [.cat s.2 x.1]) ++ m
    · rw [List.foldl_cons, hm]
      unfold writePiece
      split_ifs <;> simp

/-- **Every piece node reads the string of its piece.** -/
theorem pieceNodesFrom_word {ws₀ : WordProgram} :
    ∀ (ps : List (ℕ × Bool)) (s : WordProgram × ℕ), (∀ x ∈ ps, x.1 < ws₀.length) →
      (∃ more, s.1 = ws₀ ++ more) →
      ∀ y ∈ (pieceNodesFrom s.1.length ps).zip ps,
        y.1 < (ps.foldl writePiece s).1.length ∧ (ps.foldl writePiece s).1.word y.1 = pieceWord ws₀ y.2
  | [], _, _, _, y, hy => by simp [pieceNodesFrom] at hy
  | x :: ps, s, hps, ⟨more, hm⟩, y, hy => by
    have hx : x.1 < ws₀.length := hps x List.mem_cons_self
    have hlen : (writePiece s x).1.length = s.1.length + (if x.2 then 2 else 1) := by
      unfold writePiece; split_ifs <;> simp
    obtain ⟨m', hm'⟩ := foldl_writePiece_extends ps (writePiece s x)
    have hnext : ∃ more', (writePiece s x).1 = ws₀ ++ more' := by
      unfold writePiece
      split_ifs
      · exact ⟨more ++ [.dual x.1, .cat s.2 s.1.length], by rw [hm]; simp⟩
      · exact ⟨more ++ [.cat s.2 x.1], by rw [hm]; simp⟩
    have hrest := pieceNodesFrom_word ps (writePiece s x) (fun z hz => hps z (List.mem_cons_of_mem _ hz)) hnext
    rw [List.foldl_cons]
    unfold pieceNodesFrom at hy
    split_ifs at hy with h2
    · rcases List.mem_cons.mp hy with rfl | hy
      · have hlt : s.1.length < (writePiece s x).1.length := by rw [hlen]; simp [h2]
        refine ⟨by rw [hm', List.length_append]; omega, ?_⟩
        rw [hm', WordProgram.word_append _ _ hlt]
        unfold writePiece
        simp only [h2, ite_true]
        rw [show s.1 ++ [WordNode.dual x.1, WordNode.cat s.2 s.1.length] =
          (s.1 ++ [WordNode.dual x.1]) ++ [WordNode.cat s.2 s.1.length] by simp,
          WordProgram.word_append _ _ (by simp), word_snoc]
        simp [WordNode.read, pieceWord, crossWord, h2, hm, WordProgram.word_append ws₀ more hx]
      · have e : s.1.length + 2 = (writePiece s x).1.length := by rw [hlen]; simp [h2]
        rw [e] at hy
        exact hrest y hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · have hlt : x.1 < (writePiece s x).1.length := by rw [hlen, hm]; simp; omega
        refine ⟨by rw [hm', List.length_append]; omega, ?_⟩
        rw [hm', WordProgram.word_append _ _ hlt]
        have : (writePiece s x).1 = ws₀ ++ (more ++ [.cat s.2 x.1]) := by
          unfold writePiece; simp [h2, hm]
        rw [this, WordProgram.word_append _ _ hx]
        simp [pieceWord, crossWord, h2]
      · have e : s.1.length + 1 = (writePiece s x).1.length := by rw [hlen]; simp [h2]
        rw [e] at hy
        exact hrest y hy

/-- **The piece nodes of `writePieces` read the strings of the pieces.** -/
theorem pieceNodes_word {ws : WordProgram} (hB : Backward ws) (ps : List (ℕ × Bool))
    (hps : ∀ x ∈ ps, x.1 < ws.length) :
    ∀ y ∈ (pieceNodes ws ps).zip ps,
      y.1 < (writePieces ws ps).1.length ∧ (writePieces ws ps).1.word y.1 = pieceWord ws y.2 := by
  match ps with
  | [] => simp [pieceNodes]
  | x :: ps =>
    intro y hy
    obtain ⟨f₁, -, f₃, f₄, -⟩ := firstPiece_spec hB x (hps x List.mem_cons_self)
    simp only [pieceNodes, List.zip_cons_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · obtain ⟨m, hm⟩ := foldl_writePiece_extends ps (firstPiece ws x)
      show _ < (ps.foldl writePiece (firstPiece ws x)).1.length ∧
        (ps.foldl writePiece (firstPiece ws x)).1.word _ = _
      rw [hm, WordProgram.word_append _ _ f₃, List.length_append]
      exact ⟨by omega, f₄⟩
    · exact pieceNodesFrom_word ps (firstPiece ws x) (fun z hz => hps z (List.mem_cons_of_mem _ hz)) f₁ y hy

end SymPlGH.Paper.Section14Record
