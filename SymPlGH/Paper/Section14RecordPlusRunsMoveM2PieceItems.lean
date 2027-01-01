module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2PieceOccs
public import SymPlGH.Paper.Section14RecordPlusRuns
public import SymPlGH.Paper.Section14RecordStepInterface
public import SymPlGH.Paper.Section14RecordMoveM2Op
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivLens

/-!
# The pieces of a tree are the ports of its items (Lemma 14.8, Lemma 14.40, the moved items)

The pieces of the contour of a tree (`RTree.pieces`) are the nodes of its items in contour order (`RTree.ritems`),
each read forwards or as its dual as the side of the item reads it: the near side of a crossing against its passage,
the far side with it, a readout leaf forwards (`RTree.pieces_ritems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **The orientation in which an item reads its node**, from the passages `inv` of the crossings by key. -/
def sideDualOf (inv : ℕ → Bool) (it : RItem) : Bool :=
  match it.side with
  | some false => !inv it.key
  | some true => inv it.key
  | none => false

mutual
/-- **The pieces of a tree are the nodes of its items, read as their sides read them.** -/
theorem RTree.pieces_ritems (inv : ℕ → Bool) : ∀ t : RTree, (∀ kb ∈ t.crossingsKI, inv kb.1 = kb.2) →
    t.pieces = t.ritems.map fun it => (it.node, sideDualOf inv it)
  | .equality cs, h => by
    simpa [RTree.pieces, RTree.ritems] using RForest.pieces_ritems inv cs (by simpa [RTree.crossingsKI] using h)
  | .crossing key p b c, h => by
    have hk : inv key = b := h (key, b) (by simp [RTree.crossingsKI])
    have hc := RTree.pieces_ritems inv c fun kb hkb => h kb (by simp [RTree.crossingsKI, hkb])
    simp [RTree.pieces, RTree.ritems, hc, sideDualOf, hk]
  | .readout key k p e, _ => by simp [RTree.pieces, RTree.ritems, sideDualOf]
  | .corner _, _ => by simp [RTree.pieces, RTree.ritems]

theorem RForest.pieces_ritems (inv : ℕ → Bool) : ∀ cs : RForest, (∀ kb ∈ cs.crossingsKI, inv kb.1 = kb.2) →
    cs.pieces = cs.ritems.map fun it => (it.node, sideDualOf inv it)
  | .nil, _ => by simp [RForest.pieces, RForest.ritems]
  | .cons t rest, h => by
    have h1 := RTree.pieces_ritems inv t fun kb hkb => h kb (by simp [RForest.crossingsKI, hkb])
    have h2 := RForest.pieces_ritems inv rest fun kb hkb => h kb (by simp [RForest.crossingsKI, hkb])
    simp [RForest.pieces, RForest.ritems, h1, h2]
end

/-- **The pieces of an interval are the nodes of its items, read as their sides read them.** -/
theorem intervalPieces_items (inv : ℕ → Bool) (fs : List (Bool × RTree))
    (h : ∀ g ∈ fs, ∀ kb ∈ g.2.crossingsKI, inv kb.1 = kb.2) :
    intervalPieces fs = (intervalItems fs).map fun it => (it.node, sideDualOf inv it) := by
  simp only [intervalPieces, intervalItems, List.map_flatMap]
  exact List.flatMap_congr fun g hg => RTree.pieces_ritems inv g.2 (h g hg)

/-! ## The node of each piece -/

/-- **The node of a piece read forwards is its node, that of a piece read reversed is a dual written for it.** -/
theorem pieceNodesFrom_kinds : ∀ (ps : List (ℕ × Bool)) (s : WordProgram × ℕ),
    ∀ y ∈ (pieceNodesFrom s.1.length ps).zip ps,
      (y.2.2 = false ∧ y.1 = y.2.1) ∨
      (y.2.2 = true ∧ s.1.length ≤ y.1 ∧ (ps.foldl writePiece s).1.getD y.1 .empty = .dual y.2.1)
  | [], _, y, hy => by simp [pieceNodesFrom] at hy
  | x :: ps, s, y, hy => by
    obtain ⟨m', hm'⟩ := foldl_writePiece_extends ps (writePiece s x)
    have hlen : (writePiece s x).1.length = s.1.length + (if x.2 then 2 else 1) := by
      unfold writePiece; split_ifs <;> simp
    have hrest := pieceNodesFrom_kinds ps (writePiece s x)
    rw [List.foldl_cons]
    unfold pieceNodesFrom at hy
    split_ifs at hy with h2
    · rcases List.mem_cons.mp hy with rfl | hy
      · refine .inr ⟨h2, le_rfl, ?_⟩
        rw [hm', getD_of_ext (ws := (writePiece s x).1 ++ m') rfl (by rw [hlen]; simp [h2])]
        unfold writePiece; simp [h2]
      · have e : s.1.length + 2 = (writePiece s x).1.length := by rw [hlen]; simp [h2]
        rw [e] at hy
        rcases hrest y hy with h | ⟨h1, h3, h4⟩
        · exact .inl h
        · exact .inr ⟨h1, by rw [hlen] at h3; omega, h4⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact .inl ⟨by simpa using h2, rfl⟩
      · have e : s.1.length + 1 = (writePiece s x).1.length := by rw [hlen]; simp [h2]
        rw [e] at hy
        rcases hrest y hy with h | ⟨h1, h3, h4⟩
        · exact .inl h
        · exact .inr ⟨h1, by rw [hlen] at h3; omega, h4⟩

/-- **The node of each piece written by `writePieces`.** -/
theorem pieceNodes_kinds (ws₀ : WordProgram) (ps : List (ℕ × Bool)) :
    ∀ y ∈ (pieceNodes ws₀ ps).zip ps, (y.2.2 = false ∧ y.1 = y.2.1) ∨
      (y.2.2 = true ∧ ws₀.length ≤ y.1 ∧ (writePieces ws₀ ps).1.getD y.1 .empty = .dual y.2.1) := by
  match ps with
  | [] => simp [pieceNodes]
  | x :: ps =>
    intro y hy
    simp only [pieceNodes, List.zip_cons_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · cases hx : x.2 with
      | false => exact .inl ⟨rfl, by simp [firstPiece, hx]⟩
      | true =>
        refine .inr ⟨rfl, by simp [firstPiece, hx], ?_⟩
        obtain ⟨m, hm⟩ := foldl_writePiece_extends ps (firstPiece ws₀ x)
        show (ps.foldl writePiece (firstPiece ws₀ x)).1.getD _ _ = _
        rw [hm, getD_of_ext (ws := (firstPiece ws₀ x).1 ++ m) rfl (by simp [firstPiece, hx])]
        simp [firstPiece, hx]
    · rcases pieceNodesFrom_kinds ps (firstPiece ws₀ x) y hy with h | ⟨h1, h3, h4⟩
      · exact .inl h
      · refine .inr ⟨h1, ?_, h4⟩
        have : ws₀.length ≤ (firstPiece ws₀ x).1.length := by unfold firstPiece; split_ifs <;> simp
        omega

/-! ## The ports of the pieces -/

section Ports

variable {P : PlusData} {Cat : PlusCatalogue P} (hF : Cat.FlatCat) {ws ws₀ : WordProgram} (hB : Backward ws)
  {ps : List (ℕ × Bool)} (hext : ∃ more, ws = (writePieces ws₀ ps).1 ++ more) (hlt : ∀ x ∈ ps, x.1 < ws₀.length)
  (hB₀ : Backward ws₀)
include hF hB hext hlt hB₀

/-- **The port of the node of a piece holds the occurrences of the old nodes in the piece, read as it is read**, and
as many letters. -/
theorem piecePort_old {y : ℕ × (ℕ × Bool)} (hy : y ∈ (pieceNodes ws₀ ps).zip ps) {q : ℕ} (hq : q < ws₀.length) :
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws y.1, false) =
      portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws y.2.1, y.2.2) ∧
    Cat.plen ws (Cat.flatAddr ws y.1, false) = Cat.plen ws (Cat.flatAddr ws y.2.1, y.2.2) := by
  obtain ⟨more, hm⟩ := hext
  obtain ⟨m₀, hm₀⟩ := writePieces_grow ws₀ ps
  have hx : y.2.1 < ws₀.length := hlt y.2 (List.of_mem_zip hy).2
  obtain ⟨hyl, hyw⟩ := pieceNodes_word hB₀ ps hlt y hy
  have hlw : (writePieces ws₀ ps).1.length ≤ ws.length := by rw [hm]; simp
  have hxl : y.2.1 < ws.length := by rw [hm, hm₀]; simp; omega
  have hyl' : y.1 < ws.length := by omega
  rcases pieceNodes_kinds ws₀ ps y hy with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [h2, h1]; exact ⟨rfl, rfl⟩
  · have hd : ws.getD y.1 .empty = .dual y.2.1 := by rw [hm, List.getD_append _ _ _ _ hyl]; exact h3
    refine ⟨?_, ?_⟩
    · rw [(hF ws hB y.1 hyl' q (by omega)).2.1 y.2.1 hd, if_neg (by omega), List.nil_append, h1]
    · rw [plen_eq, plen_eq, h1]
      simp only
      rw [Cat.word_flatAddr ws y.1 hyl', Cat.word_flatAddr ws y.2.1 hxl]
      have e1 : ws.word y.1 = (writePieces ws₀ ps).1.word y.1 := by rw [hm]; exact WordProgram.word_append _ _ hyl
      have e2 : ws.word y.2.1 = ws₀.word y.2.1 := by rw [hm, hm₀, List.append_assoc]; exact WordProgram.word_append _ _ hx
      rw [e1, e2, hyw, pieceWord, h1]
      have := length_flatW_crossWord (Cat := Cat) ws₀ y.2.1 true
      simpa [PlusCatalogue.flatW] using this

end Ports

end SymPlGH.Paper.Section14Record
