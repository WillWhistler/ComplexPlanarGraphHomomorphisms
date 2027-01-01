module

public import SymPlGH.Paper.Section14RecordProgramOpsM2Tokens

/-!
# The numbers written by the contraction with its cups (proof of Lemma 14.23)

From a record whose tokens are at most `Y`, the contraction with its cups (`m2Core`) writes: ranks below old numbers;
keys below `2 Y + 2` for the re-rooted trees and the new crossing; the merged tree in normal form and the steps of
its normal form within the bounds of the fold (`norm_bounds`); nodes of the program below the old length and the
pieces; cups at letters below a bound `Pb` of the letter of the moved interval and the strings of the pieces
(`m2Core_allLe`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Items and trees -/

theorem key_mem_code (it : RItem) : it.key ∈ it.code := by
  rcases it with ⟨k, _ | b, n⟩ <;> simp [RItem.code, pairCode, natCode, optCode, boolCode]

theorem node_mem_code (it : RItem) : it.node ∈ it.code := by
  rcases it with ⟨k, _ | b, n⟩ <;> simp [RItem.code, pairCode, natCode, optCode, boolCode]

theorem ritem_allLe {X : ℕ} (hX : 1 ≤ X) (it : RItem) (h1 : it.key ≤ X) (h2 : it.node ≤ X) : AllLe X it.code := by
  intro y hy
  rcases it with ⟨k, _ | b, n⟩ <;> simp only at h1 h2 <;>
    simp [RItem.code, pairCode, natCode, optCode, boolCode] at hy <;> rcases hy with h | h | h | h <;>
    (try cases b) <;> simp_all <;> omega

theorem ritem_of_allLe {X : ℕ} {it : RItem} (h : AllLe X it.code) : it.key ≤ X ∧ it.node ≤ X :=
  ⟨h _ (key_mem_code it), h _ (node_mem_code it)⟩

mutual
theorem ritems_payload {P : ℕ} : ∀ t : RTree, t.Payload P → ∀ it ∈ t.ritems, it.key ≤ P ∧ it.node ≤ P
  | .equality cs, h => ritems_forest_payload cs h
  | .crossing key p _ c, h => by
      intro it hit
      simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | hit | rfl
      · exact ⟨h.1, h.2.1⟩
      · exact ritems_payload c h.2.2 it hit
      · exact ⟨h.1, h.2.1⟩
  | .readout key _ p _, h => by
      intro it hit
      simp only [RTree.ritems, List.mem_singleton] at hit
      subst hit; exact ⟨h.1, h.2.2.1⟩
  | .corner _, _ => by simp [RTree.ritems]

theorem ritems_forest_payload {P : ℕ} : ∀ cs : RForest, cs.Payload P → ∀ it ∈ cs.ritems, it.key ≤ P ∧ it.node ≤ P
  | .nil, _ => by simp [RForest.ritems]
  | .cons t rest, h => by
      intro it hit
      simp only [RForest.ritems, List.mem_append] at hit
      rcases hit with hit | hit
      · exact ritems_payload t h.1 it hit
      · exact ritems_forest_payload rest h.2 it hit
end

mutual
theorem pieces_payload {P : ℕ} : ∀ t : RTree, t.Payload P → ∀ x ∈ t.pieces, x.1 ≤ P
  | .equality cs, h => pieces_forest_payload cs h
  | .crossing key p _ c, h => by
      intro x hx
      simp only [RTree.pieces, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact h.2.1
      · exact pieces_payload c h.2.2 x hx
      · exact h.2.1
  | .readout key _ p _, h => by
      intro x hx
      simp only [RTree.pieces, List.mem_singleton] at hx
      subst hx; exact h.2.2.1
  | .corner _, _ => by simp [RTree.pieces]

theorem pieces_forest_payload {P : ℕ} : ∀ cs : RForest, cs.Payload P → ∀ x ∈ cs.pieces, x.1 ≤ P
  | .nil, _ => by simp [RForest.pieces]
  | .cons t rest, h => by
      intro x hx
      simp only [RForest.pieces, List.mem_append] at hx
      rcases hx with hx | hx
      · exact pieces_payload t h.1 x hx
      · exact pieces_forest_payload rest h.2 x hx
end

/-! ## The steps of a normal form on items -/

theorem fuse_mem (x : NormStep) (l : List RItem) :
    ∀ it ∈ x.fuse l, it ∈ l ∨ (it.key ∈ x.fields.2 ∧ it.node ∈ x.fields.2) := by
  intro it hit
  cases x with
  | merge key k₁ k₂ n₁ n₂ P =>
      simp only [NormStep.fuse, List.mem_filterMap] at hit
      obtain ⟨a, ha, he⟩ := hit
      by_cases h1 : a.key = k₁ ∧ a.side.isSome
      · rw [if_pos h1, Option.some.injEq] at he; subst he; right; simp [NormStep.fields]
      · rw [if_neg h1] at he
        by_cases h2 : a.key = k₂ ∧ a.side.isSome
        · rw [if_pos h2] at he; exact absurd he (by simp)
        · rw [if_neg h2, Option.some.injEq] at he; subst he; exact Or.inl ha
  | absorb key kc kr n m P =>
      simp only [NormStep.fuse, List.mem_filterMap] at hit
      obtain ⟨a, ha, he⟩ := hit
      by_cases h1 : a.key = kc ∧ a.side = some false
      · rw [if_pos h1, Option.some.injEq] at he; subst he; right; simp [NormStep.fields]
      · rw [if_neg h1] at he
        by_cases h2 : (a.key = kc ∧ a.side = some true) ∨ (a.key = kr ∧ a.side = none)
        · rw [if_pos h2] at he; exact absurd he (by simp)
        · rw [if_neg h2, Option.some.injEq] at he; subst he; exact Or.inl ha
  | stub key p inv =>
      simp only [NormStep.fuse, List.mem_filter] at hit
      exact Or.inl hit.1

theorem fuseSteps_mem : ∀ (steps : List NormStep) (l : List RItem),
    ∀ it ∈ fuseSteps steps l, it ∈ l ∨ ∃ x ∈ steps, it.key ∈ x.fields.2 ∧ it.node ∈ x.fields.2
  | [], l => fun it h => Or.inl h
  | x :: xs, l => by
      intro it hit
      rcases fuseSteps_mem xs (x.fuse l) it hit with h | ⟨y, hy, h⟩
      · rcases fuse_mem x l it h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨x, List.mem_cons_self, h⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem length_fuseSteps_le : ∀ (steps : List NormStep) (l : List RItem), (fuseSteps steps l).length ≤ l.length
  | [], _ => le_rfl
  | x :: xs, l => by
      have h1 := length_fuseSteps_le xs (x.fuse l)
      have h2 : (x.fuse l).length ≤ l.length := by
        cases x with
        | merge => exact List.length_filterMap_le _ _
        | absorb => exact List.length_filterMap_le _ _
        | stub => exact List.length_filter_le _ _
      exact h1.trans h2

theorem m2Entry_mem (old : ℕ → List RItem) (Lb rc ra na nc : ℕ) (moved : List RItem) (K₀ Y i : ℕ) :
    ∀ it ∈ m2Entry old Lb rc ra na nc moved K₀ Y i, it ∈ old i ∨ it ∈ old Lb ∨ it ∈ old rc ∨ it ∈ moved ∨
      (it.key = K₀ ∧ it.node = Y) := by
  intro it hit
  set base := (if i = Lb then old Lb ++ [⟨K₀, some true, Y⟩] ++ (old rc).drop nc else old i) with hb
  have hbase : ∀ it ∈ base, it ∈ old i ∨ it ∈ old Lb ∨ it ∈ old rc ∨ (it.key = K₀ ∧ it.node = Y) := by
    intro it hit
    rw [hb] at hit
    split_ifs at hit
    · simp only [List.mem_append, List.mem_singleton] at hit
      rcases hit with (h | rfl) | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl (List.mem_of_mem_drop h)))
    · exact Or.inl hit
  have e : m2Entry old Lb rc ra na nc moved K₀ Y i =
      if i = ra then base.take na ++ moved ++ [⟨K₀, some false, Y⟩] ++ base.drop na else base := rfl
  rw [e] at hit
  split_ifs at hit
  · simp only [List.mem_append, List.mem_singleton] at hit
    rcases hit with ((h | h) | rfl) | h
    · rcases hbase it (List.mem_of_mem_take h) with h | h | h | h <;> simp_all
    · simp_all
    · simp
    · rcases hbase it (List.mem_of_mem_drop h) with h | h | h | h <;> simp_all
  · rcases hbase it hit with h | h | h | h <;> simp_all

theorem length_m2Entry_le (old : ℕ → List RItem) (Lb rc ra na nc : ℕ) (moved : List RItem) (K₀ Y i : ℕ) :
    (m2Entry old Lb rc ra na nc moved K₀ Y i).length ≤ (old i).length + (old Lb).length + (old rc).length +
      moved.length + 2 := by
  unfold m2Entry
  split_ifs <;> simp_all <;> omega

/-! ## The program written for the pieces -/

theorem foldl_writePiece_nums {P : ℕ} : ∀ (ps : List (ℕ × Bool)) (w : WordProgram) (y Q : ℕ),
    (∀ x ∈ ps, x.1 ≤ P) → P + w.length + 2 * ps.length + 3 ≤ Q → y ≤ Q → (∀ n ∈ w, AllLe Q (wordNodeCode n)) →
    (∀ n ∈ (ps.foldl writePiece (w, y)).1, AllLe Q (wordNodeCode n)) ∧ (ps.foldl writePiece (w, y)).2 ≤ Q ∧
      (ps.foldl writePiece (w, y)).1.length ≤ w.length + 2 * ps.length
  | [], w, y, Q, _, _, hy, hw => by simp only [List.foldl_nil]; exact ⟨hw, hy, by simp⟩
  | x :: ps, w, y, Q, hps, hQ, hy, hw => by
      have hx := hps x List.mem_cons_self
      rw [List.foldl_cons]
      by_cases hd : x.2 = true
      · rw [show writePiece (w, y) x = (w ++ [.dual x.1, .cat y w.length], w.length + 1) by simp [writePiece, hd]]
        obtain ⟨a, b, c⟩ := foldl_writePiece_nums ps (w ++ [.dual x.1, .cat y w.length]) (w.length + 1) Q
          (fun z hz => hps z (List.mem_cons_of_mem _ hz))
          (by simp only [List.length_append, List.length_cons, List.length_nil] at hQ ⊢; omega)
          (by simp only [List.length_cons] at hQ; omega) (by
            intro n hn
            simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hn
            rcases hn with hn | rfl | rfl
            · exact hw n hn
            · intro z hz; simp [wordNodeCode, wordNodeFields, pairCode, natCode] at hz; simp at hQ; omega
            · intro z hz; simp [wordNodeCode, wordNodeFields, pairCode, natCode] at hz; simp at hQ; omega)
        exact ⟨a, b, by simp only [List.length_append, List.length_cons, List.length_nil] at c ⊢; omega⟩
      · rw [show writePiece (w, y) x = (w ++ [.cat y x.1], w.length) by simp [writePiece, hd]]
        obtain ⟨a, b, c⟩ := foldl_writePiece_nums ps (w ++ [.cat y x.1]) w.length Q
          (fun z hz => hps z (List.mem_cons_of_mem _ hz))
          (by simp only [List.length_append, List.length_cons, List.length_nil] at hQ ⊢; omega)
          (by simp only [List.length_cons] at hQ; omega) (by
            intro n hn
            simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hn
            rcases hn with hn | rfl
            · exact hw n hn
            · intro z hz; simp [wordNodeCode, wordNodeFields, pairCode, natCode] at hz; simp at hQ; omega)
        exact ⟨a, b, by simp only [List.length_append, List.length_cons, List.length_nil] at c ⊢; omega⟩

/-- **The string of the pieces writes nodes below the pieces and the length.** -/
theorem m2Write_nums {P Q : ℕ} (ws : WordProgram) (ps : List (ℕ × Bool)) (hps : ∀ x ∈ ps, x.1 ≤ P)
    (hQ : P + ws.length + 2 * ps.length + 4 ≤ Q) (hw : ∀ n ∈ ws, AllLe Q (wordNodeCode n)) :
    (∀ n ∈ (m2Write ws ps).1, AllLe Q (wordNodeCode n)) ∧ (m2Write ws ps).2 ≤ Q ∧
      (m2Write ws ps).1.length ≤ ws.length + 2 * ps.length := by
  unfold m2Write
  split_ifs with hp
  · exact ⟨hw, by omega, by simp⟩
  · obtain ⟨x, ps', rfl⟩ := List.exists_cons_of_ne_nil hp
    have hx := hps x List.mem_cons_self
    simp only [writePieces, firstPiece]
    split_ifs with hd
    · obtain ⟨a, b, c⟩ := foldl_writePiece_nums ps' (ws ++ [.dual x.1]) ws.length Q
        (fun z hz => hps z (List.mem_cons_of_mem _ hz)) (by simp at hQ ⊢; omega) (by omega) (by
          intro n hn
          simp only [List.mem_append, List.mem_singleton] at hn
          rcases hn with hn | rfl
          · exact hw n hn
          · intro z hz; simp [wordNodeCode, wordNodeFields, pairCode, natCode] at hz; omega)
      exact ⟨a, b, by simp only [List.length_append, List.length_cons, List.length_nil] at c ⊢; omega⟩
    · obtain ⟨a, b, c⟩ := foldl_writePiece_nums ps' ws x.1 Q (fun z hz => hps z (List.mem_cons_of_mem _ hz))
        (by simp at hQ ⊢; omega) (by omega) hw
      exact ⟨a, b, by simp only [List.length_append, List.length_cons, List.length_nil] at c ⊢; omega⟩

theorem pieceNodesFrom_le {P : ℕ} : ∀ (n : ℕ) (ps : List (ℕ × Bool)), (∀ x ∈ ps, x.1 ≤ P) →
    ∀ v ∈ pieceNodesFrom n ps, v ≤ P + n + 2 * ps.length
  | _, [], _ => by simp [pieceNodesFrom]
  | n, x :: ps, hps => by
      intro v hv
      have hx := hps x List.mem_cons_self
      unfold pieceNodesFrom at hv
      split_ifs at hv
      · simp only [List.mem_cons] at hv
        rcases hv with rfl | hv
        · simp; omega
        · have := pieceNodesFrom_le (n + 2) ps (fun z hz => hps z (List.mem_cons_of_mem _ hz)) v hv
          simp; omega
      · simp only [List.mem_cons] at hv
        rcases hv with rfl | hv
        · simp; omega
        · have := pieceNodesFrom_le (n + 1) ps (fun z hz => hps z (List.mem_cons_of_mem _ hz)) v hv
          simp; omega

theorem pieceNodes_le {P : ℕ} (ws : WordProgram) (ps : List (ℕ × Bool)) (hps : ∀ x ∈ ps, x.1 ≤ P) :
    ∀ v ∈ pieceNodes ws ps, v ≤ P + ws.length + 2 * ps.length + 1 := by
  intro v hv
  cases ps with
  | nil => simp [pieceNodes] at hv
  | cons x ps =>
      have hx := hps x List.mem_cons_self
      simp only [pieceNodes, List.mem_cons] at hv
      rcases hv with rfl | hv
      · unfold firstPiece; split_ifs <;> simp <;> omega
      · have := pieceNodesFrom_le _ ps (fun z hz => hps z (List.mem_cons_of_mem _ hz)) v hv
        have : (firstPiece ws x).1.length ≤ ws.length + 1 := by unfold firstPiece; split_ifs <;> simp
        simp; omega

end SymPlGH.Paper.Section14Record
