module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvParts

/-!
# The program after the pass of a deleted corner (proof of Theorem 14.10, `Clearing`, on records)

The pass writes the string `Y` of the pieces of the moved stretch (`writePieces`), and then, for a crossing directly
above the corner leaf with the node `p`, one more node: `p Y` for the inverse passage, `Y^∨ p` (after the dual of
`Y`) otherwise (`passCrossing`). The program after the pass extends the old one, refers backwards, has no empty
string, and its strings are words of the listed letters when the old ones are (`ProgOn`); the node of the crossing
reads `|p| + |Y|` letters (`passWs_facts`). The nodes of the pieces read the strings of the pieces
(`passPn_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Programs on the listed letters -/

/-- **Every string of a program is a word of the listed letters.** -/
def ProgOn (letters : List ℕ) (ws : WordProgram) : Prop := ∀ p < ws.length, MagicBlocks.OnWord letters (ws.word p)

theorem onWord_dualWord {letters : List ℕ} {Y : Word} (hY : MagicBlocks.OnWord letters Y) :
    MagicBlocks.OnWord letters (WordNode.dualWord Y) := by
  intro x hx
  simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact hY y hy

theorem ProgOn.snoc_cat {letters : List ℕ} {ws : WordProgram} (h : ProgOn letters ws) {x y : ℕ}
    (hx : x < ws.length) (hy : y < ws.length) : ProgOn letters (ws ++ [.cat x y]) := by
  intro p hp
  simp only [List.length_append, List.length_singleton] at hp
  rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
  · rw [WordProgram.word_append _ _ hp]; exact h p hp
  · rw [word_snoc_read]
    intro a ha
    simp only [WordNode.read, List.mem_append] at ha
    rcases ha with ha | ha
    · exact h x hx a ha
    · exact h y hy a ha

theorem ProgOn.snoc_dual {letters : List ℕ} {ws : WordProgram} (h : ProgOn letters ws) {x : ℕ}
    (hx : x < ws.length) : ProgOn letters (ws ++ [.dual x]) := by
  intro p hp
  simp only [List.length_append, List.length_singleton] at hp
  rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
  · rw [WordProgram.word_append _ _ hp]; exact h p hp
  · rw [word_snoc_read]
    exact onWord_dualWord (h x hx)

theorem ProgOn.foldlPieces {letters : List ℕ} : ∀ (ps : List (ℕ × Bool)) (s : WordProgram × ℕ),
    ProgOn letters s.1 → s.2 < s.1.length → (∀ x ∈ ps, x.1 < s.1.length) → ProgOn letters (ps.foldl writePiece s).1
  | [], _, h, _, _ => h
  | x :: ps, s, h, hs, hps => by
    have hx := hps x List.mem_cons_self
    rw [List.foldl_cons]
    have hlen : s.1.length < (writePiece s x).1.length := by unfold writePiece; split <;> simp
    apply ProgOn.foldlPieces ps
    · unfold writePiece
      split
      · have h1 := h.snoc_dual hx
        have h2 := h1.snoc_cat (x := s.2) (y := s.1.length) (by simp; omega) (by simp)
        simpa using h2
      · exact h.snoc_cat hs hx
    · unfold writePiece; split <;> simp
    · intro y hy
      have := hps y (List.mem_cons_of_mem _ hy)
      omega

theorem ProgOn.ofPieces {letters : List ℕ} {ws : WordProgram} (h : ProgOn letters ws) (ps : List (ℕ × Bool))
    (hne : ps ≠ []) (hps : ∀ x ∈ ps, x.1 < ws.length) : ProgOn letters (writePieces ws ps).1 := by
  match ps, hne with
  | x :: ps, _ =>
    have hx := hps x List.mem_cons_self
    have h₁ : ProgOn letters (firstPiece ws x).1 := by
      unfold firstPiece; split
      · exact h.snoc_dual hx
      · exact h
    have h₂ : (firstPiece ws x).2 < (firstPiece ws x).1.length := by unfold firstPiece; split <;> simp [hx]
    have hl : ws.length ≤ (firstPiece ws x).1.length := by unfold firstPiece; split <;> simp
    exact ProgOn.foldlPieces ps _ h₁ h₂ fun y hy => by have := hps y (List.mem_cons_of_mem _ hy); omega

/-! ## The crossing of the pass -/

/-- The letters of the old node of a crossing directly above the corner leaf (none without one). -/
def foundLetters (ws : WordProgram) : Option (ℕ × ℕ × Bool) → ℕ
  | none => 0
  | some (_, p, _) => (ws.word p).length

/-- The nodes that the crossing of the pass writes after the string of the pieces. -/
def foundNodes : Option (ℕ × ℕ × Bool) → ℕ
  | none => 0
  | some (_, _, true) => 1
  | some (_, _, false) => 2

/-- **The crossing of the pass**: its program extends the given one by `foundNodes` nodes, none empty, refers
backwards, has its strings on the listed letters when the given one does; its node reads the old node and the
string `Y`; it is new exactly when there is no crossing above the corner leaf, and keeps the key of the one there is. -/
theorem passCrossing_facts {ws : WordProgram} {Y K' : ℕ} {found : Option (ℕ × ℕ × Bool)} (hB : Backward ws)
    (hY : Y < ws.length) (hp : ∀ κ p inv, found = some (κ, p, inv) → p < ws.length) :
    (∃ more, (passCrossing ws Y K' found).1 = ws ++ more ∧ NoEmpty more ∧ more.length = foundNodes found) ∧
      Backward (passCrossing ws Y K' found).1 ∧
      (passCrossing ws Y K' found).2.2.1 < (passCrossing ws Y K' found).1.length ∧
      (∀ letters, ProgOn letters ws → ProgOn letters (passCrossing ws Y K' found).1) ∧
      ((passCrossing ws Y K' found).1.word (passCrossing ws Y K' found).2.2.1).length =
        foundLetters ws found + (ws.word Y).length ∧
      (passCrossing ws Y K' found).2.2.2 = found.isNone ∧
      (∀ κ p inv, found = some (κ, p, inv) → (passCrossing ws Y K' found).2.1 = κ) ∧
      (found = none → (passCrossing ws Y K' found).2.1 = K') := by
  rcases found with _ | ⟨κ, p, _ | _⟩
  · refine ⟨⟨[], by simp [passCrossing], fun n hn => by simp at hn, rfl⟩, hB, hY, fun _ h => h, ?_, rfl,
      fun _ _ _ h => (by cases h), fun _ => rfl⟩
    simp [passCrossing, foundLetters]
  · have hpl := hp κ p false rfl
    refine ⟨⟨[.dual Y, .cat ws.length p], rfl, fun n hn => by simp at hn; rcases hn with rfl | rfl <;> simp, rfl⟩,
      ?_, by simp [passCrossing], fun letters h => ?_, ?_, rfl, fun _ _ _ h => (by cases h; rfl), fun h => (by cases h)⟩
    · have h₁ := backward_snoc_dual hB hY
      have h₂ := backward_snoc_cat h₁ (x := ws.length) (y := p) (by simp) (by simp; omega)
      simpa [passCrossing] using h₂
    · have h₁ := h.snoc_dual hY
      have h₂ := h₁.snoc_cat (x := ws.length) (y := p) (by simp) (by simp; omega)
      simpa [passCrossing] using h₂
    · simp only [passCrossing, foundLetters]
      rw [word_snoc_two]
      simp [WordNode.read, show p ≠ ws.length by omega, WordNode.dualWord]
      try omega
  · have hpl := hp κ p true rfl
    refine ⟨⟨[.cat p Y], rfl, fun n hn => by simp at hn; rcases hn with rfl; simp, rfl⟩,
      ?_, by simp [passCrossing], fun letters h => ?_, ?_, rfl, fun _ _ _ h => (by cases h; rfl), fun h => (by cases h)⟩
    · simpa [passCrossing] using backward_snoc_cat hB hpl hY
    · simpa [passCrossing] using h.snoc_cat hpl hY
    · simp only [passCrossing, foundLetters]
      rw [word_snoc_read]
      simp [WordNode.read]

/-! ## The crossing directly above a corner leaf -/

mutual
/-- **A crossing directly above a corner leaf is a crossing of the tree**, on a node of the program. -/
theorem RTree.cornerCrossing_spec (cn : ℕ) : ∀ (t : RTree) {κ p : ℕ} {inv : Bool},
    t.cornerCrossing cn = some (κ, p, inv) → κ ∈ t.crossingKeys ∧ ∀ b, t.NodesBelow b → p < b
  | .equality cs, _, _, _, h => RForest.cornerCrossing_spec cn cs h
  | .crossing key q i c, κ, p, inv, h => by
    simp only [RTree.cornerCrossing] at h
    split at h
    · cases h; exact ⟨by simp [RTree.crossingKeys], fun b hb => hb.1⟩
    · obtain ⟨h1, h2⟩ := RTree.cornerCrossing_spec cn c h
      exact ⟨by simp [RTree.crossingKeys, h1], fun b hb => h2 b hb.2⟩
  | .readout _ _ _ _, _, _, _, h => by simp [RTree.cornerCrossing] at h
  | .corner _, _, _, _, h => by simp [RTree.cornerCrossing] at h

/-- A crossing directly above a corner leaf of a forest is a crossing of the forest. -/
theorem RForest.cornerCrossing_spec (cn : ℕ) : ∀ (cs : RForest) {κ p : ℕ} {inv : Bool},
    cs.cornerCrossing cn = some (κ, p, inv) → κ ∈ cs.crossingKeys ∧ ∀ b, cs.NodesBelow b → p < b
  | .nil, _, _, _, h => by simp [RForest.cornerCrossing] at h
  | .cons t rest, κ, p, inv, h => by
    simp only [RForest.cornerCrossing] at h
    cases ht : t.cornerCrossing cn with
    | none =>
      rw [ht, Option.none_or] at h
      obtain ⟨h1, h2⟩ := RForest.cornerCrossing_spec cn rest h
      exact ⟨by simp [RForest.crossingKeys, h1], fun b hb => h2 b hb.2⟩
    | some x =>
      rw [ht, Option.some_or] at h
      cases h
      obtain ⟨h1, h2⟩ := RTree.cornerCrossing_spec cn t ht
      exact ⟨by simp [RForest.crossingKeys, h1], fun b hb => h2 b hb.1⟩
end

variable {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

/-- **The crossing found above the corner leaf of `k`** lies in a vertex tree, on a node of the program. -/
theorem passFound_spec (hS : StageInv K letters r) {κ p : ℕ} {inv : Bool} (h : r.passFound k = some (κ, p, inv)) :
    ∃ v ∈ r.vertexTrees, v.2.cornerCrossing (r.passCn k) = some (κ, p, inv) ∧ κ ∈ v.2.crossingKeys ∧
      p < r.program.length := by
  obtain ⟨x, hx, hxe⟩ := List.exists_of_findSome?_eq_some h
  simp only [id] at hxe
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  obtain ⟨h1, h2⟩ := RTree.cornerCrossing_spec _ v.2 hxe
  refine ⟨v, hv, hxe, h1, h2 _ (hS.treesBelow _ ?_)⟩
  simp only [Record.trees, List.mem_append, List.mem_map]
  exact Or.inl ⟨v, hv, rfl⟩

theorem passFound_none (h : r.passFound k = none) : ∀ v ∈ r.vertexTrees, v.2.cornerCrossing (r.passCn k) = none := by
  intro v hv
  have := List.findSome?_eq_none_iff.mp h _ (List.mem_map_of_mem hv)
  simpa using this

/-! ## The program after the pass -/

/-- The pieces of the moved stretch lie on the program. -/
theorem passPieces_below (hS : StageInv K letters r) : ∀ x ∈ intervalPieces (r.passFz k), x.1 < r.program.length := by
  intro x hx
  simp only [intervalPieces, List.mem_flatMap] at hx
  obtain ⟨t, ht, hx⟩ := hx
  exact RTree.pieces_below t.2 (hS.treesBelow _ (stretchOf_trees _ t ht)) x hx

/-- **The string of the pieces written**: the program extends the old one, refers backwards, and the node reads the
string of the pieces. -/
theorem passWy_facts (hS : StageInv K letters r) (hs : PassSpot r k) :
    (∃ more, (r.passWy k).1 = r.program ++ more) ∧ Backward (r.passWy k).1 ∧
      (r.passWy k).2 < (r.passWy k).1.length ∧
      (r.passWy k).1.word (r.passWy k).2 = piecesWord r.program (intervalPieces (r.passFz k)) ∧
      (r.passWy k).1.length + 1 = r.program.length + (intervalPieces (r.passFz k)).length +
        dualCount (intervalPieces (r.passFz k)) :=
  writePieces_spec hS.backward _ hs.pieces_ne (passPieces_below hS)

/-- **The program after the pass**: it extends the old one by the string of the pieces and the nodes of the crossing,
none empty, refers backwards, has nonempty strings of the listed letters, and the node of the crossing reads the old
node of the crossing and the string of the pieces. -/
theorem passWs_facts (hS : StageInv K letters r) (hs : PassSpot r k) :
    (∃ more, r.passWs k = r.program ++ more) ∧ Backward (r.passWs k) ∧ r.passNode k < (r.passWs k).length ∧
      (∀ p < (r.passWs k).length, (r.passWs k).word p ≠ []) ∧ ProgOn letters (r.passWs k) ∧
      ((r.passWs k).word (r.passNode k)).length = foundLetters r.program (r.passFound k) +
        (piecesWord r.program (intervalPieces (r.passFz k))).length ∧
      (r.passWs k).length + 1 = r.program.length + (intervalPieces (r.passFz k)).length +
        dualCount (intervalPieces (r.passFz k)) + foundNodes (r.passFound k) ∧
      r.passFresh k = (r.passFound k).isNone ∧
      (∀ κ p inv, r.passFound k = some (κ, p, inv) → r.passKey k = κ) ∧
      (r.passFound k = none → r.passKey k = r.keyBound) := by
  obtain ⟨⟨m₁, hm₁⟩, hB₁, hY, hYw, hl₁⟩ := passWy_facts hS hs
  have hp : ∀ κ p inv, r.passFound k = some (κ, p, inv) → p < (r.passWy k).1.length := by
    intro κ p inv h
    obtain ⟨-, -, -, -, hp⟩ := passFound_spec hS h
    rw [hm₁, List.length_append]; omega
  obtain ⟨⟨m₂, hm₂, hne₂, hl₂⟩, hB₂, hn₂, hon₂, hw₂, hf₂, hk₂, hk₂'⟩ :=
    passCrossing_facts (K' := r.keyBound) hB₁ hY hp
  have hws : r.passWs k = r.program ++ (m₁ ++ m₂) := by
    show (r.passPc k).1 = _
    rw [Record.passPc, hm₂, hm₁, List.append_assoc]
  have hne₀ := noEmpty_of_words_nonempty hS.wordsNonempty
  have hne₁ : NoEmpty (r.passWy k).1 := by
    obtain ⟨more, hmore, hne⟩ := writePieces_noEmpty r.program _ hs.pieces_ne
    rw [show (r.passWy k).1 = (writePieces r.program (intervalPieces (r.passFz k))).1 from rfl, hmore]
    exact hne₀.append hne
  refine ⟨⟨_, hws⟩, hB₂, hn₂, words_nonempty_of_noEmpty hB₂ ?_, hon₂ letters ?_, ?_, ?_, hf₂, hk₂, hk₂'⟩
  · show NoEmpty (passCrossing _ _ _ _).1
    rw [hm₂]; exact hne₁.append hne₂
  · exact ProgOn.ofPieces (fun p hp => hS.programOn p hp) _ hs.pieces_ne (passPieces_below hS)
  · show ((r.passPc k).1.word (r.passPc k).2.2.1).length = _
    rw [Record.passPc, hw₂, hYw]
    congr 1
    cases hf : r.passFound k with
    | none => rfl
    | some x =>
      obtain ⟨κ, p, inv⟩ := x
      obtain ⟨-, -, -, -, hpl⟩ := passFound_spec hS hf
      simp only [foundLetters]
      rw [hm₁, WordProgram.word_append _ _ hpl]
  · show (r.passPc k).1.length + 1 = _
    rw [Record.passPc, hm₂, List.length_append, hl₂]
    omega

/-- **The nodes of the pieces** lie on the program after the pass and read the strings of the pieces. -/
theorem passPn_facts (hS : StageInv K letters r) (hs : PassSpot r k) :
    (r.passPn k).length = (intervalPieces (r.passFz k)).length ∧
      ∀ j (hj : j < (r.passPn k).length), (r.passPn k)[j] < (r.passWs k).length ∧
        ((r.passWs k).word (r.passPn k)[j]).length =
          (r.program.word ((intervalPieces (r.passFz k))[j]'(by rwa [← length_pieceNodes r.program])).1).length := by
  have hz := pieceNodes_word hS.backward _ (passPieces_below (k := k) hS)
  have hlen := length_pieceNodes r.program (intervalPieces (r.passFz k))
  obtain ⟨⟨more, hm⟩, -, -, -, -⟩ := passWs_facts hS hs
  obtain ⟨⟨m₁, hm₁⟩, -, -, -, -⟩ := passWy_facts hS hs
  obtain ⟨⟨m₂, hm₂, -, -⟩, -⟩ := passCrossing_facts (K' := r.keyBound) (found := r.passFound k)
    (passWy_facts hS hs).2.1 (passWy_facts hS hs).2.2.1 (fun κ p inv h => by
      obtain ⟨-, -, -, -, hp⟩ := passFound_spec hS h
      rw [hm₁, List.length_append]; omega)
  refine ⟨hlen, fun j hj => ?_⟩
  have hj' : j < (intervalPieces (r.passFz k)).length := by rw [← hlen]; exact hj
  have hmem : ((r.passPn k)[j], (intervalPieces (r.passFz k))[j]) ∈
      (pieceNodes r.program (intervalPieces (r.passFz k))).zip (intervalPieces (r.passFz k)) := by
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp [hlen]; exact hj', by simp [Record.passPn]⟩
  obtain ⟨h1, h2⟩ := hz _ hmem
  have hws : r.passWs k = (r.passWy k).1 ++ m₂ := by
    show (r.passPc k).1 = _
    rw [Record.passPc, hm₂]
  have h1' : (r.passPn k)[j] < (r.passWy k).1.length := h1
  have h2' : (r.passWy k).1.word (r.passPn k)[j] = pieceWord r.program (intervalPieces (r.passFz k))[j] := h2
  refine ⟨by rw [hws, List.length_append]; exact Nat.lt_add_right _ h1', ?_⟩
  rw [hws, WordProgram.word_append _ _ h1', h2']
  simp only [pieceWord, crossWord]
  split <;> simp [WordNode.dualWord]

end SymPlGH.Paper.Section14Record
