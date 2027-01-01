module

public import SymPlGH.Even.Direct.Replay.ReplayDecoDerived

/-!
# The sorts of the labels of the decorated replay

Lemma 14.34.

The letter nodes of the program of the decorated replay are the letters of the starts, each with the letter of its start
(`letterNodes_realProgram`: the replay writes concatenations, duals and the empty word, the cuts and the wrappers
concatenations), and the letters of the recipe words, each read forward or as its dual (`letterNodes_prog`). Every
letter of an expansion is a letter node read forward or as its dual (`mem_word_letterNode`). A letter of a recipe word
labelled by a start is the letter of that start, read in an orientation, and a letter labelled by a node of a recipe
word is the letter of that node, read in an orientation (the segments of the recipe words are one letter each and carry
their decorated words). So the letters of one label are one letter read in an orientation, the letter of the label
(`labelLetter`, `derivedDeco_letters`), and they have one sort when the sorts are invariant under the dual
(`derivedDeco_sorts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The letter nodes of a program -/

/-- The letter nodes of a program satisfy `S`. -/
def LetterNodes (S : Letter × (ℕ × ℕ) → Prop) (P : DecoProgram) : Prop := ∀ t, DecoNode.letter t ∈ P → S t

variable {S : Letter × (ℕ × ℕ) → Prop}

/-- Pushing a node that is not a letter keeps the letter nodes in `S`. -/
theorem LetterNodes.push {P : DecoProgram} (h : LetterNodes S P) {n : DecoNode} (hn : ∀ t, n ≠ .letter t) :
    LetterNodes S (P.push n).1 := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact h t ht
  · exact absurd (List.mem_singleton.mp ht).symm (hn t)

/-- Writing a piece keeps the letter nodes in `S`. -/
theorem LetterNodes.piece (ps : DecoProgram) (h : LetterNodes S ps) : ∀ (i k : ℕ) (front : Bool),
    LetterNodes S (ps.piece i k front).1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro k front
  rw [DecoProgram.piece]
  have pushEmpty : LetterNodes S (ps.push .empty).1 := h.push fun _ e => DecoNode.noConfusion e
  generalize ps.node i = n
  split_ifs
  · exact h
  · exact h
  · exact pushEmpty
  all_goals
    cases n <;> (try dsimp only) <;> (try split_ifs) <;> first
      | exact h
      | exact pushEmpty
      | exact ih _ (by assumption) _ _
      | exact (ih _ (by assumption) _ _).push fun _ e => DecoNode.noConfusion e

/-- Freezing a piece keeps the letter nodes in `S`. -/
theorem LetterNodes.pieceFrozen {ps : DecoProgram} (h : LetterNodes S ps) (i k : ℕ) (f : Bool) :
    LetterNodes S (pieceFrozen ps i k f).1 :=
  (h.piece ps i k f).push fun _ e => DecoNode.noConfusion e

/-- A slice keeps the letter nodes in `S`. -/
theorem LetterNodes.sliceD {st : ReplayState} (h : LetterNodes S st.1) (iv : WiringInterval) :
    LetterNodes S (sliceD st iv).1 :=
  (h.pieceFrozen _ _ _).pieceFrozen _ _ _

/-- Writing keeps the letter nodes in `S`. -/
theorem LetterNodes.writeD {st : ReplayState} {pc : DecoProgram × ℕ} (h : LetterNodes S pc.1) (iv : WiringInterval) :
    LetterNodes S (writeD st pc iv).1 :=
  ((((h.pieceFrozen _ _ _).pieceFrozen _ _ _).push fun _ e => DecoNode.noConfusion e).push
    fun _ e => DecoNode.noConfusion e)

/-- Writing pieces keeps the letter nodes in `S`. -/
theorem LetterNodes.writePiecesD : ∀ (outs : List WiringInterval) (st : ReplayState) (r : ℕ),
    LetterNodes S st.1 → LetterNodes S (writePiecesD st r outs).1
  | [], _, _, h => h
  | o :: outs, _st, _r, h =>
      LetterNodes.writePiecesD outs _ _ ((LetterNodes.writeD (h.pieceFrozen _ _ _) o).pieceFrozen _ _ _)

/-- A replay step keeps the letter nodes in `S`. -/
theorem LetterNodes.stepD {st : ReplayState} (h : LetterNodes S st.1) (ev : WiringEvent) :
    LetterNodes S (stepD st ev).1 := by
  have nc : ∀ a b : ℕ, ∀ t, DecoNode.cat a b ≠ .letter t := fun _ _ _ e => DecoNode.noConfusion e
  have nd : ∀ a : ℕ, ∀ t, DecoNode.dual a ≠ .letter t := fun _ _ e => DecoNode.noConfusion e
  obtain ⟨k, l⟩ := ev
  unfold SymPlGH.Record.Direct.stepD
  split_ifs
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    all_goals first | exact h | exact LetterNodes.writeD ((LetterNodes.writeD
      ((h.sliceD a).pieceFrozen _ _ _) b).pieceFrozen _ _ _) c
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    all_goals first | exact h | exact LetterNodes.writeD (((h.sliceD a).sliceD b).push (nc _ _)) c
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    all_goals first | exact h | exact LetterNodes.writeD ((h.sliceD a).push (nd _)) b
  · rcases l with _ | ⟨a, outs⟩
    all_goals first | exact h | exact LetterNodes.writePiecesD outs _ _ (h.sliceD a)
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    all_goals first | exact h | exact LetterNodes.writeD (h.sliceD a) b
  · exact h

/-- Replaying keeps the letter nodes in `S`. -/
theorem LetterNodes.replayD : ∀ (record : List WiringEvent) (st : ReplayState), LetterNodes S st.1 →
    LetterNodes S (replayD st record).1
  | [], _, h => h
  | ev :: rest, _st, h => LetterNodes.replayD rest _ (h.stepD ev)

/-- Letter nodes in `S` are in any weaker predicate. -/
theorem LetterNodes.mono {S' : Letter × (ℕ × ℕ) → Prop} {P : DecoProgram} (h : LetterNodes S P)
    (hS : ∀ t, S t → S' t) : LetterNodes S' P := fun t ht => hS t (h t ht)

/-- Letter nodes in `S` are preserved by concatenation. -/
theorem LetterNodes.append {P Q : DecoProgram} (hP : LetterNodes S P) (hQ : LetterNodes S Q) :
    LetterNodes S (P ++ Q) := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact hP t ht
  · exact hQ t ht

/-- Pushing a letter in `S` keeps the letter nodes in `S`. -/
theorem LetterNodes.push_letter {P : DecoProgram} (h : LetterNodes S P) {l : Letter × (ℕ × ℕ)} (hl : S l) :
    LetterNodes S (P.push (.letter l)).1 := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact h t ht
  · have e := List.mem_singleton.mp ht
    simp only [DecoNode.letter.injEq] at e
    exact e ▸ hl

/-- **The letter nodes of a copy of a node of a word program** are its letters with their labels, each read forward or
as its dual. -/
theorem LetterNodes.copyTree (ws : WordProgram) (a : ℕ) : ∀ (ps : DecoProgram) (labs : List StrandStart),
    labs.length = (ws.word a).length → LetterNodes S ps →
    (∀ t : Letter × (ℕ × ℕ), t ∈ (ws.word a).zip labs ∨ (dualLetter t.1, t.2) ∈ (ws.word a).zip labs → S t) →
    LetterNodes S (SymPlGH.Record.Direct.copyTree ws ps a labs).1 := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro ps labs hlen h hS
  have nc : ∀ (n : DecoNode), (∀ t, n ≠ .letter t) → ∀ q : DecoProgram, LetterNodes S q →
      LetterNodes S (q.push n).1 := fun n hn q hq => hq.push hn
  have hwa := word_eq_read_getD ws a
  rw [SymPlGH.Record.Direct.copyTree]
  split
  · exact nc _ (fun _ e => DecoNode.noConfusion e) _ h
  · rename_i x d hn
    rw [hwa, hn] at hlen hS
    simp only [WordNode.read, List.length_singleton] at hlen hS
    obtain ⟨lab, rfl⟩ : ∃ lab, labs = [lab] := List.length_eq_one_iff.mp hlen
    exact h.push_letter (hS _ (Or.inl (by simp)))
  · rename_i l r hn
    rw [hwa, hn] at hlen hS
    simp only [WordNode.read, List.length_append] at hlen hS
    by_cases hl : l < a <;> by_cases hr : r < a <;>
      simp only [hl, hr, dite_true, dite_false, ite_true, ite_false, List.nil_append, List.append_nil,
        List.length_nil, Nat.zero_add, List.take_zero, List.drop_zero] at hlen hS ⊢
    · rw [← List.take_append_drop (ws.word l).length labs, List.zip_append (by simp; omega)] at hS
      refine nc _ (fun _ e => DecoNode.noConfusion e) _ (ih r hr _ _ (by simp; omega)
        (ih l hl ps _ (by simp; omega) h fun t ht => hS t ?_) fun t ht => hS t ?_)
      · rcases ht with ht | ht
        · exact Or.inl (List.mem_append_left _ ht)
        · exact Or.inr (List.mem_append_left _ ht)
      · rcases ht with ht | ht
        · exact Or.inl (List.mem_append_right _ ht)
        · exact Or.inr (List.mem_append_right _ ht)
    · rw [List.take_of_length_le (by omega)]
      exact nc _ (fun _ e => DecoNode.noConfusion e) _ (ih l hl ps labs hlen h hS)
    · exact nc _ (fun _ e => DecoNode.noConfusion e) _ (ih r hr ps labs hlen h hS)
    · exact nc _ (fun _ e => DecoNode.noConfusion e) _ h
  · rename_i x hn
    rw [hwa, hn] at hlen hS
    simp only [WordNode.read, WordNode.dualWord, List.length_map, List.length_reverse] at hlen hS
    by_cases hx : x < a <;> simp only [hx, dite_true, dite_false, ite_true, ite_false] at hlen hS ⊢
    · rw [List.zip_map_left] at hS
      have hrev : ((ws.word x).reverse.zip labs).reverse = (ws.word x).reverse.reverse.zip labs.reverse :=
        List.reverse_zipWith (by simp; omega)
      rw [List.reverse_reverse] at hrev
      have hm : ∀ m ∈ (ws.word x).zip labs.reverse, m ∈ (ws.word x).reverse.zip labs := fun m hm => by
        rw [← hrev, List.mem_reverse] at hm
        exact hm
      refine nc _ (fun _ e => DecoNode.noConfusion e) _ (ih x hx ps _ (by simp; omega) h fun t ht => ?_)
      obtain ⟨⟨y, f⟩, lab⟩ := t
      rcases ht with ht | ht
      · exact hS _ (Or.inr (List.mem_map.mpr ⟨_, hm _ ht, rfl⟩))
      · exact hS _ (Or.inl (List.mem_map.mpr ⟨_, hm _ ht, by simp [dualLetter]⟩))
    · exact nc _ (fun _ e => DecoNode.noConfusion e) _ h

/-- **The letter nodes of the copied recipe words** are their letters with their labels, each read forward or as its
dual. -/
theorem LetterNodes.copyChains (ws : WordProgram) {ps : DecoProgram} (h : LetterNodes S ps)
    (labs : ℕ → List StrandStart) (addrs : List ℕ) (hl : ∀ w ∈ addrs, (labs w).length = (ws.word w).length)
    (hS : ∀ w ∈ addrs, ∀ t : Letter × (ℕ × ℕ),
      t ∈ (ws.word w).zip (labs w) ∨ (dualLetter t.1, t.2) ∈ (ws.word w).zip (labs w) → S t) :
    LetterNodes S (SymPlGH.Record.Direct.copyChains ws ps labs addrs).1 := by
  have key : ∀ (l : List ℕ) (r : DecoProgram × (ℕ → ℕ)), (∀ w ∈ l, w ∈ addrs) → LetterNodes S r.1 →
      LetterNodes S (l.foldl (fun r w => let q := SymPlGH.Record.Direct.copyTree ws r.1 w (labs w);
        (q.1, Function.update r.2 w q.2)) r).1 := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons w l ih =>
        intro r hl' h
        have hw := hl' w List.mem_cons_self
        exact ih _ (fun w' hw' => hl' w' (List.mem_cons_of_mem _ hw'))
          (LetterNodes.copyTree ws w r.1 (labs w) (hl w hw) h (hS w hw))
  exact key addrs _ (fun _ h => h) h

/-- Cutting at a start keeps the letter nodes in `S`. -/
theorem LetterNodes.cutStart {ps : DecoProgram} (h : LetterNodes S ps) (z A k : ℕ) :
    LetterNodes S (SymPlGH.Record.Direct.cutStart z ps A k).1 := by
  have nc : ∀ a b : ℕ, ∀ t, DecoNode.cat a b ≠ .letter t := fun _ _ _ e => DecoNode.noConfusion e
  unfold SymPlGH.Record.Direct.cutStart DecoProgram.pushCopy
  exact (((((h.piece _ A k true).push (nc _ _)).piece _ A (k + 1) false).push (nc _ _)).piece _ A (k + 1) true
    |>.piece _ _ k false).push (nc _ _)

/-- Cutting at the starts keeps the letter nodes in `S`. -/
theorem LetterNodes.cutStarts (z : ℕ) (addr : ℕ → ℕ) :
    ∀ (ps : DecoProgram) (sts : List StrandStart), LetterNodes S ps →
      LetterNodes S (SymPlGH.Record.Direct.cutStarts z addr ps sts).1
  | _, [], h => h
  | _, s :: rest, h => LetterNodes.cutStarts z addr _ rest (h.cutStart z (addr s.1) s.2)

/-! ## The letter nodes of the decorated replay -/

/-- The letter nodes of the start fold are starts at the origin. -/
theorem letterNodes_startsFold (sts : List StrandStart) :
    LetterNodes (fun t => t.1 = ((0 : ℕ), false) ∧ t.2 ∈ sts) (startsFold sts).1 := by
  have key : ∀ (l : List StrandStart) (ts : TableState), (∀ s ∈ l, s ∈ sts) →
      LetterNodes (fun t => t.1 = ((0 : ℕ), false) ∧ t.2 ∈ sts) ts.1 →
      LetterNodes (fun t => t.1 = ((0 : ℕ), false) ∧ t.2 ∈ sts) (l.foldl startStep ts).1 := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons s l ih =>
        intro ts hl h
        exact ih _ (fun s' hs' => hl s' (List.mem_cons_of_mem _ hs'))
          ((h.push_letter ⟨rfl, hl s List.mem_cons_self⟩).push fun _ e => DecoNode.noConfusion e)
  exact key sts _ (fun _ h => h) fun t ht => by simp at ht

/-- The letter nodes of the labelled table are starts at the origin. -/
theorem letterNodes_labelTable (p : MacroState) :
    LetterNodes (fun t => t.1 = ((0 : ℕ), false) ∧ t.2 ∈ p.strands) (labelTable p).1 := by
  have e : (labelTable p).1 = (replayD (startsFold p.strands).toState p.wiring).1 := by
    rw [labelTable, ← replayT_spec]
    rfl
  rw [e]
  exact LetterNodes.replayD _ _ (letterNodes_startsFold p.strands)

/-- **The letter nodes of the decorated replay program are the letters of the starts.** -/
theorem letterNodes_realProgram (p : MacroState) :
    LetterNodes (fun t => t.1 = startLetter p t.2 ∧ t.2 ∈ p.strands) (realProgram p) := by
  intro t ht
  obtain ⟨m, hm, e⟩ := List.mem_map.mp ht
  cases m with
  | letter u =>
      simp only [DecoNode.mapLetter, DecoNode.letter.injEq] at e
      obtain ⟨h1, h2⟩ := letterNodes_labelTable p u hm
      subst e
      refine ⟨?_, by simpa [startLetterAt] using h2⟩
      simp [startLetterAt, h1]
  | empty => exact DecoNode.noConfusion e
  | cat l r => exact DecoNode.noConfusion e
  | dual j => exact DecoNode.noConfusion e
  | deco g j => exact DecoNode.noConfusion e

/-- The letter nodes of the ribbon program are start letters of strands. -/
theorem letterNodes_ribbonProgram (p : MacroState) :
    LetterNodes (fun t => t.1 = startLetter p t.2 ∧ t.2 ∈ p.strands) (ribbonProgram p) := by
  refine (letterNodes_realProgram p).append fun t ht => ?_
  obtain ⟨r, -, e⟩ := List.mem_map.mp ht
  exact DecoNode.noConfusion e

/-- **A letter node of the program of the decorated replay**: a letter of a start with the letter of the start, or a
letter of a recipe word read forward or as its dual. -/
def DerivedLetter (p : MacroState) (d : RecipeDatum) (t : Letter × (ℕ × ℕ)) : Prop :=
  (t.1 = startLetter p t.2 ∧ t.2 ∈ p.strands) ∨
    ∃ w ∈ recipeAddrs p, t ∈ recipeLabelled p (d.segs w) w ∨ (dualLetter t.1, t.2) ∈ recipeLabelled p (d.segs w) w

section Derived

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
  (dd : MacroState → RecipeDatum)

/-- The letter nodes of the derived program are derived letters. -/
theorem letterNodes_prog (p : MacroState) :
    LetterNodes (DerivedLetter p (dd p)) ((derivedDeco NT dd).prog p) := by
  show LetterNodes _ (compressDeco (derivedProg dd) wrapperAddr p)
  unfold compressDeco
  refine LetterNodes.cutStarts _ _ _ _ (LetterNodes.append ?_ fun t ht => ?_)
  · refine LetterNodes.cutStarts _ _ _ _ ?_
    refine ((letterNodes_ribbonProgram p).mono fun t h => Or.inl h).copyChains _ _ _
      (fun w _ => length_recipeLabels p _ w) fun w hw t ht => Or.inr ⟨w, hw, ?_⟩
    simpa only [zip_recipeLabelled] using ht
  · simp at ht

end Derived

/-! ## The letters of an expansion -/

/-- The decorated letter of a letter node read in an orientation. -/
def orientedLetter (P : DecoProgram) (s : ℕ × Bool × Bool × ℕ) : DecoLetter :=
  match P.node s.1 with
  | .letter l => if s.2.1 then (l.1, l.2, []) else (dualLetter l.1, l.2, [])
  | _ => ((0, false), (0, 0), [])

/-- The word at a letter node is its undecorated letter. -/
theorem word_of_node_letter {P : DecoProgram} {i : ℕ} {l : Letter × (ℕ × ℕ)} (h : P.node i = .letter l) :
    P.word i = [(l.1, l.2, [])] := by
  rw [DecoProgram.word_eq_node, h]
  rfl

/-- The decorated word at a letter node is the oriented letter. -/
theorem decoWordAt_of_letter {P : DecoProgram} {s : ℕ × Bool × Bool × ℕ} {l : Letter × (ℕ × ℕ)}
    (h : P.node s.1 = .letter l) : decoWordAt P s.1 s.2.1 = [orientedLetter P s] := by
  unfold decoWordAt orientedLetter
  rw [word_of_node_letter h, h]
  cases s.2.1 <;> rfl

/-- **A list of one-letter segments reads the letters of their nodes.** -/
theorem segDecoWord_of_letters {P : DecoProgram} {σ : List (ℕ × Bool × Bool × ℕ)}
    (h : ∀ s ∈ σ, ∃ l, P.node s.1 = .letter l) : segDecoWord P σ = σ.map (orientedLetter P) := by
  induction σ with
  | nil => rfl
  | cons s σ ih =>
      obtain ⟨l, hl⟩ := h s List.mem_cons_self
      have ih' := ih fun s' hs' => h s' (List.mem_cons_of_mem _ hs')
      unfold segDecoWord at ih' ⊢
      rw [List.map_cons, List.flatten_cons, decoWordAt_of_letter hl, ih']
      rfl

/-- A letter node at an address of a program is a node of the program. -/
theorem DecoProgram.letter_mem_of_node {P : DecoProgram} {a : ℕ} {l : Letter × (ℕ × ℕ)}
    (h : P.node a = .letter l) : DecoNode.letter l ∈ P := by
  have hlt : a < P.length := DecoProgram.lt_length_of_node_ne (by rw [h]; exact fun e => DecoNode.noConfusion e)
  rw [← h]
  unfold DecoProgram.node
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_mem hlt

/-- **Every letter of an expansion is a letter node read forward or as its dual.** -/
theorem mem_word_letterNode {P : DecoProgram} (hP : P.Plain) {i : ℕ} {t : DecoLetter} (ht : t ∈ P.word i) :
    ∃ l, DecoNode.letter l ∈ P ∧ (t = (l.1, l.2, []) ∨ t = (dualLetter l.1, l.2, [])) := by
  rw [← DecoProgram.word_eq_occs P hP i] at ht
  obtain ⟨x, hx, htx⟩ := List.mem_flatMap.mp ht
  obtain ⟨-, l, hl⟩ := DecoProgram.occs_letter P i x hx
  refine ⟨l, DecoProgram.letter_mem_of_node hl, ?_⟩
  unfold DecoProgram.wordAt at htx
  rw [word_of_node_letter hl] at htx
  split_ifs at htx
  · left
    simpa using htx
  · right
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      List.mem_singleton] at htx
    rw [htx]
    rfl

/-! ## The atoms of a recipe -/

section Atoms

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature}
  {ws : WordProgram} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)} {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}
  {P : DecoProgram}
  {X : CompressedExpansion R.signature} {carries : Fin R.signature.coupons → Bool}

/-- **The words of a recipe typed by segments carry their segments.** -/
theorem wordsOK_atom : ∀ (r : SymPlGH.Record.Direct.Expr), WordsOK NT ws ra cutsAt segs P X carries r →
    ∀ w ∈ r.addresses, segDecoWord P (segs (ra w)) = P.word (ra w)
  | .coupon l s t, h, w, hw => by
      simp only [Expr.addresses, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact h.1
      · exact h.2.1
  | .identity w', h, w, hw => by
      simp only [Expr.addresses, List.mem_singleton] at hw
      subst hw
      exact h
  | .cup w', h, w, hw => by
      simp only [Expr.addresses, List.mem_singleton] at hw
      subst hw
      exact h
  | .cap w', h, w, hw => by
      simp only [Expr.addresses, List.mem_singleton] at hw
      subst hw
      exact h.1
  | .comp f g, h, w, hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact wordsOK_atom f h.1 w hw
      · exact wordsOK_atom g h.2.1 w hw
  | .tensor f g, h, w, hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact wordsOK_atom f h.1 w hw
      · exact wordsOK_atom g h.2 w hw

end Atoms

/-! ## The sorts of the labels -/

/-- The recipe words of a state are the words of the recipes of its owners. -/
theorem mem_recipeAddrs {p : MacroState} {w : ℕ} (hw : w ∈ recipeAddrs p) :
    ∃ v ∈ p.1.2.2, ∃ recipe, v.1 = .inr recipe ∧ w ∈ recipe.addresses := by
  unfold recipeAddrs at hw
  obtain ⟨v, hv, hwv⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hw)
  rcases hk : v.1 with l | recipe
  · rw [hk] at hwv
    simp at hwv
  · rw [hk] at hwv
    exact ⟨v, hv, recipe, hk, hwv⟩

/-- **The letter of a label** of a program over a state: the letter of its start below the fresh ribbon of the state,
the letter of the node the label names above it. -/
def labelLetter (p : MacroState) (P : DecoProgram) (lab : ℕ × ℕ) : Letter :=
  if lab.1 < freshRibbon p then startLetter p lab
  else
    match P.node lab.2 with
    | .letter l => l.1
    | _ => (0, false)

section Sorts

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (NT : NodeTables R.signature) (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  (stripL : ℕ → Bool) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (dd : MacroState → RecipeDatum)

/-- The compressed decorated program extends the ribbon program. -/
theorem prog_eq_ribbonProgram_append (p : MacroState) :
    ∃ extra, compressDeco (derivedProg dd) wrapperAddr p = ribbonProgram p ++ extra := by
  obtain ⟨e1, h1⟩ := (compressDeco_spec (derivedProg dd) wrapperAddr p
    (fun s _ => wrapperAddr_lt_derivedProg dd p s.1)).1
  obtain ⟨e2, h2⟩ := derivedProg_eq dd p
  refine ⟨e2 ++ [DecoNode.empty] ++ e1, ?_⟩
  rw [h1, h2]
  simp

/-- **The program of the decorated replay at a recipe word reads its labelled word.** -/
theorem word_prog_derivedRa (p : MacroState) {w : ℕ} (hw : w ∈ recipeAddrs p) :
    (((derivedDeco NT dd).prog p).word (derivedRa dd p w)).map DecoLetter.erase =
      recipeLabelled p ((dd p).segs w) w := by
  have hinv := chainsInv_derived p (dd p)
  have hlt : derivedRa dd p w < (derivedProg dd p).length :=
    lt_of_lt_of_le (hinv.lt w) (length_extends (derivedProg_spec dd p).1)
  obtain ⟨extra, he⟩ := (compressDeco_spec (derivedProg dd) wrapperAddr p
    (fun s _ => wrapperAddr_lt_derivedProg dd p s.1)).1
  show ((compressDeco (derivedProg dd) wrapperAddr p).word (derivedRa dd p w)).map _ = _
  rw [he, DecoProgram.word_append _ _ (by simp only [List.length_append, List.length_singleton]; omega),
    DecoProgram.word_append _ _ hlt, word_extends (derivedProg_spec dd p).1
      (show derivedRa dd p w < (derivedChains p (dd p)).1.length from hinv.lt w)]
  have := hinv.word w
  simp only [hw, ↓reduceIte] at this
  exact this

/-- **The letters of one label are one letter read in an orientation** (Lemma 14.34): every letter node of
the program of the decorated replay carries the letter of its label (`labelLetter`) or its dual, when the recipe datum
holds its laws. A letter of a start carries the letter of its start; a letter of a recipe word is the letter of the
node of its segment read in an orientation, labelled by that node: a letter of a start below the wrappers, the node
itself above them. -/
theorem derivedDeco_letters (p : MacroState)
    (hR : RecipeLaws X NT carries tableSrc stripL transportLabel coreOf rail (derivedDeco NT dd) p) :
    ∀ l, DecoNode.letter l ∈ (derivedDeco NT dd).prog p →
      l.1 = labelLetter p ((derivedDeco NT dd).prog p) l.2 ∨
        l.1 = dualLetter (labelLetter p ((derivedDeco NT dd).prog p) l.2) := by
  set P := (derivedDeco NT dd).prog p
  have hdd : ∀ a : Letter, dualLetter (dualLetter a) = a := Letter.dual_dual
  obtain ⟨extra, hext⟩ := prog_eq_ribbonProgram_append dd p
  -- the nodes below the wrappers are those of the program with the wrappers, letters of starts
  have hbase : ∀ b lb, b < (ribbonProgram p).length → P.node b = .letter lb →
      lb.1 = startLetter p lb.2 ∧ lb.2 ∈ p.strands := by
    intro b lb hb hlb
    have hnode : P.node b = (ribbonProgram p).node b := by
      unfold DecoProgram.node
      rw [show P = ribbonProgram p ++ extra from hext, List.getD_append _ _ _ _ hb]
    rw [hnode] at hlb
    exact letterNodes_ribbonProgram p lb (DecoProgram.letter_mem_of_node hlb)
  have key' : ∀ w ∈ recipeAddrs p, ∀ l ∈ recipeLabelled p ((dd p).segs w) w,
      l.1 = labelLetter p P l.2 ∨ l.1 = dualLetter (labelLetter p P l.2) := by
    intro w hw l hlw
    obtain ⟨v, hv, recipe, hrec, hwr⟩ := mem_recipeAddrs hw
    set σ := (dd p).segs w with hσ
    obtain ⟨i, hi, hli⟩ := List.getElem_of_mem hlw
    have hne : p.1.1.word w ≠ [] := by
      intro e
      have hl' : (recipeLabelled p σ w).length = (p.1.1.word w).length := by
        rw [← map_fst_recipeLabelled p σ w, List.length_map]
      rw [hl', e] at hi
      simp at hi
    set τ := σ with hτ
    have hsegs : (derivedDeco NT dd).segsAt p ((derivedDeco NT dd).raOf p w) = τ :=
      derivedSegs_derivedRa NT dd p hw hne
    have hone : ∀ s ∈ τ, ∃ t, P.node s.1 = .letter t := by
      rw [← hsegs]
      exact hR.oneLetter v hv recipe hrec w hwr
    have hatom := wordsOK_atom recipe (hR.owners v hv recipe hrec).1 w hwr
    rw [hsegs, segDecoWord_of_letters hone] at hatom
    have hchain := word_prog_derivedRa NT dd p hw
    change (P.word ((derivedDeco NT dd).raOf p w)).map DecoLetter.erase = _ at hchain
    rw [← hatom, List.map_map, ← hσ] at hchain
    have hlen : i < τ.length := by
      have := congrArg List.length hchain
      simp only [List.length_map] at this
      omega
    have hi1 : (recipeLabelled p σ w)[i] = DecoLetter.erase (orientedLetter P τ[i]) := by
      have := congrArg (fun L => L[i]?) hchain
      simp only [List.getElem?_map, List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hi,
        Option.map_some, Option.some.injEq, Function.comp_apply] at this
      exact this.symm
    have hi2 : ((recipeLabelled p σ w)[i]).2 = nodeLabel p τ[i].1 := by
      simp [recipeLabelled, hτ, List.getElem?_eq_getElem (by simpa [hτ] using hlen)]
    obtain ⟨lb, hlb⟩ := hone τ[i] (List.getElem_mem hlen)
    have hor : DecoLetter.erase (orientedLetter P τ[i]) = (lb.1, lb.2) ∨
        DecoLetter.erase (orientedLetter P τ[i]) = (dualLetter lb.1, lb.2) := by
      unfold orientedLetter
      rw [hlb]
      split_ifs
      · left; rfl
      · right; rfl
    rw [hli] at hi1 hi2
    -- the letter is that of the node of its segment read in an orientation, with its label
    have hl : (l.1 = lb.1 ∨ l.1 = dualLetter lb.1) ∧ l.2 = lb.2 := by
      rcases hor with h | h
      · rw [h] at hi1
        rw [hi1]
        exact ⟨Or.inl rfl, rfl⟩
      · rw [h] at hi1
        rw [hi1]
        exact ⟨Or.inr rfl, rfl⟩
    have hlb1 : lb.1 = labelLetter p P l.2 := by
      by_cases hb : τ[i].1 < (ribbonProgram p).length
      · obtain ⟨h1, h2⟩ := hbase τ[i].1 lb hb hlb
        have hlt : lb.2.1 < freshRibbon p := lt_freshRibbon h2
        rw [hl.2]
        simp only [labelLetter, hlt, ↓reduceIte]
        exact h1
      · have h3 : nodeLabel p τ[i].1 = (freshRibbon p, τ[i].1) := by simp [nodeLabel, hb]
        rw [hi2, h3]
        simp only [labelLetter, lt_irrefl, ↓reduceIte, hlb]
    rcases hl.1 with h | h
    · exact Or.inl (h.trans hlb1)
    · exact Or.inr (h.trans (congrArg dualLetter hlb1))
  intro l hl
  rcases letterNodes_prog NT dd p l hl with ⟨h1, h2⟩ | ⟨w, hw, hlw | hlw⟩
  · left
    have hlt : l.2.1 < freshRibbon p := lt_freshRibbon h2
    simp only [labelLetter, hlt, ↓reduceIte]
    exact h1
  · exact key' w hw l hlw
  · rcases key' w hw _ hlw with h | h
    · dsimp only at h
      right
      rw [← h, hdd]
    · dsimp only at h
      left
      have h' := congrArg dualLetter h
      simpa only [hdd] using h'

/-- **The letters of one label have one sort** (`LabelSorts`, Lemma 14.34), when the sorts are invariant under
the dual and the recipe datum holds its laws: every letter node has the sort of the letter of its label. -/
theorem derivedDeco_sorts (p : MacroState)
    (hsort : ∀ a : Letter, R.letterSort (X.letterOf (dualLetter a)) = R.letterSort (X.letterOf a))
    (hR : RecipeLaws X NT carries tableSrc stripL transportLabel coreOf rail (derivedDeco NT dd) p) :
    LabelSorts X ((derivedDeco NT dd).prog p) := by
  have hplain : ((derivedDeco NT dd).prog p).Plain := derivedDeco_plain NT dd p
  have key : ∀ l, DecoNode.letter l ∈ (derivedDeco NT dd).prog p → R.letterSort (X.letterOf l.1) =
      R.letterSort (X.letterOf (labelLetter p ((derivedDeco NT dd).prog p) l.2)) := by
    intro l hl
    rcases derivedDeco_letters X NT carries tableSrc stripL transportLabel coreOf rail dd p hR l hl with h | h
    · rw [h]
    · rw [h, hsort]
  rw [labelSorts_iff]
  intro i t ht i' t' ht' e
  obtain ⟨l, hl, ht1⟩ := mem_word_letterNode hplain ht
  obtain ⟨l', hl', ht1'⟩ := mem_word_letterNode hplain ht'
  have hs : ∀ (u : DecoLetter) (m : Letter × (ℕ × ℕ)), (u = (m.1, m.2, []) ∨ u = (dualLetter m.1, m.2, [])) →
      R.letterSort (X.letterOf u.1) = R.letterSort (X.letterOf m.1) ∧ u.2.1 = m.2 := by
    rintro u m (rfl | rfl)
    · exact ⟨rfl, rfl⟩
    · exact ⟨hsort m.1, rfl⟩
  obtain ⟨s1, l1⟩ := hs t l ht1
  obtain ⟨s2, l2⟩ := hs t' l' ht1'
  rw [s1, s2, key l hl, key l' hl', ← l1, ← l2, e]

end Sorts

end SymPlGH.Record.Direct
