module

public import SymPlGH.Even.Direct.CompletedOwnerSegs
public import SymPlGH.Even.Direct.Replay.ReplayOwnerLabels

/-!
# The labels of the ports in the decorated replay

Lemma 14.34 (each segment of an owner recipe
references a ribbon interval forward or in reversed dual order) and Lemma 14.34
(every strand has a chosen start with a variable).

The decorated replay program writes the starts as letter nodes and the record by references to them: no step of the
replay writes a letter node (`lettersBelow_replayD`). So every letter node of the decorated replay program is the letter
of one start, and distinct letter nodes carry distinct starts when the starts are distinct (`realProgram_letter_inj`,
`nodeLabel_occ_inj`). The leaf occurrences of the word of a ribbon are the letters of the ribbon in the replay of the
starts, each a letter node carrying the label of its letter, read forward exactly when its letter has even turn parity
(`occs_ribbon_labels`). Hence the labelled segments of a port are the segments of the port in the decorated replay with
the labels of their nodes (`portLabels_eq_portSegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## No step of the replay writes a letter node -/

/-- The letter nodes of a program lie below `N`. -/
def LettersBelow (N : ℕ) (P : DecoProgram) : Prop := ∀ a t, P.node a = .letter t → a < N

section Below

variable {N : ℕ}

/-- Pushing a node that is not a letter keeps the letters below `N`. -/
theorem LettersBelow.push {P : DecoProgram} (h : LettersBelow N P) {n : DecoNode} (hn : ∀ t, n ≠ .letter t) :
    LettersBelow N (P.push n).1 := by
  intro a t ha
  simp only [DecoProgram.push] at ha
  rcases lt_trichotomy a P.length with hlt | heq | hgt
  · rw [DecoProgram.node_append _ _ hlt] at ha
    exact h a t ha
  · rw [heq, DecoProgram.node_push] at ha
    exact absurd ha (hn t)
  · rw [DecoProgram.node_of_length_le _ (by simp; omega)] at ha
    exact DecoNode.noConfusion ha

/-- Writing a piece keeps the letters below `N`. -/
theorem LettersBelow.piece (ps : DecoProgram) (h : LettersBelow N ps) : ∀ (i k : ℕ) (front : Bool),
    LettersBelow N (ps.piece i k front).1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro k front
  rw [DecoProgram.piece]
  have pushEmpty : LettersBelow N (ps.push .empty).1 := h.push fun _ e => DecoNode.noConfusion e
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

/-- Freezing a piece keeps the letters below `N`. -/
theorem LettersBelow.pieceFrozen {ps : DecoProgram} (h : LettersBelow N ps) (i k : ℕ) (f : Bool) :
    LettersBelow N (pieceFrozen ps i k f).1 :=
  (h.piece ps i k f).push fun _ e => DecoNode.noConfusion e

/-- A slice keeps the letters below `N`. -/
theorem LettersBelow.sliceD {st : ReplayState} (h : LettersBelow N st.1) (iv : WiringInterval) :
    LettersBelow N (sliceD st iv).1 :=
  (h.pieceFrozen _ _ _).pieceFrozen _ _ _

/-- Writing keeps the letters below `N`. -/
theorem LettersBelow.writeD {st : ReplayState} {pc : DecoProgram × ℕ} (h : LettersBelow N pc.1)
    (iv : WiringInterval) : LettersBelow N (writeD st pc iv).1 :=
  ((((h.pieceFrozen _ _ _).pieceFrozen _ _ _).push fun _ e => DecoNode.noConfusion e).push
    fun _ e => DecoNode.noConfusion e)

/-- Writing pieces keeps the letters below `N`. -/
theorem LettersBelow.writePiecesD : ∀ (outs : List WiringInterval) (st : ReplayState) (r : ℕ),
    LettersBelow N st.1 → LettersBelow N (writePiecesD st r outs).1
  | [], _, _, h => h
  | o :: outs, _st, _r, h =>
      LettersBelow.writePiecesD outs _ _ ((LettersBelow.writeD (h.pieceFrozen _ _ _) o).pieceFrozen _ _ _)

/-- A replay step keeps the letters below `N`. -/
theorem LettersBelow.stepD {st : ReplayState} (h : LettersBelow N st.1) (ev : WiringEvent) :
    LettersBelow N (stepD st ev).1 := by
  have nc : ∀ a b : ℕ, ∀ t, DecoNode.cat a b ≠ .letter t := fun _ _ _ e => DecoNode.noConfusion e
  have nd : ∀ a : ℕ, ∀ t, DecoNode.dual a ≠ .letter t := fun _ _ e => DecoNode.noConfusion e
  obtain ⟨k, l⟩ := ev
  unfold SymPlGH.Record.Direct.stepD
  split_ifs
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    all_goals first | exact h | exact LettersBelow.writeD ((LettersBelow.writeD
      ((h.sliceD a).pieceFrozen _ _ _) b).pieceFrozen _ _ _) c
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    all_goals first | exact h | exact LettersBelow.writeD (((h.sliceD a).sliceD b).push (nc _ _)) c
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    all_goals first | exact h | exact LettersBelow.writeD ((h.sliceD a).push (nd _)) b
  · rcases l with _ | ⟨a, outs⟩
    all_goals first | exact h | exact LettersBelow.writePiecesD outs _ _ (h.sliceD a)
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    all_goals first | exact h | exact LettersBelow.writeD (h.sliceD a) b
  · exact h

/-- Replaying keeps the letters below `N`. -/
theorem LettersBelow.replayD : ∀ (record : List WiringEvent) (st : ReplayState), LettersBelow N st.1 →
    LettersBelow N (replayD st record).1
  | [], _, h => h
  | ev :: rest, _st, h => LettersBelow.replayD rest _ (h.stepD ev)

end Below

/-- **The replay writes no letter node**: the letter nodes of the replay of a record lie in the program it starts
from. -/
theorem lettersBelow_replayD (st : ReplayState) (record : List WiringEvent) :
    LettersBelow st.1.length (replayD st record).1 :=
  LettersBelow.replayD record st fun a t ha => by
    by_contra hc
    rw [DecoProgram.node_of_length_le _ (by omega)] at ha
    exact DecoNode.noConfusion ha

/-! ## The letter nodes of the starts -/

/-- A letter node of one more start written onto a table state: a letter node of the table state, or the letter of the
start. -/
theorem node_startStep (ts : TableState) (s : StrandStart) {a : ℕ} {t : Letter × StrandStart}
    (h : (startStep ts s).1.node a = .letter t) :
    (a < ts.1.length ∧ ts.1.node a = .letter t) ∨ (a = ts.1.length ∧ t = (((0 : ℕ), false), s)) := by
  simp only [startStep, DecoProgram.push] at h
  rcases lt_trichotomy a ts.1.length with hlt | heq | hgt
  · rw [DecoProgram.node_append _ _ (by simp; omega), DecoProgram.node_append _ _ hlt] at h
    exact Or.inl ⟨hlt, h⟩
  · rw [DecoProgram.node_append _ _ (by simp; omega), heq, DecoProgram.node_push] at h
    exact Or.inr ⟨heq, (DecoNode.letter.inj h).symm⟩
  · rcases Nat.lt_or_ge a (ts.1.length + 1) with h1 | h1
    · omega
    · rcases Nat.lt_or_ge a (ts.1.length + 2) with h2 | h2
      · have ha : a = (ts.1 ++ [DecoNode.letter (((0 : ℕ), false), s)]).length := by simp; omega
        rw [ha, DecoProgram.node_push] at h
        exact DecoNode.noConfusion h
      · rw [DecoProgram.node_of_length_le _ (by simp; omega)] at h
        exact DecoNode.noConfusion h

/-- **Distinct letter nodes of the starts written letter by letter carry distinct starts**, when the starts are
distinct. -/
theorem startsFold_letter_inj {sts : List StrandStart} (hsts : sts.Nodup) {a b : ℕ} {t t' : Letter × StrandStart}
    (ha : (startsFold sts).1.node a = .letter t) (hb : (startsFold sts).1.node b = .letter t') (h : t.2 = t'.2) :
    a = b := by
  have key : ∀ (l pre : List StrandStart) (ts : TableState), (pre ++ l).Nodup →
      (∀ a t, ts.1.node a = .letter t → t.2 ∈ pre) →
      (∀ a b t t', ts.1.node a = .letter t → ts.1.node b = .letter t' → t.2 = t'.2 → a = b) →
      ∀ a b t t', (l.foldl startStep ts).1.node a = .letter t → (l.foldl startStep ts).1.node b = .letter t' →
        t.2 = t'.2 → a = b := by
    intro l
    induction l with
    | nil => exact fun _ _ _ _ hinj => hinj
    | cons s l ih =>
        intro pre ts hnd hmem hinj
        have hs : s ∉ pre := by
          intro hs
          exact (List.nodup_append.mp hnd).2.2 s hs s List.mem_cons_self rfl
        refine ih (pre ++ [s]) (startStep ts s) (by simpa using hnd) ?_ ?_
        · intro a t hat
          rcases node_startStep ts s hat with ⟨-, ho⟩ | ⟨-, rfl⟩
          · exact List.mem_append_left _ (hmem a t ho)
          · exact List.mem_append_right _ (List.mem_singleton_self s)
        · intro a b t t' hat hbt htt
          rcases node_startStep ts s hat with ⟨-, ho⟩ | ⟨rfl, rfl⟩ <;>
            rcases node_startStep ts s hbt with ⟨-, ho'⟩ | ⟨rfl, rfl⟩
          · exact hinj a b t t' ho ho' htt
          · have hm := hmem a t ho
            rw [htt] at hm
            exact absurd hm hs
          · have hm := hmem b t' ho'
            rw [← htt] at hm
            exact absurd hm hs
          · rfl
  refine key sts [] ([.empty], []) (by simpa using hsts) ?_ ?_ a b t t' ha hb h
  · intro a t hat
    have : a < 1 := by
      by_contra hc
      rw [DecoProgram.node_of_length_le _ (by simp; omega)] at hat
      exact DecoNode.noConfusion hat
    rw [show a = 0 by omega] at hat
    exact absurd hat (by simp [DecoProgram.node])
  · intro a b t t' hat
    have : a < 1 := by
      by_contra hc
      rw [DecoProgram.node_of_length_le _ (by simp; omega)] at hat
      exact DecoNode.noConfusion hat
    rw [show a = 0 by omega] at hat
    exact absurd hat (by simp [DecoProgram.node])

/-- A letter node of the decorated replay program is a letter node of the replayed table state with the same start. -/
theorem labelTable_of_realProgram (p : MacroState) {c : ℕ} {u : Letter × StrandStart}
    (h : (realProgram p).node c = .letter u) : ∃ u', (labelTable p).1.node c = .letter u' ∧ u'.2 = u.2 := by
  rw [realProgram, node_map_mapLetter] at h
  cases hn : (labelTable p).1.node c with
  | letter u' =>
      rw [hn] at h
      simp only [DecoNode.mapLetter, DecoNode.letter.injEq] at h
      exact ⟨u', rfl, by rw [← h]; rfl⟩
  | empty => rw [hn] at h; exact DecoNode.noConfusion h
  | cat l r => rw [hn] at h; exact DecoNode.noConfusion h
  | dual j => rw [hn] at h; exact DecoNode.noConfusion h
  | deco g j => rw [hn] at h; exact DecoNode.noConfusion h

/-- **Distinct letter nodes of the decorated replay program carry distinct starts**, when the starts are distinct. -/
theorem realProgram_letter_inj (p : MacroState) (hsn : p.strands.Nodup) {a b : ℕ} {t t' : Letter × StrandStart}
    (ha : (realProgram p).node a = .letter t) (hb : (realProgram p).node b = .letter t') (h : t.2 = t'.2) : a = b := by
  obtain ⟨u, hu, hu2⟩ := labelTable_of_realProgram p ha
  obtain ⟨u', hu', hu2'⟩ := labelTable_of_realProgram p hb
  have e : (labelTable p).1 = (replayD (startsFold p.strands).toState p.wiring).1 := by
    rw [labelTable, ← replayT_spec]
    rfl
  rw [e] at hu hu'
  have hla := lettersBelow_replayD (startsFold p.strands).toState p.wiring a u hu
  have hlb := lettersBelow_replayD (startsFold p.strands).toState p.wiring b u' hu'
  obtain ⟨extra, hx⟩ := (replayD_spec p.wiring _ (startsFold_spec p.strands).1).1
  rw [hx, DecoProgram.node_append _ _ hla] at hu
  rw [hx, DecoProgram.node_append _ _ hlb] at hu'
  exact startsFold_letter_inj hsn hu hu' (by rw [hu2, hu2', h])

/-- **The leaf occurrences of the ribbons with one label are one letter node**, when the starts are distinct. -/
theorem nodeLabel_occ_inj (p : MacroState) (hsn : p.strands.Nodup) {e e' : ℕ} {x y : ℕ × Bool}
    (hx : x ∈ (ribbonProgram p).occs (wrapperAddr p e)) (hy : y ∈ (ribbonProgram p).occs (wrapperAddr p e'))
    (h : nodeLabel p x.1 = nodeLabel p y.1) : x.1 = y.1 := by
  obtain ⟨hxr, l, hl, -⟩ := node_realProgram_of_occ p hx
  obtain ⟨hyr, l', hl', -⟩ := node_realProgram_of_occ p hy
  have hlab : ∀ {z : ℕ} {m : Letter × StrandStart}, z < (realProgram p).length → (realProgram p).node z = .letter m →
      nodeLabel p z = m.2 := by
    intro z m hz hm
    have hz' : z < (ribbonProgram p).length := by rw [length_ribbonProgram]; omega
    unfold nodeLabel
    simp only [hz', ↓reduceIte, hm]
  rw [hlab hxr hl, hlab hyr hl'] at h
  exact realProgram_letter_inj p hsn hl hl' h

/-! ## The labels of the ports -/

/-- The labelled segment of a letter with its start, read against the letter of its start: forward exactly when it is
that letter. -/
def startSeg (f : StrandStart → Letter) (u : Letter × StrandStart) : LabelSeg :=
  (some u.2, decide (u.1 = f u.2), decide (u.1 = f u.2))

/-- No letter is its own dual. -/
theorem Letter.dual_ne (y : Letter) : Letter.dual y ≠ y := by
  obtain ⟨y1, y2⟩ := y
  cases y2 <;> simp [Letter.dual]

/-- The start segment of a start letter, in closed form. -/
theorem startSeg_startLetterAt (f : StrandStart → Letter) (r : Letter × StrandStart) :
    startSeg f (startLetterAt f r) = (some r.2, !r.1.2, !r.1.2) := by
  obtain ⟨⟨x, b⟩, s⟩ := r
  cases b <;> simp [startSeg, startLetterAt, Letter.dual_ne]

/-- **The leaf occurrences of a ribbon carry the labels of its letters in the replay of the starts**, each read forward
exactly when its letter has even turn parity. -/
theorem occs_ribbon_labels (p : MacroState) {e : ℕ} (he : e ∈ p.1.2.1.map Prod.fst) :
    ((ribbonProgram p).occs (wrapperAddr p e)).map (fun x => ((some (nodeLabel p x.1), x.2, x.2) : LabelSeg)) =
      (replayRecord (startsLabelled p.strands) p.wiring e).map fun t => ((some t.2, !t.1.2, !t.1.2) : LabelSeg) := by
  have hF := forall₂_occs_word (plain_ribbonProgram p) (wrapperAddr p e)
  have hocc : List.Forall₂ (fun x t => ((some (nodeLabel p x.1), x.2, x.2) : LabelSeg) =
      startSeg (startLetter p) (DecoLetter.erase t)) ((ribbonProgram p).occs (wrapperAddr p e))
        ((ribbonProgram p).word (wrapperAddr p e)) := by
    refine forall₂_imp_mem hF fun x hx t ht => ?_
    obtain ⟨hreal, l, hlr, hl⟩ := node_realProgram_of_occ p hx
    have hlt : x.1 < (ribbonProgram p).length := by rw [length_ribbonProgram]; omega
    have hlab : nodeLabel p x.1 = l.2 := by
      unfold nodeLabel
      simp only [hlt, ↓reduceIte, hlr]
    have hmem : DecoNode.letter l ∈ realProgram p := by
      unfold DecoProgram.node at hlr
      rw [List.getD_eq_getElem _ _ hreal] at hlr
      rw [← hlr]
      exact List.getElem_mem hreal
    have hlet := (letterNodes_realProgram p l hmem).1
    unfold decoWordAt at ht
    rw [word_of_node_letter hl] at ht
    obtain ⟨⟨l1, l2⟩, ls⟩ := l
    simp only at hlab hlet
    cases hx2 : x.2
    · simp only [hx2, Bool.false_eq_true, ↓reduceIte, List.reverse_singleton, List.map_cons, List.map_nil,
        List.cons.injEq, and_true] at ht
      rw [← ht]
      simp [startSeg, DecoLetter.erase, DecoLetter.dual, hlab, ← hlet]
    · simp only [hx2, ↓reduceIte, List.cons.injEq, and_true] at ht
      rw [← ht]
      simp [startSeg, DecoLetter.erase, hlab, ← hlet]
  have hw : ((ribbonProgram p).word (wrapperAddr p e)).map DecoLetter.erase =
      (replayRecord (startsLabelled p.strands) p.wiring e).map (startLetterAt (startLetter p)) := by
    have h := word_wrapperAddr p [] he
    rw [List.append_nil] at h
    rw [h]
    exact word_realProgram p e
  have e2 : ((ribbonProgram p).word (wrapperAddr p e)).map (fun t => startSeg (startLetter p) (DecoLetter.erase t)) =
      (((ribbonProgram p).word (wrapperAddr p e)).map DecoLetter.erase).map (startSeg (startLetter p)) := by
    simp [List.map_map, Function.comp_def]
  rw [map_eq_of_forall₂ hocc, e2, hw, List.map_map]
  exact List.map_congr_left fun r _ => startSeg_startLetterAt _ r

section Ports

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
  (dd : MacroState → RecipeDatum)

/-- **The labelled segments of a port are its segments in the decorated replay with the labels of their nodes**
(Lemma 14.34): the leaf occurrences of its ribbon, dualized at the `true` end. -/
theorem portLabels_eq_portSegs (p : MacroState) {q : ℕ × Bool} (hq : q.1 ∈ p.1.2.1.map Prod.fst) :
    portLabels p q =
      ((derivedDeco NT dd).portSegs p q).map fun s => ((some (nodeLabel p s.1), s.2.1, s.2.2.1) : LabelSeg) := by
  have hseg : (derivedSegs NT dd p (wrapperAddr p q.1)).map
      (fun s => ((some (nodeLabel p s.1), s.2.1, s.2.2.1) : LabelSeg)) =
        (replayRecord (startsLabelled p.strands) p.wiring q.1).map
          fun t => ((some t.2, !t.1.2, !t.1.2) : LabelSeg) := by
    rw [← occs_ribbon_labels p hq, derivedSegs_wrapperAddr]
    have hext : Ext (ribbonProgram p) (compressDeco (derivedProg dd) wrapperAddr p) := prog_eq_ribbonProgram_append dd p
    rw [← hext.occs (wrapperAddr_lt p q.1)]
    exact List.ext_getElem (by simp [occSegs]) fun i h₁ h₂ => by simp [occSegs]
  show _ = (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q).map _
  unfold portLabels portSegsAt
  cases hq2 : q.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hseg.symm
  · simp only [↓reduceIte, dualLabels, dualSegs, List.map_reverse, List.map_map]
    have h2 := congrArg (List.map LabelSeg.dual) hseg
    simp only [List.map_map] at h2
    exact congrArg List.reverse h2.symm

/-- **A segment of a port is a letter node of the decorated replay program carrying the label of the segment.** -/
theorem portSeg_label (p : MacroState) {q : ℕ × Bool} {s : ℕ × Bool × Bool × ℕ}
    (hs : s ∈ (derivedDeco NT dd).portSegs p q) :
    ∃ l, (compressDeco (derivedProg dd) wrapperAddr p).node s.1 = .letter l ∧ l.2 = nodeLabel p s.1 := by
  have hext : Ext (ribbonProgram p) (compressDeco (derivedProg dd) wrapperAddr p) := prog_eq_ribbonProgram_append dd p
  have hocc : ∀ s' ∈ derivedSegs NT dd p (wrapperAddr p q.1),
      ∃ l, (compressDeco (derivedProg dd) wrapperAddr p).node s'.1 = .letter l ∧ l.2 = nodeLabel p s'.1 := by
    intro s' hs'
    rw [derivedSegs_wrapperAddr, occSegs, List.mem_mapIdx] at hs'
    obtain ⟨k, hk, rfl⟩ := hs'
    set x := ((compressDeco (derivedProg dd) wrapperAddr p).occs (wrapperAddr p q.1))[k] with hxdef
    have hx : x ∈ (ribbonProgram p).occs (wrapperAddr p q.1) := by
      rw [← hext.occs (wrapperAddr_lt p q.1)]
      exact List.getElem_mem hk
    obtain ⟨hreal, l, hlr, hl⟩ := node_realProgram_of_occ p hx
    have hlt : x.1 < (ribbonProgram p).length := by
      rw [length_ribbonProgram]
      omega
    have hnode : (compressDeco (derivedProg dd) wrapperAddr p).node x.1 = (ribbonProgram p).node x.1 := by
      obtain ⟨extra, he⟩ := hext
      rw [he]
      exact DecoProgram.node_append _ _ hlt
    refine ⟨l, ?_, ?_⟩
    · exact hnode.trans hl
    · unfold nodeLabel
      simp only [hlt, ↓reduceIte, hlr]
  change s ∈ portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q at hs
  unfold portSegsAt at hs
  split_ifs at hs
  · simp only [dualSegs, List.mem_reverse, List.mem_map] at hs
    obtain ⟨s', hs', rfl⟩ := hs
    exact hocc s' hs'
  · exact hocc s hs

end Ports

end SymPlGH.Record.Direct
