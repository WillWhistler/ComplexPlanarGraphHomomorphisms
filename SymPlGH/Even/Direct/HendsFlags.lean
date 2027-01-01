module

public import SymPlGH.Even.Direct.Leaf.LeafHistory
public import SymPlGH.Even.Direct.Even.EvenRouteCompile
public import SymPlGH.Even.Direct.Replay.ReplayPortLabels
public import SymPlGH.Even.Direct.Replay.ReplayRespell
public import SymPlGH.Even.Direct.CompletedOwnerSegs
public import SymPlGH.Even.Direct.Replay.ReplayLengths

/-!
# The read ends of the strand starts in the drawing and in the decorated replay

Lemma 14.34 (the forward calculation: a letter at the entrance carries its start variable, a turn takes the genuine
dual, a join concatenates and a split cuts; a start reader is applied after the stored state, directly on the indicated
letter), Lemma 14.23 (a strand ends at a vacuum or at a current cup of Lemma 14.11 or Lemma 14.23; only word nodes are
shared).

The leaf occurrences of a node read only the shapes of the nodes (`DecoProgram.occs_congr_shape`), so the drawing and
its leaf-labelled program have the same leaf occurrences (`WordProgram.occs_liftWords`). The drawing reads the leaf of
a letter forward exactly when the letter has the flag of its letter node (`WordProgram.occs_liftWords_snd`,
`drawingProg_occs_snd`); the decorated replay of the starts reads it forward exactly when the letter has even turn
parity (`occs_ribbon_labels`), that is, when it has the flag of the letter of its start. So the two read ends agree at
every representative start when the leaf of every position has the flag of the letter of its start (`FlagsAgree`,
`hends_of_flagsAgree`).

The history of the leaves gives this (`flagsAgree_of_leafHistory`): replaying the starts and their leaf-labelled words
together (`replayG` on pairs), every position carries a start and the leaf of the start, the letter of the start
dualized by the turns, and the leaf of a start is its own letter node read forward. The respelled state keeps the
history of the leaves (`MacroState.LeafHistory.respelled`), so at a final state with the history of its leaves the
read ends of the representative starts of the respelled state agree in both programs (`hends_of_leafHistory`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The shapes of the nodes -/

/-- **The shape of a decorated node**: a letter node forgets its letter. -/
def DecoNode.shape : DecoNode → DecoNode
  | .letter _ => .letter ((0, false), (0, 0))
  | n => n

/-- **The leaf occurrences read only the shapes of the nodes.** -/
theorem DecoProgram.occs_congr_shape {P Q : DecoProgram} (h : ∀ i, (P.node i).shape = (Q.node i).shape) :
    ∀ i, P.occs i = Q.occs i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  have hi := h i
  rw [DecoProgram.occs, DecoProgram.occs]
  generalize P.node i = a at hi ⊢
  generalize Q.node i = b at hi ⊢
  cases a with
  | empty => cases b <;> first | rfl | exact absurd hi (by simp [DecoNode.shape])
  | letter t => cases b <;> first | rfl | exact absurd hi (by simp [DecoNode.shape])
  | cat l r =>
      cases b with
      | cat l' r' =>
          simp only [DecoNode.shape, DecoNode.cat.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          dsimp only
          congr 1
          · split_ifs with hl
            · exact ih l hl
            · rfl
          · split_ifs with hr
            · exact ih r hr
            · rfl
      | _ => exact absurd hi (by simp [DecoNode.shape])
  | dual j =>
      cases b with
      | dual j' =>
          simp only [DecoNode.shape, DecoNode.dual.injEq] at hi
          subst hi
          dsimp only
          split_ifs with hj
          · rw [ih j hj]
          · rfl
      | _ => exact absurd hi (by simp [DecoNode.shape])
  | deco g j =>
      cases b with
      | deco g' j' =>
          simp only [DecoNode.shape, DecoNode.deco.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          dsimp only
          split_ifs with hj
          · exact ih j hj
          · rfl
      | _ => exact absurd hi (by simp [DecoNode.shape])

/-- **The drawing and its leaf-labelled program have the same leaf occurrences.** -/
theorem WordProgram.occs_liftWords (ws : WordProgram) : ∀ i, (liftWords ws).occs i = (ws.leafProgram).occs i :=
  DecoProgram.occs_congr_shape fun i => by
    rw [node_liftWords, WordProgram.node_leafProgram]
    cases ws.getD i .empty <;> rfl

/-! ## The flags of the leaves -/

/-- The flag of a letter node of a word program; `false` at any other node. -/
def WordProgram.letterFlag (ws : WordProgram) (a : ℕ) : Bool :=
  match ws.getD a .empty with
  | .letter _ b => b
  | _ => false

/-- The letter flag of a letter node is its flag. -/
theorem WordProgram.letterFlag_of_getD {ws : WordProgram} {a x : ℕ} {b : Bool} (h : ws.getD a .empty = .letter x b) :
    ws.letterFlag a = b := by
  unfold WordProgram.letterFlag
  rw [h]

/-- **The flag of the leaf of a letter position of the drawing.** -/
def leafFlag (p : MacroState) (x : StrandStart) : Bool :=
  (((p.1.leafWord x.1)[x.2]?).map fun t => p.1.1.letterFlag t.2.1).getD false

/-- **The leaves of the drawing have the flags of the letters of their starts** (Lemma 14.34): at every letter position
of the drawing carrying the label of a start, the letter node of the position has the flag of the letter of the
start. -/
def FlagsAgree (p : MacroState) : Prop :=
  ∀ x ∈ drawingPositions p.1, ∀ l, positionLabel p x = some l → leafFlag p x = (startLetter p l).2

/-! ## The read ends in the drawing -/

private theorem forall₂_imp_of_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ a ∈ l₁, ∀ b, R a b → S a b) → List.Forall₂ S l₁ l₂
  | _, _, List.Forall₂.nil, _ => List.Forall₂.nil
  | _ :: _, _ :: _, List.Forall₂.cons h t, H =>
      List.Forall₂.cons (H _ List.mem_cons_self _ h)
        (forall₂_imp_of_mem t fun a ha b hb => H a (List.mem_cons_of_mem _ ha) b hb)

private alias map_eq_of_forall₂' := SymPlGH.Record.Direct.map_eq_of_forall₂

/-- **The drawing reads a leaf forward exactly when the letter has the flag of its letter node** (Lemma 14.23). -/
theorem WordProgram.occs_liftWords_snd (ws : WordProgram) (a : ℕ) :
    ((liftWords ws).occs a).map Prod.snd = (ws.leafWord a).map fun t => t.1.2 == ws.letterFlag t.2.1 := by
  rw [ws.occs_liftWords a]
  have hF := forall₂_occs_word (WordProgram.plain_leafProgram ws) a
  unfold WordProgram.leafWord
  rw [List.map_map]
  refine map_eq_of_forall₂' (forall₂_imp_of_mem hF fun x hx t ht => ?_)
  obtain ⟨-, l, hl⟩ := DecoProgram.occs_letter _ a x hx
  have hnode := WordProgram.node_leafProgram ws x.1
  rw [hl] at hnode
  generalize hg : ws.getD x.1 .empty = n at hnode
  cases n with
  | letter c b =>
      simp only [liftWordNode, DecoNode.labelAt, DecoNode.letter.injEq] at hnode
      subst hnode
      have hflag : ws.letterFlag x.1 = b := WordProgram.letterFlag_of_getD hg
      unfold decoWordAt at ht
      rw [word_of_node_letter hl] at ht
      cases hx2 : x.2
      · simp only [hx2, Bool.false_eq_true, ↓reduceIte, List.reverse_singleton, List.map_cons, List.map_nil,
          List.cons.injEq, and_true] at ht
        subst ht
        simp [DecoLetter.erase, DecoLetter.dual, hflag]
      · simp only [hx2, ↓reduceIte, List.cons.injEq, and_true] at ht
        subst ht
        simp [DecoLetter.erase, hflag]
  | empty => simp [liftWordNode, DecoNode.labelAt] at hnode
  | cat _ _ => simp [liftWordNode, DecoNode.labelAt] at hnode
  | dual _ => simp [liftWordNode, DecoNode.labelAt] at hnode

/-- **The read ends of a ribbon in the drawing**: the drawing reads the leaf of each letter of a ribbon forward exactly
when the letter has the flag of its letter node. -/
theorem drawingProg_occs_snd (p : MacroState) {e : ℕ} (ha : (p.1.2.1.lookup e).getD 0 < p.1.1.length) :
    ((drawingProg p).occs (drawingAddr p e)).map Prod.snd =
      (p.1.leafWord e).map fun t => t.1.2 == p.1.1.letterFlag t.2.1 := by
  have hd : drawingAddr p e = (p.1.2.1.lookup e).getD 0 := min_eq_left ha.le
  have hlen : (p.1.2.1.lookup e).getD 0 < (liftWords p.1.1).length := by simpa [liftWords] using ha
  rw [hd, drawingProg, liftWords, List.map_append, ← liftWords, DecoProgram.occs_append _ _ _ hlen,
    WordProgram.occs_liftWords_snd]
  rfl

/-! ## The read ends of the representative starts -/

/-- **The read ends of the representative starts agree in the decorated replay and in the drawing** (Lemma 14.34), when
the leaf of every position has the flag of the letter of its start and the replay from the words of the starts
reproduces the ribbons. -/
theorem hends_of_flagsAgree {q : MacroState} (haddr : ∀ r ∈ q.1.2.1, r.2 < q.1.1.length) (hist : q.StartsHistory)
    (hF : FlagsAgree q) :
    ∀ s ∈ labelStarts q, (((ribbonProgram q).occs (wrapperAddr q s.1))[s.2]?).map Prod.snd =
      (((drawingProg q).occs (drawingAddr q s.1))[s.2]?).map Prod.snd := by
  intro s hs
  obtain ⟨W, hW₀, hrep⟩ := hist
  have hW : q.StartsOf W := hW₀
  have hsD : s ∈ drawingStarts q := labelStarts_mem hs
  obtain ⟨l, -, hl⟩ := labelStarts_label hs
  obtain ⟨he, hk⟩ := mem_drawingPositions_iff.mp hsD
  set D := replayRecord (startsLabelled q.strands) q.wiring s.1 with hD
  have hlenD : D.length = (macroWord q.1 s.1).length := by
    rw [hD, MacroState.StartsOf.replay_length hW q.wiring s.1, ← hrep s.1 he, List.length_map]
  obtain ⟨d, hd⟩ : ∃ d, D[s.2]? = some d := ⟨D[s.2]'(by omega), List.getElem?_eq_getElem _⟩
  have hdl : d.2 = l := by
    have h0 := hl
    unfold positionLabel at h0
    rw [← hD, hd] at h0
    simpa using h0
  -- the decorated replay reads the letter forward exactly when its turn parity is even
  have hL : (((ribbonProgram q).occs (wrapperAddr q s.1))[s.2]?).map Prod.snd = some (!d.1.2) := by
    have h1 := congrArg (fun z : List LabelSeg => (z[s.2]?).map fun u => u.2.1) (occs_ribbon_labels q he)
    simp only [List.getElem?_map, Option.map_map] at h1
    rw [← hD, hd] at h1
    simpa [Function.comp_def] using h1
  -- the letter of the drawing at the start
  have hw : (macroWord q.1 s.1)[s.2]? = some (startLetterAt (startLetter q) d).1 := by
    rw [← hrep s.1 he, ← replay_startLetter hW hrep he]
    simp [List.getElem?_map, ← hD, hd]
  -- the drawing reads the letter forward exactly when it has the flag of its letter node
  obtain ⟨a, ha⟩ := lookup_isSome he
  have hlt : (q.1.2.1.lookup s.1).getD 0 < q.1.1.length := by
    rw [ha, Option.getD_some]
    exact haddr _ (mem_of_lookup ha)
  have hR : (((drawingProg q).occs (drawingAddr q s.1))[s.2]?).map Prod.snd =
      ((q.1.leafWord s.1)[s.2]?).map fun t => t.1.2 == q.1.1.letterFlag t.2.1 := by
    have h3 := congrArg (fun z : List Bool => z[s.2]?) (drawingProg_occs_snd q hlt)
    simpa [List.getElem?_map] using h3
  have hlenL : (q.1.leafWord s.1).length = (macroWord q.1 s.1).length := by
    rw [← Macro.map_fst_leafWord, List.length_map]
  obtain ⟨t, ht⟩ : ∃ t, (q.1.leafWord s.1)[s.2]? = some t := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have htl : t.1 = (startLetterAt (startLetter q) d).1 := by
    have h4 := congrArg (fun z : Word => z[s.2]?) (Macro.map_fst_leafWord q.1 s.1)
    simp only [List.getElem?_map, ht, hw, Option.map_some] at h4
    exact Option.some.inj h4
  have hflag : q.1.1.letterFlag t.2.1 = (startLetter q l).2 := by
    have h5 := hF s hsD l hl
    unfold leafFlag at h5
    rw [ht] at h5
    simpa using h5
  rw [hL, hR, ht, Option.map_some]
  congr 1
  rw [hflag, htl, ← hdl]
  obtain ⟨⟨x, b⟩, st⟩ := d
  cases b <;> simp [startLetterAt, Letter.dual]

/-! ## The flags from the history of the leaves -/

/-- **The letters of a replay depend only on the letters of the initial words.** -/
theorem replayRecord_letters_congr {L L' : ℕ → LabelledWord} (h : ∀ e, (L e).map Prod.fst = (L' e).map Prod.fst)
    (record : List WiringEvent) (e : ℕ) :
    (replayRecord L record e).map Prod.fst = (replayRecord L' record e).map Prod.fst := by
  have key : ∀ M : ℕ → LabelledWord, (replayRecord M record e).map Prod.fst =
      replayG Letter.dual id (fun e => (M e).map Prod.fst) record e := fun M => by
    rw [replayRecord_eq_replayG, replayG_map Prod.fst (dualA := dualLabelled) (passA := id) (dualB := Letter.dual)
      (passB := id) (fun _ => rfl) (fun _ => rfl)]
  rw [key L, key L', funext h]

/-- **The leaf of every position has the flag of the letter of its start** (Lemma 14.34), at a state with the history of
its leaves whose ribbons carry old letters: replaying the starts and their leaf-labelled words together, every position
carries a start and the leaf of that start, the letter of the start dualized by the turns, and the leaf of a start is
its own letter node read forward. -/
theorem flagsAgree_of_leafHistory {oldLetters : List ℕ} {p : MacroState} (h : p.LeafHistory oldLetters)
    (hold : ∀ e ∈ p.1.2.1.map Prod.fst, ∀ a ∈ macroWord p.1 e, a.1 ∈ oldLetters) : FlagsAgree p := by
  obtain ⟨L₀, starts, fw, hrep⟩ := h
  set W : ℕ → Word := fun e => (L₀ e).map Prod.fst with hWdef
  -- the history of the letters
  have hist : ∀ e ∈ p.1.2.1.map Prod.fst,
      (replayRecord (entranceLabel W) p.wiring e).map Prod.fst = macroWord p.1 e := by
    intro e he
    rw [replayRecord_letters_congr (L' := L₀) (fun e => entranceLabel_words W e) p.wiring e, hrep e he (hold e he),
      Macro.map_fst_leafWord]
  -- the starts and the leaf-labelled words have one length on every name
  have hlen : ∀ e, (startsLabelled p.strands e).length = (L₀ e).length := by
    intro e
    have h0 := congrArg List.length (starts e)
    simp only [List.length_map, entranceLabel, List.length_finRange] at h0
    simpa [hWdef] using h0
  -- pairs of a letter of the replay of the starts and a leaf-labelled letter, with their invariant
  let dualP : (Letter × StrandStart) × (Letter × (ℕ × ℕ)) → (Letter × StrandStart) × (Letter × (ℕ × ℕ)) :=
    fun z => (dualLabelled z.1, dualLabelled z.2)
  let Q : (Letter × StrandStart) × (Letter × (ℕ × ℕ)) → Prop := fun z =>
    p.1.1.getD z.2.2.1 .empty = .letter (wordLetter W z.1.2).1 (wordLetter W z.1.2).2 ∧
      z.2.1 = if z.1.1.2 then Letter.dual (wordLetter W z.1.2) else wordLetter W z.1.2
  have hQd : ∀ z, Q z → Q (dualP z) := by
    intro z ⟨h₁, h₂⟩
    refine ⟨h₁, ?_⟩
    show Letter.dual z.2.1 = if !z.1.1.2 then Letter.dual (wordLetter W z.1.2) else wordLetter W z.1.2
    rw [h₂]
    cases z.1.1.2 <;> simp [Letter.dual_dual]
  let Z : ℕ → List ((Letter × StrandStart) × (Letter × (ℕ × ℕ))) := fun e =>
    (startsLabelled p.strands e).zip (L₀ e)
  have hZ : ∀ e, ∀ z ∈ Z e, Q z := by
    intro e z hz
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
    have hj₁ : j < (startsLabelled p.strands e).length := by simp [Z] at hj; omega
    have hj₂ : j < (L₀ e).length := by simp [Z] at hj; omega
    simp only [Z, List.getElem_zip]
    have hlab : ((startsLabelled p.strands e)[j]).2 = (e, j) := by
      have h0 : (startsLabelled p.strands e).map Prod.snd = (entranceLabel W e).map Prod.snd := starts e
      rw [entranceLabel_snd] at h0
      have h1 := congrArg (fun z : List StrandStart => z[j]?) h0
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj₁, Option.map_some,
        List.getElem?_range (show j < (W e).length by simp [hWdef]; omega)] at h1
      exact Option.some.inj h1
    have hlet : ((startsLabelled p.strands e)[j]).1 = ((0 : ℕ), false) := by
      simp [startsLabelled]
    have hwl : wordLetter W (e, j) = ((L₀ e)[j]).1 := by
      simp [wordLetter, hWdef, List.getElem?_map, List.getElem?_eq_getElem hj₂]
    show p.1.1.getD ((L₀ e)[j]).2.1 .empty =
        .letter (wordLetter W ((startsLabelled p.strands e)[j]).2).1
          (wordLetter W ((startsLabelled p.strands e)[j]).2).2 ∧
      ((L₀ e)[j]).1 = if ((startsLabelled p.strands e)[j]).1.2 then
        Letter.dual (wordLetter W ((startsLabelled p.strands e)[j]).2)
        else wordLetter W ((startsLabelled p.strands e)[j]).2
    rw [hlab, hlet, hwl]
    exact ⟨fw e _ (List.getElem_mem hj₂), by simp⟩
  -- every pair of the replay satisfies the invariant
  let S := {z : (Letter × StrandStart) × (Letter × (ℕ × ℕ)) // Q z}
  let dualS : S → S := fun z => ⟨dualP z.1, hQd z.1 z.2⟩
  let Z' : ℕ → List S := fun e => (Z e).attach.map fun z => ⟨z.1, hZ e z.1 z.2⟩
  have hZ' : (fun e => (Z' e).map Subtype.val) = Z := by
    funext e
    show ((Z e).attach.map fun z => (⟨z.1, hZ e z.1 z.2⟩ : S)).map Subtype.val = Z e
    rw [List.map_map]
    exact List.attach_map_subtype_val (Z e)
  have hall : ∀ e, ∀ z ∈ replayG dualP id Z p.wiring e, Q z := by
    intro e z hz
    have hm := replayG_map (Subtype.val : S → _) (dualA := dualS) (passA := id) (dualB := dualP) (passB := id)
      (fun _ => rfl) (fun _ => rfl) Z' p.wiring
    rw [hZ'] at hm
    rw [hm] at hz
    obtain ⟨z', -, rfl⟩ := List.mem_map.mp hz
    exact z'.2
  -- the two projections of the replay of the pairs
  have hfst : ∀ e, (replayG dualP id Z p.wiring e).map Prod.fst =
      replayRecord (startsLabelled p.strands) p.wiring e := by
    intro e
    have hm := replayG_map Prod.fst (dualA := dualP) (passA := id) (dualB := dualLabelled) (passB := id)
      (fun _ => rfl) (fun _ => rfl) Z p.wiring
    have hz : (fun e => (Z e).map Prod.fst) = startsLabelled p.strands := by
      funext e
      exact List.map_fst_zip (le_of_eq (hlen e))
    rw [hz] at hm
    rw [replayRecord_eq_replayG, hm]
  have hsnd : ∀ e, (replayG dualP id Z p.wiring e).map Prod.snd = replayRecord L₀ p.wiring e := by
    intro e
    have hm := replayG_map Prod.snd (dualA := dualP) (passA := id) (dualB := dualLabelled) (passB := id)
      (fun _ => rfl) (fun _ => rfl) Z p.wiring
    have hz : (fun e => (Z e).map Prod.snd) = L₀ := by
      funext e
      exact List.map_snd_zip (le_of_eq (hlen e).symm)
    rw [hz] at hm
    rw [replayRecord_eq_replayG, hm]
  -- the flag of the leaf at a position
  intro x hx l hl
  obtain ⟨he, hk⟩ := mem_drawingPositions_iff.mp hx
  set R := replayG dualP id Z p.wiring x.1 with hR
  have hRl : R.map Prod.snd = p.1.leafWord x.1 := by rw [hR, hsnd, hrep x.1 he (hold x.1 he)]
  have hlenR : x.2 < R.length := by
    have h1 := congrArg List.length hRl
    have h2 : (p.1.leafWord x.1).length = (macroWord p.1 x.1).length := by
      rw [← Macro.map_fst_leafWord, List.length_map]
    rw [List.length_map] at h1
    omega
  have hQz := hall x.1 R[x.2] (List.getElem_mem hlenR)
  have hpos : positionLabel p x = some (R[x.2]).1.2 := by
    unfold positionLabel
    rw [← hfst, List.getElem?_map, List.getElem?_eq_getElem hlenR]
    rfl
  have hzl : (R[x.2]).1.2 = l := Option.some.inj (hpos.symm.trans hl)
  have hleaf : (p.1.leafWord x.1)[x.2]? = some (R[x.2]).2 := by
    rw [← hRl, List.getElem?_map, List.getElem?_eq_getElem hlenR]
    rfl
  -- the letter of the start
  obtain ⟨r, hr⟩ : ∃ r, labelPos p l = some r := by
    have hsome : ((drawingStarts p).find? fun r => decide (positionLabel p r = some l)).isSome :=
      List.find?_isSome.mpr ⟨x, hx, decide_eq_true hl⟩
    exact Option.isSome_iff_exists.mp hsome
  have hsl : startLetter p l = wordLetter W l := startLetter_eq starts hist hr
  unfold leafFlag
  rw [hleaf, Option.map_some, Option.getD_some, hsl, ← hzl,
    WordProgram.letterFlag_of_getD hQz.1]

/-! ## The respelled final state -/

/-- **The respelled state keeps the history of the leaves**: its program extends the program, and its ribbons, rows
and record are those of the state. -/
theorem MacroState.LeafHistory.respelled {oldLetters : List ℕ} {p : MacroState}
    (haddr : ∀ r ∈ p.1.2.1, r.2 < p.1.1.length) (h : p.LeafHistory oldLetters) :
    (respellState p).LeafHistory oldLetters := by
  obtain ⟨L₀, starts, fw, hrep⟩ := h
  refine ⟨L₀, starts, fw.of_prefix (respellState_words p), fun e he hold => ?_⟩
  have he' : e ∈ p.1.2.1.map Prod.fst := he
  rw [respellState_macroWord p haddr e] at hold
  obtain ⟨a, ha⟩ := lookup_isSome he'
  obtain ⟨extra, hx⟩ := respellState_words p
  have hlt : (p.1.2.1.lookup e).getD 0 < p.1.1.length := by
    rw [ha, Option.getD_some]
    exact haddr _ (mem_of_lookup ha)
  show replayRecord L₀ p.wiring e = (respellState p).1.leafWord e
  rw [hrep e he' hold, Macro.leafWord_of_address extra hx rfl hlt]

/-- **At a final state with the history of its leaves, the read ends of the representative starts of the respelled
state agree in the decorated replay and in the drawing** (Lemma 14.34). -/
theorem hends_of_leafHistory {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {p : MacroState}
    (hT : TerminalState T p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (hL : p.LeafHistory T.oldLetters) :
    ∀ s ∈ labelStarts (respellState p),
      (((ribbonProgram (respellState p)).occs (wrapperAddr (respellState p) s.1))[s.2]?).map Prod.snd =
        (((drawingProg (respellState p)).occs (drawingAddr (respellState p) s.1))[s.2]?).map Prod.snd := by
  have hT' := respellState_terminal T p hT hprobes
  exact hends_of_flagsAgree hT'.wellFormed.addresses hT'.history
    (flagsAgree_of_leafHistory (hL.respelled hT.wellFormed.addresses) hT'.oldLetters)

end SymPlGH.Record.Direct
