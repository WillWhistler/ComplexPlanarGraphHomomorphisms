module

public import SymPlGH.Even.Direct.Replay.ReplayDecoSorts
public import SymPlGH.Even.Direct.ReadEndCuts

/-!
# The ranks of the decorated replay

Lemma 14.36, Lemmas 14.23 and 14.34.

The run `i` of a port of the decorated replay is a letter of its ribbon (`runLetter`), and its segment is that letter
read at the port, with the rank of the letter (`portSegs_getElem?`). The ranks separate the letters of the ribbons
(`ribbonRank_inj`), and the two ends of a ribbon read every letter in opposite directions, so the segments of the ports
of a node are distinct when its ports are (`derivedDeco_portsNodup`). Under the laws of the recipes, a frame of a
leaving member of an owner is the entering run of a letter one passage behind (`Behind`); when the passages have no
cycle, the rank goes down along every passage (`ribbonRank_lt`), so the frames of a leaving member are entering runs of
smaller rank (`derivedDeco_passage`). With these, the decorated replay of a recipe datum holds its statements when the
datum holds its laws (`derivedDeco_laws`), in particular at the chosen datum (`replayDecoOf_laws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Letters

variable (dd : MacroState → RecipeDatum)

/-- The word at the address `0` of the program of the decorated replay is empty. -/
theorem word_compressDeco_zero (p : MacroState) : (compressDeco (derivedProg dd) wrapperAddr p).word 0 = [] := by
  obtain ⟨extra, h⟩ := prog_eq_ribbonProgram_append dd p
  have h0 : 0 < (realProgram p).length := by
    rw [length_realProgram]
    exact (good_labelTable p).ne
  rw [h, DecoProgram.word_append _ _ (by rw [length_ribbonProgram]; omega), ribbonProgram,
    DecoProgram.word_append _ _ h0, word_realProgram_zero]

/-- The address `0` of the program of the decorated replay has no leaf occurrence. -/
theorem occs_compressDeco_zero (p : MacroState) : (compressDeco (derivedProg dd) wrapperAddr p).occs 0 = [] := by
  rcases h : (compressDeco (derivedProg dd) wrapperAddr p).occs 0 with _ | ⟨x, l⟩
  · rfl
  · obtain ⟨hx0, t, ht⟩ := DecoProgram.occs_letter _ 0 x (by rw [h]; simp)
    rw [show x.1 = 0 by omega] at ht
    have hw := word_of_node_letter ht
    rw [word_compressDeco_zero dd p] at hw
    simp at hw

/-- A port off the ribbons has no letter. -/
theorem ribbonLen_eq_zero (p : MacroState) {e : ℕ} (he : e ∉ p.1.2.1.map Prod.fst) : ribbonLen dd p e = 0 := by
  have h0 : wrapperAddr p e = 0 := by simp only [wrapperAddr, he, ↓reduceIte]
  unfold ribbonLen
  rw [h0, occs_compressDeco_zero dd p]
  rfl

/-- The ribbon of the wrapper address of a ribbon is the ribbon. -/
theorem ribbonOf_wrapperAddr (p : MacroState) {e : ℕ} (he : e ∈ p.1.2.1.map Prod.fst) :
    ribbonOf p (wrapperAddr p e) = e := by
  simp only [ribbonOf, wrapperAddr, he, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem he), List.getElem_idxOf]

/-- The letter of a run of a port is a letter of the ribbons. -/
theorem runLetter_mem (p : MacroState) {q : ℕ × Bool} {i : ℕ} (hrib : q.1 ∈ p.1.2.1.map Prod.fst)
    (hi : i < ribbonLen dd p q.1) : runLetter dd p q i ∈ ribbonLetters dd p := by
  unfold runLetter
  refine List.mem_flatMap.mpr ⟨q.1, hrib, List.mem_map.mpr ⟨_, List.mem_range.mpr ?_, rfl⟩⟩
  split_ifs <;> omega

/-- Distinct runs of a port hold distinct letters. -/
theorem runLetter_inj (p : MacroState) {q : ℕ × Bool} {i i' : ℕ} (hi : i < ribbonLen dd p q.1)
    (hi' : i' < ribbonLen dd p q.1) (h : runLetter dd p q i = runLetter dd p q i') : i = i' := by
  have h2 := congrArg Prod.snd h
  simp only [runLetter] at h2
  split_ifs at h2 <;> omega

/-- **A run leaves its node** when its letter, read at the port, is read in its own orientation. -/
theorem runLeaves_eq (p : MacroState) (q : ℕ × Bool) (i : ℕ) :
    runLeaves dd p q i = (q.2 ^^ (((compressDeco (derivedProg dd) wrapperAddr p).occs (wrapperAddr p q.1)).getD
      (runLetter dd p q i).2 (0, false)).2) := by
  rcases q with ⟨e, _ | _⟩ <;> simp [runLeaves, runLetter]

end Letters

section Ranks

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
  (dd : MacroState → RecipeDatum)

/-- The segments of a port are one for every letter of its ribbon. -/
theorem length_portSegs_derived (p : MacroState) (q : ℕ × Bool) :
    (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q).length = ribbonLen dd p q.1 := by
  rw [length_portSegsAt, derivedSegs_wrapperAddr, length_occSegs]
  rfl

/-- There is one derived segment per letter of the ribbon. -/
theorem length_segsOf_derived (p : MacroState) (e : ℕ) :
    ((derivedDeco NT dd).segsOf p e).length = ribbonLen dd p e := by
  show (segPairs (derivedSegs NT dd p (wrapperAddr p e))).length = _
  rw [segPairs, List.length_map, derivedSegs_wrapperAddr, length_occSegs]
  rfl

/-- **The segment of a run**: the run `i` of the port `q` is a letter of a ribbon, and its segment is read in the
direction of the run, with the rank of its letter. -/
theorem portSegs_getElem? (p : MacroState) (q : ℕ × Bool) {i : ℕ} {s : ℕ × Bool × Bool × ℕ}
    (hs : (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q)[i]? = some s) :
    q.1 ∈ p.1.2.1.map Prod.fst ∧ i < ribbonLen dd p q.1 ∧ s.2.1 = runLeaves dd p q i ∧
      s.2.2.1 = runLeaves dd p q i ∧ s.2.2.2 = ribbonRank NT dd p (runLetter dd p q i) := by
  have hi : i < ribbonLen dd p q.1 := by
    rw [← length_portSegs_derived NT dd p q]
    exact (List.getElem?_eq_some_iff.mp hs).1
  have hrib : q.1 ∈ p.1.2.1.map Prod.fst := by
    by_contra hc
    rw [ribbonLen_eq_zero dd p hc] at hi
    omega
  refine ⟨hrib, hi, ?_⟩
  unfold portSegsAt at hs
  rw [derivedSegs_wrapperAddr, ribbonOf_wrapperAddr p hrib] at hs
  unfold runLeaves runLetter
  by_cases hq : q.2 = true
  · have hlen : (occSegs (compressDeco (derivedProg dd) wrapperAddr p) (wrapperAddr p q.1)
        fun j => ribbonRank NT dd p (q.1, j)).length = ribbonLen dd p q.1 := length_occSegs _ _ _
    simp only [hq, ↓reduceIte, dualSegs] at hs ⊢
    rw [List.getElem?_reverse (by rw [List.length_map, hlen]; exact hi), List.getElem?_map, List.length_map, hlen,
      occSegs, List.getElem?_mapIdx] at hs
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hy
    simp [List.getD_eq_getElem?_getD, hx]
  · simp only [hq, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    rw [occSegs, List.getElem?_mapIdx] at hs
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hs
    simp [List.getD_eq_getElem?_getD, hx]

/-- **The ranks separate the letters of the ribbons.** -/
theorem ribbonRank_inj (p : MacroState) {x y : ℕ × ℕ} (hx : x ∈ ribbonLetters dd p) (hy : y ∈ ribbonLetters dd p)
    (h : ribbonRank NT dd p x = ribbonRank NT dd p y) : x = y := by
  unfold ribbonRank at h
  split_ifs at h with hac
  · exact RelDepth.rank_inj _ _ _ hx hy h
  · have h1 : (ribbonLetters dd p).idxOf x = (ribbonLetters dd p).idxOf y := by omega
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hx), ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)]
    simp only [h1]

/-- The segments of a port are distinct. -/
theorem portSegs_nodup (p : MacroState) (q : ℕ × Bool) :
    (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q).Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hj heq
  obtain ⟨s, hs⟩ : ∃ s, (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q)[i]? = some s :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [hs] at heq
  obtain ⟨hrib, hi, -, -, hr⟩ := portSegs_getElem? NT dd p q hs
  obtain ⟨-, hj', -, -, hr'⟩ := portSegs_getElem? NT dd p q heq.symm
  have := runLetter_inj dd p hi hj' (ribbonRank_inj NT dd p (runLetter_mem dd p hrib hi)
    (runLetter_mem dd p hrib hj') (hr.symm.trans hr'))
  omega

/-- **Distinct ports have no segment in common**: a letter has one rank, and the two ends of its ribbon read it in
opposite directions. -/
theorem portSegs_disjoint (p : MacroState) {q q' : ℕ × Bool} (hne : q ≠ q') :
    (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q).Disjoint
      (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q') := by
  intro s hs hs'
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
  obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.mp hs'
  obtain ⟨hrib, hlt, -, hl, hr⟩ := portSegs_getElem? NT dd p q hi
  obtain ⟨hrib', hlt', -, hl', hr'⟩ := portSegs_getElem? NT dd p q' hi'
  have heq := ribbonRank_inj NT dd p (runLetter_mem dd p hrib hlt) (runLetter_mem dd p hrib' hlt')
    (hr.symm.trans hr')
  have hll : runLeaves dd p q i = runLeaves dd p q' i' := hl.symm.trans hl'
  rw [runLeaves_eq, runLeaves_eq, ← heq, show q'.1 = q.1 from (congrArg Prod.fst heq).symm] at hll
  have h1 : (runLetter dd p q i).1 = (runLetter dd p q' i').1 := congrArg Prod.fst heq
  exact hne (Prod.ext h1 (Bool.xor_left_inj.mp hll))

/-- **The segments of the ports of a node are distinct** when its ports are. -/
theorem derivedDeco_portsNodup (p : MacroState) (hports : (p.1.2.2.flatMap Prod.snd).Nodup) :
    ∀ v ∈ p.1.2.2, (v.2.flatMap (portSegsAt (derivedSegs NT dd p) (wrapperAddr p))).Nodup := by
  intro v hv
  have hvn : v.2.Nodup := (List.nodup_flatMap.mp hports).1 v hv
  refine List.nodup_flatMap.mpr ⟨fun q _ => portSegs_nodup NT dd p q, ?_⟩
  exact List.Pairwise.imp_of_mem (fun _ _ hne => portSegs_disjoint NT dd p hne) hvn

/-- **The rank goes down along a passage** when the passages have no cycle. -/
theorem ribbonRank_lt (p : MacroState) (hac : PassagesAcyclic NT dd p) {x y : ℕ × ℕ} (hy : y ∈ ribbonLetters dd p)
    (h : Behind NT dd p x y) : ribbonRank NT dd p y < ribbonRank NT dd p x := by
  unfold ribbonRank
  simp only [hac, ↓reduceDIte]
  exact RelDepth.rank_lt _ _ _ ⟨hy, h⟩

/-- The run index of a run among the segments of the ports of a row is its place among the runs. -/
theorem runIndex_eq_runPos (p : MacroState) (row : List (ℕ × Bool)) (k i : ℕ) :
    ((row.take k).map fun a => (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) a).length).sum + i =
      runPos dd p row k i := by
  unfold runPos
  congr 2
  exact List.map_congr_left fun a _ => length_portSegs_derived NT dd p a

/-- The run index of the derived segments is the run position. -/
theorem runIndex_segsOf (p : MacroState) (row : List (ℕ × Bool)) (k i : ℕ) :
    runIndex ((derivedDeco NT dd).segsOf p) row k i = runPos dd p row k i := by
  unfold runIndex runPos
  congr 2
  exact List.map_congr_left fun a _ => length_segsOf_derived NT dd p a.1

/-- The rank of a run is that of its segment. -/
theorem rrOf_derived (p : MacroState) {q : ℕ × Bool} {i : ℕ} {s : ℕ × Bool × Bool × ℕ}
    (hs : ((derivedDeco NT dd).portSegs p q)[i]? = some s) : (derivedDeco NT dd).rrOf p q i = s.2.2.2 := by
  unfold ReplayDeco.rrOf
  rw [hs]
  rfl

/-- **The run of a read letter enters at the port of its reader** (`DecoReadEnd`, Lemma 14.34): the reader sits at the
end given by the orientation of the leaf occurrence of its letter, where the segment of that letter enters. -/
theorem derivedDeco_readEnd (p : MacroState) : (derivedDeco NT dd).DecoReadEnd p := by
  intro st hst s hs
  have hstarts : ∀ s ∈ labelStarts p, wrapperAddr p s.1 < (derivedProg dd p).length :=
    fun s _ => wrapperAddr_lt_derivedProg dd p s.1
  have hone : ((compressDeco (derivedProg dd) wrapperAddr p).word st.2.2.1).length = 1 := by
    obtain ⟨l, -, hw⟩ := labels_startPiece dd p st hst
    simpa using congrArg List.length hw
  obtain ⟨x, hx, hend⟩ := readEnd_startPieces (derivedProg dd) wrapperAddr p hstarts st hst hone
  have hk : st.1.2 < ribbonLen dd p st.1.1 := (List.getElem?_eq_some_iff.mp hx).1
  have hlen : (derivedSegs NT dd p (wrapperAddr p st.1.1)).length = ribbonLen dd p st.1.1 := by
    rw [derivedSegs_wrapperAddr, length_occSegs]
    rfl
  have hx' : ((compressDeco (derivedProg dd) wrapperAddr p).occs (wrapperAddr p st.1.1)).getD st.1.2 (0, false) =
      x := by
    rw [List.getD_eq_getElem?_getD, hx]
    rfl
  change (portSegsAt (derivedSegs NT dd p) (wrapperAddr p)
    (readPort (readEnd (compressDeco (derivedProg dd) wrapperAddr p)) st))[if readEnd (compressDeco (derivedProg dd)
      wrapperAddr p) st.2.2.1 then (derivedSegs NT dd p (wrapperAddr p st.1.1)).length - 1 - st.1.2
      else st.1.2]? = some s at hs
  obtain ⟨-, -, -, hleave, -⟩ := portSegs_getElem? NT dd p _ hs
  rw [hleave]
  unfold runLeaves readPort
  rw [hend, hlen]
  cases hc : x.2
  · simp only [Bool.false_eq_true, ↓reduceIte, hx', hc]
  · simp only [↓reduceIte, show ribbonLen dd p st.1.1 - 1 - (ribbonLen dd p st.1.1 - 1 - st.1.2) = st.1.2 by omega,
      hx', hc, Bool.not_true]

/-- **The segment of a run is the occurrence of its letter**, read at the port. -/
theorem portSegs_fst (p : MacroState) (q : ℕ × Bool) {i : ℕ} {s : ℕ × Bool × Bool × ℕ}
    (hs : (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q)[i]? = some s) :
    ((compressDeco (derivedProg dd) wrapperAddr p).occs (wrapperAddr p q.1))[(runLetter dd p q i).2]?.map Prod.fst =
      some s.1 := by
  have hi : i < ribbonLen dd p q.1 := by
    rw [← length_portSegs_derived NT dd p q]
    exact (List.getElem?_eq_some_iff.mp hs).1
  unfold portSegsAt at hs
  rw [derivedSegs_wrapperAddr] at hs
  unfold runLetter
  by_cases hq : q.2 = true
  · have hlen : (occSegs (compressDeco (derivedProg dd) wrapperAddr p) (wrapperAddr p q.1)
        fun j => ribbonRank NT dd p (ribbonOf p (wrapperAddr p q.1), j)).length = ribbonLen dd p q.1 :=
      length_occSegs _ _ _
    simp only [hq, ↓reduceIte, dualSegs] at hs ⊢
    rw [List.getElem?_reverse (by rw [List.length_map, hlen]; exact hi), List.getElem?_map, List.length_map, hlen,
      occSegs, List.getElem?_mapIdx] at hs
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hy
    simp [hx]
  · simp only [hq, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    rw [occSegs, List.getElem?_mapIdx] at hs
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hs
    simp [hx]

/-- **The segments of a ribbon are single letters.** -/
theorem letter_derivedSegs (p : MacroState) (e : ℕ) :
    ∀ s ∈ derivedSegs NT dd p (wrapperAddr p e),
      ∃ l, (compressDeco (derivedProg dd) wrapperAddr p).node s.1 = .letter l := by
  intro s hs
  rw [derivedSegs_wrapperAddr, occSegs, List.mem_mapIdx] at hs
  obtain ⟨k, hk, rfl⟩ := hs
  obtain ⟨-, l, hl⟩ := DecoProgram.occs_letter _ _ _ (List.getElem_mem hk)
  exact ⟨l, hl⟩

/-- **The segments of a port are single letters.** -/
theorem letter_portSegs (p : MacroState) (q : ℕ × Bool) :
    ∀ s ∈ portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q,
      ∃ l, (compressDeco (derivedProg dd) wrapperAddr p).node s.1 = .letter l := by
  intro s hs
  unfold portSegsAt at hs
  split_ifs at hs
  · simp only [dualSegs, List.mem_reverse, List.mem_map] at hs
    obtain ⟨s', hs', rfl⟩ := hs
    exact letter_derivedSegs NT dd p q.1 s' hs'
  · exact letter_derivedSegs NT dd p q.1 s hs

/-- **The entering read runs are read** (`DecoReadRuns`, Lemma 14.34): the run of a representative start entering at a
port is one letter occurrence of its ribbon; the reader of the start sits at that port, where the occurrence enters,
and reads the letter at its place, with the label of the letter piece of the start. -/
theorem derivedDeco_readRuns (p : MacroState) : (derivedDeco NT dd).DecoReadRuns p := by
  intro v _ q _ i hi hent hrd
  set P := compressDeco (derivedProg dd) wrapperAddr p with hP
  have hstarts : ∀ s ∈ labelStarts p, wrapperAddr p s.1 < (derivedProg dd p).length :=
    fun s _ => wrapperAddr_lt_derivedProg dd p s.1
  obtain ⟨hext, hcut⟩ := compressDeco_spec (derivedProg dd) wrapperAddr p hstarts
  change i < (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q).length at hi
  obtain ⟨s, hs⟩ : ∃ s, (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q)[i]? = some s :=
    ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨-, hil, -, h221, -⟩ := portSegs_getElem? NT dd p q hs
  -- the run enters
  have hleave : runLeaves dd p q i = false := by
    change (((portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q).map fun s => !s.2.2.1).getD i false) = true
      at hent
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hs] at hent
    rw [← h221]
    simpa using hent
  -- the letter of the run is a representative start
  have hmem : runLetter dd p q i ∈ labelStarts p := by
    have h2 := (((derivedDeco NT dd).readFlags_getD p q i).mp hrd).2
    have hlen : ((derivedDeco NT dd).segsAt p ((derivedDeco NT dd).addrOf p q.1)).length = ribbonLen dd p q.1 := by
      show (derivedSegs NT dd p (wrapperAddr p q.1)).length = _
      rw [derivedSegs_wrapperAddr, length_occSegs]
      rfl
    unfold ReplayDeco.readRun at h2
    rw [hlen] at h2
    exact h2
  -- its start piece
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
  have hj2 : j < (cutStarts (derivedProg dd p).length (wrapperAddr p) (derivedProg dd p ++ [DecoNode.empty])
      (labelStarts p)).2.length := by
    rw [← hcut.length_eq]
    exact hj
  have hst0 : (runLetter dd p q i, (cutStarts (derivedProg dd p).length (wrapperAddr p)
      (derivedProg dd p ++ [DecoNode.empty]) (labelStarts p)).2[j]) ∈ startPieces (derivedProg dd) wrapperAddr p := by
    unfold startPieces
    rw [← hjeq]
    exact List.mem_iff_getElem.mpr ⟨j, by simp [hj, hj2], by simp⟩
  obtain ⟨st, hst, hst1⟩ : ∃ st ∈ startPieces (derivedProg dd) wrapperAddr p, st.1 = runLetter dd p q i :=
    ⟨_, hst0, rfl⟩
  have hst11 : st.1.1 = q.1 := congrArg Prod.fst hst1
  have hidx : st.1.2 = (runLetter dd p q i).2 := congrArg Prod.snd hst1
  have hone : (P.word st.2.2.1).length = 1 := by
    obtain ⟨l, -, hw⟩ := labels_startPiece dd p st hst
    simpa using congrArg List.length hw
  obtain ⟨x, hx, hend⟩ := readEnd_startPieces (derivedProg dd) wrapperAddr p hstarts st hst hone
  rw [hst1] at hx
  have hx' : (P.occs (wrapperAddr p q.1))[(runLetter dd p q i).2]? = some x := hx
  -- the reader sits where the letter enters
  have hx2 : x.2 = q.2 := by
    have e := runLeaves_eq dd p q i
    rw [hleave, List.getD_eq_getElem?_getD, hx'] at e
    simp only [Option.getD_some] at e
    cases hb : q.2 <;> cases hc : x.2 <;> simp [hb, hc] at e ⊢
  -- the segment of the run is the occurrence of the letter
  have hs1 : s.1 = x.1 := by
    have h := portSegs_fst NT dd p q hs
    rw [hx'] at h
    simpa using h.symm
  -- the word of the ribbon, letter by letter
  have hplain : P.Plain := plain_compressDeco (plain_derivedProg dd p)
  have hWo : P.word (wrapperAddr p q.1) = (derivedSegs NT dd p (wrapperAddr p q.1)).map (orientedLetter P) := by
    rw [← segDecoWord_of_letters (letter_derivedSegs NT dd p q.1), derivedSegs_wrapperAddr]
    exact (segDecoWord_occSegs hplain _ _).symm
  have hlenW : (P.word (wrapperAddr p q.1)).length = ribbonLen dd p q.1 := by
    rw [← DecoProgram.length_occs]
    rfl
  have hW0 : (derivedProg dd p ++ [DecoNode.empty]).word (wrapperAddr p st.1.1) = P.word (wrapperAddr p q.1) := by
    rw [hst11]
    refine (word_extends hext ?_).symm
    have := wrapperAddr_lt_derivedProg dd p q.1
    simp only [List.length_append, List.length_singleton]
    omega
  have hk : (runLetter dd p q i).2 < (P.word (wrapperAddr p q.1)).length := by
    rw [hlenW]
    unfold runLetter
    split_ifs <;> omega
  obtain ⟨-, -, -, w1, w2, w3⟩ := forall₂_zip_mem hcut st hst
  rw [← hP] at w1 w2 w3
  obtain ⟨l, hl⟩ := letter_portSegs NT dd p q s (List.mem_of_getElem? hs)
  have hsi : (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q)[i] = s := (List.getElem?_eq_some_iff.mp hs).2
  refine ⟨st, hst, ?_, ?_, orientedLetter P s, ?_, ?_, ?_⟩
  · -- the port of the reader
    show (st.1.1, readEnd P st.2.2.1) = q
    rw [hend, hx2, hst11]
  · -- the place of the letter
    have hrun : (((portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q).take i).map fun s => P.len s.1).sum = i := by
      rw [List.map_congr_left (g := fun _ => 1) fun s' hs' => ?_, List.map_const', List.sum_replicate,
        List.length_take, smul_eq_mul, mul_one]
      · omega
      · obtain ⟨l', hl'⟩ := letter_portSegs NT dd p q s' (List.mem_of_mem_take hs')
        unfold DecoProgram.len
        rw [word_of_node_letter hl']
        rfl
    show (portWordAt (compressWords (derivedProg dd) wrapperAddr p) (readPorts st.2 (readEnd P st.2.2.1)).1).length =
      (((portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q).take i).map fun s => P.len s.1).sum
    rw [hrun, hend, hx2]
    have hws : ∀ a, (compressWords (derivedProg dd) wrapperAddr p).word a = (P.word a).map Prod.fst :=
      fun a => (word_eraseDecorated P a).symm
    have hk' := hk
    rw [hlenW] at hk'
    cases hq2 : q.2
    · simp only [readPorts, Bool.false_eq_true, ↓reduceIte, portWordAt, hws, List.length_map, w1, hW0,
        List.length_take, hidx, hlenW]
      simp only [runLetter, hq2, Bool.false_eq_true, ↓reduceIte] at hk' ⊢
      omega
    · simp only [readPorts, ↓reduceIte, portWordAt, length_dualWord, hws, List.length_map, w3, hW0,
        List.length_drop, hidx, hlenW]
      simp only [runLetter, hq2, ↓reduceIte] at hk' ⊢
      omega
  · show decoWordAt P (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q)[i].1
      (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q)[i].2.1 = [orientedLetter P s]
    rw [hsi]
    exact decoWordAt_of_letter hl
  · unfold orientedLetter
    rw [hl]
    split_ifs <;> rfl
  · -- the label of the letter piece
    show (orientedLetter P s).2.1 = ((P.word st.2.2.1).headD ((0, false), (0, 0), [])).2.1
    have hlt : (runLetter dd p q i).2 < (derivedSegs NT dd p (wrapperAddr p q.1)).length := by
      rw [← List.length_map (f := orientedLetter P), ← hWo]
      exact hk
    have hdx : ((derivedSegs NT dd p (wrapperAddr p q.1))[(runLetter dd p q i).2]?).map Prod.fst = some x.1 := by
      rw [derivedSegs_wrapperAddr, occSegs, List.getElem?_mapIdx, hx']
      rfl
    have hseg : ((derivedSegs NT dd p (wrapperAddr p q.1))[(runLetter dd p q i).2]'hlt).1 = s.1 := by
      rw [List.getElem?_eq_getElem hlt] at hdx
      simp only [Option.map_some, Option.some.injEq] at hdx
      rw [hdx, hs1]
    rw [w2, hW0, hidx, drop_take_succ _ hk, List.headD_cons]
    simp only [hWo, List.getElem_map]
    unfold orientedLetter
    rw [hseg, hl]
    split_ifs <;> rfl

end Ranks

section Laws

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (carries : Fin R.signature.coupons → Bool)
  (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
  (rail : Letter → Bool) (dd : MacroState → RecipeDatum)

/-- **The frames of a leaving member are entering runs of smaller rank** (`SegsPassage_frames`, Lemmas 14.34 and 14.36):
under the laws of the recipes a frame of a leaving member of an owner is the entering run of a letter one passage
behind, and the rank goes down along the passages when they have no cycle. -/
theorem derivedDeco_passage (p : MacroState)
    (hR : RecipeLaws X NT carries tableSrc stripL transportLabel coreOf rail (derivedDeco NT dd) p)
    (hac : PassagesAcyclic NT dd p) (hports : (p.1.2.2.flatMap Prod.snd).Nodup) :
    (derivedDeco NT dd).SegsPassage_frames p := by
  intro v hv k q hk i s hs hdir j hj
  have hnd := derivedDeco_portsNodup NT dd p hports v hv
  obtain ⟨-, hi, -, hleaves, hrank⟩ := portSegs_getElem? NT dd p q hs
  have hport : s ∈ v.2.flatMap (portSegsAt (derivedSegs NT dd p) (wrapperAddr p)) :=
    List.mem_flatMap.mpr ⟨q, List.mem_of_getElem? hk, List.mem_of_getElem? hs⟩
  rcases hv1 : v.1 with l | recipe
  · have hone : (derivedDeco NT dd).memOf p v s = .one := by
      show derivedMem NT dd p v s = _
      simp [derivedMem, hport, hdir, hv1]
    rw [hone] at hj
    simp [AccTerm.frames] at hj
  · obtain ⟨hfr, -⟩ := hR.framesOnStrand v hv recipe hv1 k q i s hk hs hdir
    obtain ⟨k', q', i', s', hk', hs', hdir', -, -, hj'⟩ := hfr j hj
    obtain ⟨hrib', hi', -, -, hrank'⟩ := portSegs_getElem? NT dd p q' hs'
    have hjpos : j = runPos dd p v.2 k' i' := by
      rw [hj']
      exact runIndex_eq_runPos NT dd p v.2 k' i'
    have hidx : (v.2.flatMap (portSegsAt (derivedSegs NT dd p) (wrapperAddr p))).idxOf s = runPos dd p v.2 k i := by
      have h1 := getElem?_flatMap_runIndex (portSegsAt (derivedSegs NT dd p) (wrapperAddr p)) v.2 k i q hk hs
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp h1
      rw [← hget, hnd.idxOf_getElem _ hlt]
      exact runIndex_eq_runPos NT dd p v.2 k i
    have hmem : (derivedDeco NT dd).memOf p v s = (threaded NT dd p v).getD (runPos dd p v.2 k i) .one := by
      show derivedMem NT dd p v s = _
      simp only [derivedMem, hport, hdir, hv1, ↓reduceIte]
      rw [hidx]
    have hbehind : Behind NT dd p (runLetter dd p q i) (runLetter dd p q' i') := by
      refine ⟨v, hv, k, q, i, k', q', i', hk, hk', hi, hi', hleaves.symm.trans hdir, rfl, rfl, ?_⟩
      rw [← hjpos, ← hmem]
      exact hj
    refine ⟨k', q', i', hk', by rw [length_segsOf_derived]; exact hi', by rw [runIndex_segsOf]; exact hjpos, ?_, ?_⟩
    · show (((derivedDeco NT dd).portSegs p q').map fun s => !s.2.2.1).getD i' false = true
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hs']
      simp [hdir']
    · rw [rrOf_derived NT dd p hs', rrOf_derived NT dd p hs, hrank', hrank]
      exact ribbonRank_lt NT dd p hac (runLetter_mem dd p hrib' hi') hbehind

/-- **The decorated replay of a recipe datum holds its statements at a state** (Section 12) when the datum
holds its laws there, the ports of the nodes are distinct, the starts are distinct and the sorts of the letters are
invariant under the dual: its ribbons carry their segments, its program is plain, an entering segment is the frame of
its run or starts its strand at a reset read, a coupon node starts the strands of its leaving segments, the frames of a
leaving member are entering runs of smaller rank, every strand is read once and the labels have their sorts, by its
construction; the laws of the recipes and the node starts from the datum. -/
theorem derivedDeco_laws (d : RecipeDatum) (p : MacroState)
    (hd : DatumLaws X NT carries tableSrc stripL transportLabel coreOf rail d p)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) (hsn : p.strands.Nodup)
    (hsort : ∀ a : Letter, R.letterSort (X.letterOf (dualLetter a)) = R.letterSort (X.letterOf a)) :
    (derivedDeco NT fun _ => d).ReplayDecoLaws X NT carries tableSrc stripL transportLabel coreOf rail p := by
  obtain ⟨hR, hac, -⟩ := hd
  exact
    { ribbons := derivedDeco_ribbons NT _ p
      owners := hR.owners
      threadIn := hR.threadIn
      thread := hR.thread
      dual := hR.dual
      enter := derivedDeco_enter NT _ p (derivedDeco_portsNodup NT _ p hports)
      readStart := derivedDeco_readStart NT _ p
      readEnd := derivedDeco_readEnd NT _ p
      readRuns := derivedDeco_readRuns NT _ p
      couponFresh := derivedDeco_couponFresh NT _ p
      table := hR.table
      passage := derivedDeco_passage X NT carries tableSrc stripL transportLabel coreOf rail _ p hR hac hports
      starts := hR.nodeStarts
      reads := derivedDeco_reads NT _ p hsn
      occFresh := hR.occFresh
      tableFresh := hR.tableFresh
      cutFresh := hR.cutFresh
      plain := derivedDeco_plain NT _ p
      sorts := derivedDeco_sorts X NT carries tableSrc stripL transportLabel coreOf rail _ p hsort hR
      strips := hR.strips
      coreLetters := hR.coreLetters
      transports := hR.transports }

end Laws

end SymPlGH.Record.Direct
