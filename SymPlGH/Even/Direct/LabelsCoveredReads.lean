module

public import SymPlGH.Even.Direct.Replay.ReplayDecoDerived
public import SymPlGH.Even.Direct.Replay.ReplayLiveStarts
public import SymPlGH.Even.Direct.Replay.ReplayLabelPassages

/-!
# Every label of the drawing is read at a node

Lemma 14.34.

The letter at a place of a ribbon in the decorated program carries the label of the place (`label_wrapperAddr`): the
word at the address of the ribbon is its word in the replay of the starts, read through the letters of the starts,
which keeps the labels. In a program extending the decorated program of the ribbons (`derivedProg_eq`), the letter
piece of every representative start carries the label of the start (`pieceLabel_startPieces`). Every label carried by
the drawing has a representative start (`labelStarts_cover`), whose letter piece is read at the node owning the port
at which it is read, both ends of every ribbon being ports; so every label of the drawing is the label of a read of a
node (`exists_readsMarks_label`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **The letter at a place of a ribbon in the decorated program carries the label of the place.** -/
theorem label_wrapperAddr (p : MacroState) (more : DecoProgram) {e : ℕ} (he : e ∈ p.1.2.1.map Prod.fst) (j : ℕ) :
    ((ribbonProgram p ++ more).word (wrapperAddr p e))[j]?.map (fun t => t.2.1) = positionLabel p (e, j) := by
  rw [word_wrapperAddr p more he, positionLabel_table, realProgram, word_map_mapLetter _ (startLetterAt_dual _),
    List.getElem?_map, Option.map_map]
  rfl

/-- The head of the slice from `k` to `k + 1` is the entry at `k`. -/
theorem headD_drop_take_succ {α : Type} (w : List α) (k : ℕ) (hk : k < w.length) (d : α) :
    ((w.take (k + 1)).drop k).headD d = w[k] := by
  rw [List.drop_take, show k + 1 - k = 1 by omega, List.drop_eq_getElem_cons hk]
  rfl

section Reads

variable {progOf : MacroState → DecoProgram}

/-- The cuts at the representative starts give the three pieces of every start, in a program extending the decorated
program of the ribbons. -/
theorem cutStarts_wrapper (hprog : ∀ p, ∃ more, progOf p = ribbonProgram p ++ more) (p : MacroState) :
    List.Forall₂ (CutPieces (progOf p ++ [DecoNode.empty]) (compressDeco progOf wrapperAddr p) (wrapperAddr p))
      (labelStarts p)
      (cutStarts (progOf p).length (wrapperAddr p) (progOf p ++ [DecoNode.empty]) (labelStarts p)).2 := by
  obtain ⟨more, hmore⟩ := hprog p
  have hlen : (ribbonProgram p).length ≤ (progOf p).length := by rw [hmore]; simp
  exact (cutStarts_spec (progOf p).length (wrapperAddr p) (labelStarts p) (progOf p ++ [DecoNode.empty])
    (by simp) (decoEmpty_word progOf p) (fun s _ => by
      have := wrapperAddr_lt p s.1
      simp only [List.length_append, List.length_singleton]
      omega)).2

/-- **The letter piece of a representative start carries the label of the start**, in a program extending the
decorated program of the ribbons. -/
theorem pieceLabel_startPieces (hprog : ∀ p, ∃ more, progOf p = ribbonProgram p ++ more) (p : MacroState)
    {st : StrandStart × (ℕ × ℕ × ℕ)} (hst : st ∈ startPieces progOf wrapperAddr p) {ℓ : StrandStart}
    (hℓ : positionLabel p st.1 = some ℓ) :
    (((compressDeco progOf wrapperAddr p).word st.2.2.1).headD ((0, false), (0, 0), [])).2.1 = ℓ := by
  obtain ⟨more, hmore⟩ := hprog p
  have hpair : st.1 ∈ labelStarts p := (List.of_mem_zip hst).1
  obtain ⟨-, -, -, -, hw2, -⟩ := forall₂_zip_mem (cutStarts_wrapper hprog p) st hst
  have hs : st.1 ∈ drawingStarts p := labelStarts_mem hpair
  have hribbon : st.1.1 ∈ p.1.2.1.map Prod.fst := (mem_drawingStarts.mp hs).1
  have hword : DecoProgram.word (progOf p ++ [DecoNode.empty]) (wrapperAddr p st.1.1) =
      (ribbonProgram p ++ (more ++ [DecoNode.empty])).word (wrapperAddr p st.1.1) := by
    rw [hmore, List.append_assoc]
  have hlab := label_wrapperAddr p (more ++ [DecoNode.empty]) hribbon st.1.2
  rw [← hword] at hlab
  rw [hℓ] at hlab
  obtain ⟨t, ht, htl⟩ := Option.map_eq_some_iff.mp hlab
  have hk : st.1.2 < (DecoProgram.word (progOf p ++ [DecoNode.empty]) (wrapperAddr p st.1.1)).length :=
    (List.getElem?_eq_some_iff.mp ht).1
  have hcut : (compressDeco progOf wrapperAddr p).word st.2.2.1 =
      ((DecoProgram.word (progOf p ++ [DecoNode.empty]) (wrapperAddr p st.1.1)).take (st.1.2 + 1)).drop st.1.2 :=
    hw2
  rw [hcut, headD_drop_take_succ _ _ hk, ← htl]
  rw [List.getElem?_eq_getElem hk] at ht
  rw [Option.some.inj ht]

/-- A start piece read at a port of a row gives a read with the label of its letter piece. -/
theorem mem_readsMarks_of_mem (P : DecoProgram) (endOf : ℕ → Bool) (row : List (ℕ × Bool)) :
    ∀ (n : ℕ) (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) {st : StrandStart × (ℕ × ℕ × ℕ)}, st ∈ pieces →
      readPort endOf st ∈ row → ∃ m ∈ readsMarks P endOf row n pieces,
        m.1 = ((P.word st.2.2.1).headD ((0, false), (0, 0), [])).2.1
  | _, [], _, h, _ => absurd h List.not_mem_nil
  | n, st' :: rest, st, h, hr => by
      rcases List.mem_cons.mp h with rfl | h'
      · refine ⟨(((P.word st.2.2.1).headD ((0, false), (0, 0), [])).2.1, n), ?_, rfl⟩
        simp [readsMarks, hr]
      · unfold readsMarks
        split_ifs
        · obtain ⟨m, hm, hml⟩ := mem_readsMarks_of_mem P endOf row (n + 1) rest h' hr
          exact ⟨m, List.mem_cons_of_mem _ hm, hml⟩
        · exact mem_readsMarks_of_mem P endOf row n rest h' hr

/-- **Every label of the drawing is the label of a read of a node** (Lemma 14.34): a place of the drawing
carrying a label has a representative start with that label, whose letter piece is read at the node owning the port
at which it is read. -/
theorem exists_readsMarks_label (hprog : ∀ p, ∃ more, progOf p = ribbonProgram p ++ more) {p : MacroState}
    (hopp : p.1.OppositeEnds) (endOf : ℕ → Bool) (n : MacroVertex → ℕ) {s : StrandStart}
    (hs : s ∈ drawingStarts p) {ℓ : StrandStart} (hℓ : positionLabel p s = some ℓ) :
    ∃ v ∈ p.1.2.2, ∃ m ∈ readsMarks (compressDeco progOf wrapperAddr p) endOf v.2 (n v)
      (startPieces progOf wrapperAddr p), m.1 = ℓ := by
  obtain ⟨s', hs', hs'ℓ⟩ := labelStarts_cover hs (positionLabel_mem_strands hℓ) hℓ
  -- the piece of the representative start
  have hlen : (labelStarts p).length =
      (cutStarts (progOf p).length (wrapperAddr p) (progOf p ++ [DecoNode.empty]) (labelStarts p)).2.length :=
    (cutStarts_wrapper hprog p).length_eq
  obtain ⟨i, hi, hsi⟩ := List.getElem_of_mem hs'
  have hi' :
      i < (cutStarts (progOf p).length (wrapperAddr p) (progOf p ++ [DecoNode.empty]) (labelStarts p)).2.length := by
    omega
  set st : StrandStart × (ℕ × ℕ × ℕ) :=
    (s', (cutStarts (progOf p).length (wrapperAddr p) (progOf p ++ [DecoNode.empty]) (labelStarts p)).2[i]) with hst
  have hmem : st ∈ startPieces progOf wrapperAddr p := by
    unfold startPieces
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [List.length_zip]; omega, ?_⟩
    simp [List.getElem_zip, hst, hsi]
  -- its port belongs to a node
  have hribbon : st.1.1 ∈ p.1.ribbonNames := (mem_drawingStarts.mp (labelStarts_mem hs')).1
  have hport : readPort endOf st ∈ p.1.2.2.flatMap Prod.snd := by
    unfold readPort
    cases endOf st.2.2.1
    · exact (hopp _ hribbon).1
    · exact (hopp _ hribbon).2
  obtain ⟨v, hv, hvr⟩ := List.mem_flatMap.mp hport
  obtain ⟨m, hm, hml⟩ := mem_readsMarks_of_mem (compressDeco progOf wrapperAddr p) endOf v.2 (n v)
    (startPieces progOf wrapperAddr p) hmem hvr
  exact ⟨v, hv, m, hm, hml.trans (pieceLabel_startPieces hprog p hmem hs'ℓ)⟩

end Reads

/-! ## The letters of the ports -/

section Ports

/-- **A position listed by the decorated letters of segments reads a letter of their word.** -/
theorem mem_segDecoWord_of_letterRefs (P : DecoProgram) : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm)
    {x : AccTerm × (ℕ × ℕ × Bool)}, x ∈ letterRefs P l ms → ∀ t' : DecoLetter,
      (decoWordAt P x.2.1 x.2.2.2)[x.2.2.1]? = some t' → t' ∈ segDecoWord P l
  | [], _, _, h, _, _ => by simp [letterRefs] at h
  | _ :: _, [], _, h, _, _ => by simp [letterRefs] at h
  | s :: l, m :: ms, x, h, t', ht => by
      simp only [letterRefs, List.zipWith_cons_cons, List.flatten_cons, List.mem_append] at h
      rw [show segDecoWord P (s :: l) = decoWordAt P s.1 s.2.1 ++ segDecoWord P l from rfl]
      rcases h with h | h
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
        exact List.mem_append_left _ (List.mem_of_getElem? ht)
      · exact List.mem_append_right _ (mem_segDecoWord_of_letterRefs P l ms h t' ht)

/-- **The carried positions at the letters of segments read letters of their word.** -/
theorem mem_segDecoWord_of_carriedAt (P : DecoProgram) (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ))
    (ms : List AccTerm) {e : AccTerm × (ℕ × ℕ × Bool) × ℕ} (he : e ∈ carriedAt P base l ms) (t' : DecoLetter)
    (ht : (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t') : t' ∈ segDecoWord P l := by
  unfold carriedAt at he
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp he
  exact mem_segDecoWord_of_letterRefs P l ms (List.getElem_mem hj) t' ht

/-- A letter of the segment word of a flat map comes from one of the ports. -/
theorem mem_segDecoWord_flatMap (P : DecoProgram) (f : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) :
    ∀ (row : List (ℕ × Bool)) {t' : DecoLetter}, t' ∈ segDecoWord P (row.flatMap f) →
      ∃ q ∈ row, t' ∈ segDecoWord P (f q)
  | [], _, h => by simp [segDecoWord] at h
  | q :: row, t', h => by
      rw [List.flatMap_cons, segDecoWord_append] at h
      rcases List.mem_append.mp h with h | h
      · exact ⟨q, List.mem_cons_self, h⟩
      · obtain ⟨q', hq', h'⟩ := mem_segDecoWord_flatMap P f row h
        exact ⟨q', List.mem_cons_of_mem _ hq', h'⟩

/-- A defined label at a place of a ribbon of a state whose replay reproduces its drawing is a place of the drawing. -/
theorem mem_drawingStarts_of_positionLabel {p : MacroState} (hhist : p.StartsHistory) {s : StrandStart}
    (he : s.1 ∈ p.1.2.1.map Prod.fst) {ℓ : StrandStart} (hl : positionLabel p s = some ℓ) : s ∈ drawingStarts p := by
  obtain ⟨W, hW, hrep⟩ := hhist
  rw [positionLabel_eq hW] at hl
  obtain ⟨t, ht, -⟩ := Option.map_eq_some_iff.mp hl
  have hlt := (List.getElem?_eq_some_iff.mp ht).1
  have hlen := congrArg List.length (hrep s.1 he)
  rw [List.length_map] at hlen
  exact mem_drawingStarts.mpr ⟨he, by omega⟩

variable {progOf : MacroState → DecoProgram}

/-- **A letter of the segments of a port carries the label of a place of the drawing** when the segments of the ribbon
spell its word in a program extending the decorated program of the ribbons and the replay reproduces the drawing. -/
theorem portLetter_label (hprog : ∀ p, ∃ more, progOf p = ribbonProgram p ++ more) {p : MacroState}
    (hhist : p.StartsHistory) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) {q : ℕ × Bool}
    (hq : q.1 ∈ p.1.2.1.map Prod.fst)
    (hseg : segDecoWord (compressDeco progOf wrapperAddr p) (segs (wrapperAddr p q.1)) =
      (compressDeco progOf wrapperAddr p).word (wrapperAddr p q.1))
    {t' : DecoLetter} (ht : t' ∈ segDecoWord (compressDeco progOf wrapperAddr p) (portSegsAt segs (wrapperAddr p) q)) :
    ∃ s ∈ drawingStarts p, positionLabel p s = some t'.2.1 := by
  obtain ⟨more, hmore⟩ := hprog p
  -- the decorated program of the compilation extends that of the ribbons
  obtain ⟨more', hmore'⟩ : ∃ more', compressDeco progOf wrapperAddr p = ribbonProgram p ++ more' := by
    have hspec := cutStarts_spec (progOf p).length (wrapperAddr p) (labelStarts p) (progOf p ++ [DecoNode.empty])
      (by simp) (decoEmpty_word progOf p) (fun s _ => by
        have := wrapperAddr_lt p s.1
        have hlen : (ribbonProgram p).length ≤ (progOf p).length := by rw [hmore]; simp
        simp only [List.length_append, List.length_singleton]
        omega)
    obtain ⟨extra, hextra⟩ := hspec.1
    exact ⟨more ++ [DecoNode.empty] ++ extra, by
      unfold compressDeco
      rw [hextra, hmore]
      simp⟩
  -- a letter of the ribbon word, up to the dual
  have hmem : ∃ t'' ∈ (compressDeco progOf wrapperAddr p).word (wrapperAddr p q.1), t''.2.1 = t'.2.1 := by
    unfold portSegsAt at ht
    split_ifs at ht
    · rw [segDecoWord_dualSegs, hseg] at ht
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact ⟨t₀, List.mem_reverse.mp ht₀, rfl⟩
    · rw [hseg] at ht
      exact ⟨t', ht, rfl⟩
  obtain ⟨t'', ht'', hlab⟩ := hmem
  obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem ht''
  have hl := label_wrapperAddr p more' hq j
  rw [← hmore', List.getElem?_eq_getElem hj, hjt] at hl
  simp only [Option.map_some] at hl
  rw [hlab] at hl
  exact ⟨(q.1, j), mem_drawingStarts_of_positionLabel hhist hq hl.symm, hl.symm⟩

/-- **The labels of the letters at the ports of a node are read at the nodes** (Lemma 14.34): every carried
position at the letters of the segments of the ports of a node reads a letter whose label is the label of a read of a
node, when the segments of every ribbon spell its word, both ends of every ribbon are ports and the replay reproduces
the drawing. -/
theorem portEntry_covered (hprog : ∀ p, ∃ more, progOf p = ribbonProgram p ++ more) {p : MacroState}
    (hhist : p.StartsHistory) (hopp : p.1.OppositeEnds) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (endOf : ℕ → Bool)
    (n : MacroVertex → ℕ) {v : MacroVertex} (hwf : ∀ q ∈ v.2, q.1 ∈ p.1.2.1.map Prod.fst)
    (hseg : ∀ q ∈ v.2, segDecoWord (compressDeco progOf wrapperAddr p) (segs (wrapperAddr p q.1)) =
      (compressDeco progOf wrapperAddr p).word (wrapperAddr p q.1))
    (base : ℕ) (ms : List AccTerm) {e : AccTerm × (ℕ × ℕ × Bool) × ℕ}
    (he : e ∈ carriedAt (compressDeco progOf wrapperAddr p) base (v.2.flatMap (portSegsAt segs (wrapperAddr p))) ms)
    {t' : DecoLetter} (ht : (decoWordAt (compressDeco progOf wrapperAddr p) e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t') :
    ∃ v' ∈ p.1.2.2, ∃ m ∈ readsMarks (compressDeco progOf wrapperAddr p) endOf v'.2 (n v')
      (startPieces progOf wrapperAddr p), m.1 = t'.2.1 := by
  have h1 := mem_segDecoWord_of_carriedAt _ base _ ms he t' ht
  obtain ⟨q, hq, hqt⟩ := mem_segDecoWord_flatMap _ _ v.2 h1
  obtain ⟨s, hs, hsl⟩ := portLetter_label hprog hhist segs (hwf q hq) (hseg q hq) hqt
  exact exists_readsMarks_label hprog hopp endOf n hs hsl

end Ports

/-! ## The letters of the reads -/

section ReadLayers

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-- A layer carried entry comes from a member at a port of the row. -/
theorem mem_layerCarried (P : DecoProgram) (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (q0 : ℕ × Bool)
    (n : ℕ) : ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)) {e : AccTerm × (ℕ × ℕ × Bool) × ℕ},
      e ∈ layerCarried P segsQ q0 n base row mss → ∃ ms, (e.1, e.2.1) = readRef P (segsQ q0) ms n
  | _, [], _, _, h => by simp [layerCarried] at h
  | _, _ :: _, [], _, h => by simp [layerCarried] at h
  | base, q :: row, ms :: mss, e, h => by
      simp only [layerCarried, List.mem_append] at h
      rcases h with h | h
      · split_ifs at h with hq
        · rw [List.mem_singleton] at h
          subst h hq
          exact ⟨ms, rfl⟩
        · simp at h
      · exact mem_layerCarried P segsQ q0 n _ row mss h

/-- A read carried entry comes from a member at a read layer. -/
theorem mem_readsCarried (P : DecoProgram) (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (ws : WordProgram)
    (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool))
    (mss : List (List AccTerm)) : ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature)
      {e : AccTerm × (ℕ × ℕ × Bool) × ℕ}, e ∈ readsCarried P segsQ ws letter endOf e0 addr row mss pieces c →
      ∃ st ∈ pieces, readPort endOf st ∈ row ∧ ∃ ms n, (e.1, e.2.1) = readRef P (segsQ (readPort endOf st)) ms n
  | [], _, _, h => by simp [readsCarried] at h
  | st :: rest, c, e, h => by
      unfold readsCarried at h
      split_ifs at h with hst
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨ms, hms⟩ := mem_layerCarried P segsQ _ _ _ row mss h
          exact ⟨st, List.mem_cons_self, hst, ms, _, hms⟩
        · obtain ⟨st', hst', h1, h2⟩ := mem_readsCarried P segsQ ws letter endOf e0 addr row mss rest _ h
          exact ⟨st', List.mem_cons_of_mem _ hst', h1, h2⟩
      · obtain ⟨st', hst', h1, h2⟩ := mem_readsCarried P segsQ ws letter endOf e0 addr row mss rest c h
        exact ⟨st', List.mem_cons_of_mem _ hst', h1, h2⟩

/-- A decorated letter at a read position reads a letter of the segments of the port, when the empty word sits at the
address `0`. -/
theorem mem_segDecoWord_of_readRef (P : DecoProgram) (hz : P.word 0 = []) (l : List (ℕ × Bool × Bool × ℕ))
    (ms : List AccTerm) (n : ℕ) {t' : DecoLetter}
    (ht : (decoWordAt P (readRef P l ms n).2.1 (readRef P l ms n).2.2.2)[(readRef P l ms n).2.2.1]? = some t') :
    t' ∈ segDecoWord P l := by
  unfold readRef at ht
  by_cases hn : n < (letterRefs P l ms).length
  · rw [List.getD_eq_getElem _ _ hn] at ht
    exact mem_segDecoWord_of_letterRefs P l ms (List.getElem_mem hn) t' ht
  · rw [List.getD_eq_default _ _ (by omega)] at ht
    simp [decoWordAt, hz] at ht

variable {progOf : MacroState → DecoProgram}

/-- **The labels of the letters read at the strand starts of a node are read at the nodes** (Lemma 14.34). -/
theorem readsEntry_covered (hprog : ∀ p, ∃ more, progOf p = ribbonProgram p ++ more) {p : MacroState}
    (hhist : p.StartsHistory) (hopp : p.1.OppositeEnds) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (endOf : ℕ → Bool)
    (n : MacroVertex → ℕ) (ws : WordProgram) (letter : ℕ × Bool → Fin R.letters) (endOf' : ℕ → Bool) (e0 : ℕ)
    (addr : ℕ → ℕ) {row : List (ℕ × Bool)} (hwf : ∀ q ∈ row, q.1 ∈ p.1.2.1.map Prod.fst)
    (hseg : ∀ q ∈ row, segDecoWord (compressDeco progOf wrapperAddr p) (segs (wrapperAddr p q.1)) =
      (compressDeco progOf wrapperAddr p).word (wrapperAddr p q.1))
    (mss : List (List AccTerm)) (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature)
    {e : AccTerm × (ℕ × ℕ × Bool) × ℕ}
    (he : e ∈ readsCarried (compressDeco progOf wrapperAddr p) (portSegsAt segs (wrapperAddr p)) ws letter endOf'
      e0 addr row mss pieces c)
    {t' : DecoLetter} (ht : (decoWordAt (compressDeco progOf wrapperAddr p) e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t') :
    ∃ v' ∈ p.1.2.2, ∃ m ∈ readsMarks (compressDeco progOf wrapperAddr p) endOf v'.2 (n v')
      (startPieces progOf wrapperAddr p), m.1 = t'.2.1 := by
  obtain ⟨st, -, hst, ms, k, hms⟩ := mem_readsCarried _ _ ws letter endOf' e0 addr row mss pieces c he
  obtain ⟨more, hmore⟩ := hprog p
  have hz : (compressDeco progOf wrapperAddr p).word 0 = [] := by
    have h0 : 0 < (ribbonProgram p).length := by
      rw [length_ribbonProgram, length_realProgram]
      have hne : 0 < (labelTable p).1.length := (good_labelTable p).ne
      omega
    have hspec := cutStarts_spec (progOf p).length (wrapperAddr p) (labelStarts p) (progOf p ++ [DecoNode.empty])
      (by simp) (decoEmpty_word progOf p) (fun s _ => by
        have := wrapperAddr_lt p s.1
        have hlen : (ribbonProgram p).length ≤ (progOf p).length := by rw [hmore]; simp
        simp only [List.length_append, List.length_singleton]
        omega)
    obtain ⟨extra, hextra⟩ := hspec.1
    unfold compressDeco
    rw [hextra, hmore, List.append_assoc, List.append_assoc, DecoProgram.word_append _ _ h0, ribbonProgram,
      DecoProgram.word_append _ _ (by
        rw [length_realProgram]
        have hne : 0 < (labelTable p).1.length := (good_labelTable p).ne
        omega), word_realProgram_zero]
  have ht' : (decoWordAt (compressDeco progOf wrapperAddr p) (readRef (compressDeco progOf wrapperAddr p)
      (portSegsAt segs (wrapperAddr p) (readPort endOf' st)) ms k).2.1 (readRef (compressDeco progOf wrapperAddr p)
      (portSegsAt segs (wrapperAddr p) (readPort endOf' st)) ms k).2.2.2)[(readRef (compressDeco progOf wrapperAddr p)
      (portSegsAt segs (wrapperAddr p) (readPort endOf' st)) ms k).2.2.1]? = some t' := by
    rw [← hms]
    exact ht
  have hmem := mem_segDecoWord_of_readRef _ hz _ ms k ht'
  obtain ⟨s, hs, hsl⟩ := portLetter_label hprog hhist segs (hwf _ hst) (hseg _ hst) hmem
  exact exists_readsMarks_label hprog hopp endOf n hs hsl

end ReadLayers

end SymPlGH.Record.Direct
