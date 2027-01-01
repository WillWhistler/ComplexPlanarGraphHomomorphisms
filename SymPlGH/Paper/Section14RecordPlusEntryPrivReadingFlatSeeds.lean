module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingNodeRefsPorts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingExtraSeeds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameWords
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingSiteColours

/-!
# The starts of the letters of the words read by the oracle table of `D⁺` are found (Section 14.10, Step
'decorations'; Lemmas 14.23 and 14.47)

A letter of the word of a node of a decorated program is the letter of a letter node occurring in that node
(`exists_letterNode_subOcc`). So a letter of the word of the port of a bend of `D⁺` on a node of the strings is the
letter of a letter node with an occurrence in `D⁺` (`occAt_of_bend`), which has a chain, so the start of its ribbon is
found (`startSeed_isSome_of_bend`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

theorem getD_eraseDecorated (P : DecoProgram) (i : ℕ) :
    (eraseDecorated P).getD i .empty = (P.node i).eraseAt i := by
  unfold eraseDecorated DecoProgram.node
  rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getD_eq_getElem?_getD]
  cases P[i]? <;> rfl

/-- **Every letter of a word of a decorated program is the letter of a letter node occurring in its node**, with its
label. -/
theorem exists_letterNode_subOcc (P : DecoProgram) : ∀ (i : ℕ) (t : DecoLetter), t ∈ P.word i →
    ∃ X p, X ≤ i ∧ P.node X = .letter p ∧ t.2.1 = p.2 ∧ ∃ kd, kd ∈ subOcc (eraseDecorated P) X (i + 1) i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro t ht
  rw [DecoProgram.word_eq_node] at ht
  have hg := getD_eraseDecorated P i
  rcases hn : P.node i with _ | p | ⟨l, r⟩ | j | ⟨g, j⟩
  · rw [hn] at ht; simp [DecoNode.read] at ht
  · rw [hn] at ht
    simp only [DecoNode.read, List.mem_singleton] at ht
    subst ht
    exact ⟨i, p, le_refl _, hn, rfl, (0, false), by simp [subOcc]⟩
  · rw [hn] at ht hg
    simp only [DecoNode.read, List.mem_append] at ht
    rcases ht with ht | ht
    · split_ifs at ht with hl
      · obtain ⟨X, p, hX, hp, hl', kd, hkd⟩ := ih l hl t ht
        refine ⟨X, p, by omega, hp, hl', kd, ?_⟩
        simp only [subOcc, hg, DecoNode.eraseAt, hl, ↓reduceIte, List.mem_append]
        right; left
        rw [subOcc_fuel _ X l i (l + 1) (by omega) le_rfl]; exact hkd
      · simp at ht
    · split_ifs at ht with hr
      · obtain ⟨X, p, hX, hp, hl', kd, hkd⟩ := ih r hr t ht
        refine ⟨X, p, by omega, hp, hl', ?_⟩
        rw [← subOcc_fuel _ X r i (r + 1) (by omega) le_rfl] at hkd
        simp only [subOcc, hg, DecoNode.eraseAt, hr, ↓reduceIte, List.mem_append, List.mem_map]
        exact ⟨_, Or.inr (Or.inr ⟨kd, hkd, rfl⟩)⟩
      · simp at ht
  · rw [hn] at ht hg
    simp only [DecoNode.read, List.mem_map, List.mem_reverse] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    split_ifs at ht' with hj
    · obtain ⟨X, p, hX, hp, hl', kd, hkd⟩ := ih j hj t' ht'
      refine ⟨X, p, by omega, hp, hl', ?_⟩
      rw [← subOcc_fuel _ X j i (j + 1) (by omega) le_rfl] at hkd
      simp only [subOcc, hg, DecoNode.eraseAt, hj, ↓reduceIte, List.mem_append, List.mem_map]
      exact ⟨_, Or.inr ⟨kd, hkd, rfl⟩⟩
    · simp at ht'
  · rw [hn] at ht hg
    simp only [DecoNode.read, List.mem_map] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    split_ifs at ht' with hj
    · obtain ⟨X, p, hX, hp, hl', kd, hkd⟩ := ih j hj t' ht'
      refine ⟨X, p, by omega, hp, hl', kd, ?_⟩
      simp only [subOcc, hg, DecoNode.eraseAt, hj, ↓reduceIte, lt_irrefl, List.mem_append]
      right; left
      rw [subOcc_fuel _ X j i (j + 1) (by omega) le_rfl]; exact hkd
    · simp at ht'

section Plus

variable {P : PlusData} {Cat : PlusCatalogue P} {wl : ℕ → Word} {K : RecordKit} {r : Record}

/-- **A letter node occurring in the port of a bend of `D⁺` occurs in `D⁺` with markers.** -/
theorem occAt_of_bend (htr : Cat.TransColour) (hcov : r.Covered Cat K) {e : ℕ × ℕ × CExpr P.R.signature}
    (he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) {q : ℕ × Bool} (hq : e.2.2 = .cup q ∨ e.2.2 = .cap q)
    {X : ℕ} {kd : ℕ × Bool} (hkd : kd ∈ subOcc (Record.tws Cat K r) X (q.1 + 1) q.1) :
    ∃ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B := by
  have hmem := mem_leaves_of_wordNodes _ 0 0 _ he
  have hT := Record.bend_tagged htr hcov hq hmem
  have hpo : (if q.2 then ((Record.tws Cat K r).word q.1).length - kd.1 - ((Record.tws Cat K r).word X).length
        else kd.1, if q.2 then !kd.2 else kd.2) ∈ portOccs (Record.tws Cat K r) X q := by
    unfold portOccs
    refine List.mem_map.mpr ⟨kd, hkd, ?_⟩
    cases q.2 <;> rfl
  refine ⟨⟨e.2.1, 0, _, _⟩, _, hT, rfl, (0, q), ?_, rfl, hpo⟩
  rcases hq with h | h <;> rw [h] <;> simp [leafPorts]

/-- **A letter node of the strings carries the label of the start of its ribbon** in the decorated program of `D⁺`. -/
theorem label_letterNode_flat (hf : ∀ ws, Cat.flat ws = flatD wl ws) {X : ℕ} (hXn : X < Cat.n0 r.program)
    {p : Letter × (ℕ × ℕ)} (hp : (Record.plusDecoProgram Cat wl K r).node X = .letter p) :
    Record.isLetterNode Cat K r X = true ∧
      p.2 = (Record.startLabel Cat K r ((Record.startSeed Cat K r X).getD (0, 0)), 0) := by
  have hn0 : Cat.n0 r.program = (decoFlat wl (Record.plusLab Cat wl K r) r.program).length := by
    rw [length_decoFlat_flatD, ← hf]; rfl
  have hX : X < (decoFlat wl (Record.plusLab Cat wl K r) r.program).length := by rw [← hn0]; exact hXn
  have hgX : (decoFlat wl (Record.plusLab Cat wl K r) r.program)[X] = .letter p := by
    unfold Record.plusDecoProgram plusDeco DecoProgram.node at hp
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hX] at hp
    exact hp
  have hXf : X < (flatD wl r.program).length := by rw [← n0_eq_flatD hf]; exact hXn
  have hlet : Record.isLetterNode Cat K r X = true := by
    unfold Record.isLetterNode
    rw [tws_getD_spell hf hXf, ← eraseDecorated_decoFlat wl (Record.plusLab Cat wl K r) r.program]
    unfold eraseDecorated
    rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hX, hgX]
    rfl
  obtain ⟨i, hi, c, o, hgi, m, hm, hXe⟩ := Record.letterNode_spell (K := K) hf hXn hlet
  have hlab := Record.plusDeco_spell_label (Cat := Cat) (K := K) (r := r) (wl := wl) hi hgi hm dfltDecoLetter
  rw [← hXe] at hlab
  have hw : (Record.plusDecoProgram Cat wl K r).word X = [(p.1, p.2, [])] := by
    unfold Record.plusDecoProgram plusDeco
    rw [DecoProgram.word_append _ _ hX]
    exact word_letter_at _ _ _ (by rw [List.getElem?_eq_getElem hX, hgX])
  rw [hw] at hlab
  simp only [List.getD_cons_zero] at hlab
  refine ⟨hlet, ?_⟩
  rw [hlab]
  have hsp : Record.spellNode wl r i ((flatLetter wl (c, o)).length - 1 - m) = X := by
    rw [hXe]
    unfold Record.spellNode flatBlockStart
    rw [hgi]
    simp only
    have : (flatLetter wl (c, o)).length - 1 - ((flatLetter wl (c, o)).length - 1 - m) = m := by omega
    rw [this]
  unfold Record.plusLab
  rw [hsp]

/-- **The letters of the word of the port of a bend of `D⁺` on a node of the strings carry the labels of found
starts of variables of `D⁺`**, at a closed record whose flattened letters are no colour letters. -/
theorem varLabel_word_bend (hinj : Cat.LettersApart) (htr : Cat.TransColour)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
    (hLW : Record.LeafWires Cat K r) (hLC : Record.LegWiresC Cat K r) (hR : Record.Ribbons Cat K r) {root : ℕ}
    (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflatT : Cat.FlatTops r.program)
    (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)
    (hlc : ∀ ℓ, ℓ < Cat.n0 r.program → ∀ c o, (Record.tws Cat K r).getD ℓ .empty = .letter c o →
      Cat.isColour (c, o) = false)
    {e : ℕ × ℕ × CExpr P.R.signature} (he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) {q : ℕ × Bool}
    (hq : e.2.2 = .cup q ∨ e.2.2 = .cap q) (hq0 : q.1 < Cat.n0 r.program)
    {t : DecoLetter} (ht : t ∈ (Record.plusP0R Cat wl K r).word q.1) :
    t.2.1.2 = 0 ∧ ∃ x, (x, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0 := by
  have hn0 : Cat.n0 r.program = (decoFlat wl (Record.plusLab Cat wl K r) r.program).length := by
    rw [length_decoFlat_flatD, ← hf]; rfl
  have hq' : q.1 < (Record.plusDecoProgram Cat wl K r).length := by
    unfold Record.plusDecoProgram plusDeco; rw [List.length_append]; omega
  unfold Record.plusP0R at ht
  rw [DecoProgram.word_append _ _ hq'] at ht
  obtain ⟨X, p, hXq, hp, hl', kd, hkd⟩ := exists_letterNode_subOcc _ q.1 t ht
  rw [eraseDecorated_recordPlusDeco Cat wl K r (hf r.program)] at hkd
  have hXn : X < Cat.n0 r.program := by omega
  obtain ⟨hlet, hlab⟩ := label_letterNode_flat (K := K) hf hXn hp
  obtain ⟨B, hB⟩ := occAt_of_bend htr hcov he hq (X := X) (kd := kd) hkd
  have hL : 0 < Record.flen Cat K r X := by rw [Record.flen_letter hlet]; omega
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp
    ((Record.chainOfF_isSome_iff htr hcov hc hinv hflatT X hXn hL).mp ⟨B, hB⟩)
  have hlab' : Record.LabelLeaf (Cat := Cat) (K := K) (r := r) X := by
    unfold Record.isLetterNode at hlet
    split at hlet
    · rename_i c o hg
      exact ⟨c, o, hg, hlc X hXn c o hg⟩
    · cases hlet
  have haux := Record.startFound_of hinj htr hl hold hwt hcov hroot hwords (plusRunInvW_closed hc hinv).1 hc hinv
    hflatT hXn hlab' hC
  obtain ⟨x₀, hseed, hv, -⟩ := Record.startSteps_spec hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv
    hflatT hf ha hXn hlet hC haux
  rw [hl', hlab, hseed]
  exact ⟨rfl, x₀, hv⟩

end Plus

section Refs

variable {P : PlusData} {Cat : PlusCatalogue P} {wl : ℕ → Word} {K : RecordKit} {r : Record}

theorem refsSat_cupSegs_one {Q : ℕ → Prop} {j : ℕ} (hj : Q j) (b : Bool) (m : ℕ) :
    RefsSat Q (cupSegs [(j, b, m)] : DecoSel P.R ℕ) := by
  unfold cupSegs
  refine refsSat_catAll _ _ ?_
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl) <;> exact hj

/-- **The words read by the oracle table of `D⁺` at a word node are read alike** (the premise `hrefs` of
`selTurns_siteMap_typed`), at a closed record whose flattened letters are no colour letters, when the word node is no
leaf of its own on a colour run, its table has a nonempty target, the two readings agree at the labels of the
variables of `D⁺`, and on the decorations. -/
theorem refsSat_refWordAgrees_node {H G : Type} (hinj : Cat.LettersApart) (htr : Cat.TransColour)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
    (hLW : Record.LeafWires Cat K r) (hLC : Record.LegWiresC Cat K r) (hR : Record.Ribbons Cat K r) {root : ℕ}
    (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflatT : Cat.FlatTops r.program)
    (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)
    (hlc : ∀ ℓ, ℓ < Cat.n0 r.program → ∀ c o, (Record.tws Cat K r).getD ℓ .empty = .letter c o →
      Cat.isColour (c, o) = false)
    {e : ℕ × ℕ × CExpr P.R.signature} (he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0)
    (hnce : ¬ Record.ColourHead Cat K r e)
    (htne : ∀ l s t, e.2.2 = .table l s t → portWordAt (Record.tws Cat K r) t ≠ [])
    {varOf : ℕ → ℕ} {st st' : ℕ × ℕ → H × Fin P.R.letters} {D₀ D₀' : DecoReading P.R} {pv pv' : ℕ → G}
    (hS : ∀ x v, (x, v) ∈ varLetters (Record.plusD Cat K r) 0 0 → st' (varOf v, 0) = st (v, 0) ∧
      ∀ a, (D₀'.start (varOf v, 0) a).val = (D₀.start (v, 0) a).val)
    (hdec : ∀ j, ∀ t ∈ (Record.plusP0R Cat wl K r).word j, ∀ h ∈ t.2.2, pv' h = pv h) :
    RefsSat (RefWordAgrees (Record.plusP0R Cat wl K r) varOf st st' D₀ D₀' pv pv')
      (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2 :
        DecoSel P.R ℕ) := by
  have hagree : ∀ j, (∀ t ∈ (Record.plusP0R Cat wl K r).word j, t.2.1.2 = 0 ∧
      ∃ x, (x, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0) →
      RefWordAgrees (Record.plusP0R Cat wl K r) varOf st st' D₀ D₀' pv pv' j :=
    fun j hj => refWordAgrees_of_varLabels (fun v => ∃ x, (x, v) ∈ varLetters (Record.plusD Cat K r) 0 0)
      (fun v ⟨x, hx⟩ => hS x v hx) hj (hdec j)
  have hextra : (Record.extraSeed Cat K r e).isSome →
      RefWordAgrees (Record.plusP0R Cat wl K r) varOf st st' D₀ D₀' pv pv'
        ((Record.plusDecoProgram Cat wl K r).length + e.1) := by
    intro hs
    refine hagree _ fun t ht => ?_
    rw [label_word_plusP0R_extra Cat wl K r he ht]
    exact varLabel_wordExtraLab Cat K r e hs
  obtain ⟨off, o, N⟩ := e
  have hC := cupsBelow_of_mem_wordNodes _ _ _ 0 0 (Record.plusWith_cupsLow Cat (Record.runStarts Cat K r) K r hwt hcov)
    _ he
  have hbend : ∀ q : ℕ × Bool, (N = .cup q ∨ N = .cap q) →
      RefWordAgrees (Record.plusP0R Cat wl K r) varOf st st' D₀ D₀' pv pv'
        (segNode (Cat.plusProgram r.program) (Record.plusDecoProgram Cat wl K r).length off q) := by
    intro q hq
    have hq1 : q.1 < Cat.n1 r.program := by
      rcases hq with h | h
      · exact hC.1 q h
      · exact hC.2 q h
    unfold segNode
    split_ifs with hlit
    · exact hextra (Record.extraSeed_isSome hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha
        he (Or.inl ⟨q, hq, hlit.1⟩) hnce)
    · rcases Nat.lt_trichotomy q.1 (Cat.n0 r.program) with h0 | h0 | h0
      · exact hagree _ fun t ht => varLabel_word_bend hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv
          hflatT hf ha hlc he hq h0 ht
      · intro t ht
        exfalso
        have hw := word_eraseDecorated (Record.plusP0R Cat wl K r) q.1
        rw [eraseDecorated_plusP0R Cat wl K r (hf r.program), WordProgram.word_append _ _ (by
          have := Cat.le_length_plusProgram r.program
          have := PlusCatalogue.n0_lt_n1 (Cat := Cat) (ws := r.program); omega), h0,
          show Cat.n0 r.program = Cat.emptyAddr r.program from rfl, Cat.word_emptyAddr r.program] at hw
        rw [h0, show Cat.n0 r.program = Cat.emptyAddr r.program from rfl, List.map_eq_nil_iff.mp hw] at ht
        cases ht
      · exfalso
        obtain ⟨c, o', hg'⟩ := plusProgram_getD_letter Cat r.program h0 hq1
        apply hlit
        refine ⟨?_, word_letter_len _ hg'⟩
        unfold isLitNode
        rw [hg']
  cases N with
  | cup q => exact refsSat_cupSegs_one (hbend q (Or.inl rfl)) _ _
  | cap q => exact refsSat_cupSegs_one (hbend q (Or.inr rfl)) _ _
  | table l s t =>
      simp only [wordTurnAt]
      split_ifs
      · exact hextra (Record.extraSeed_isSome hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha
          he (Or.inr ⟨l, s, t, rfl, htne l s t rfl⟩) hnce)
      · trivial
  | _ => trivial

end Refs

section Site

variable {P : PlusData} {Cat : PlusCatalogue P} {wl : ℕ → Word} {K : RecordKit} {r : Record}

/-- **The words read by the oracle table of `D⁺` at the image of a word node under the site map are read alike** (the
premise `hrefs` of `selTurns_siteMap_typed`), at a closed record when no letter spelling a letter and no current of a
bank is a colour letter and the two readings agree at the labels of the variables of `D⁺` and on the decorations. -/
theorem refsSat_refWordAgrees_site {H G : Type} (Ev : EvalData (P := P)) (starts : ℕ → ℕ → ℕ → Bool)
    (hinj : Cat.LettersApart) (htr : Cat.TransColour)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
    (hLW : Record.LeafWires Cat K r) (hLC : Record.LegWiresC Cat K r) (hR : Record.Ribbons Cat K r) {root : ℕ}
    (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflatT : Cat.FlatTops r.program)
    (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)
    (hwl : ∀ x, ∀ a ∈ Cat.wl x, Cat.isColour a = false) (hbank : ∀ M, Cat.bank M → Cat.isColour (M, false) = false)
    (hcl : Cat.BankClosed)
    (hlc : ∀ ℓ, ℓ < Cat.n0 r.program → ∀ c o, (Record.tws Cat K r).getD ℓ .empty = .letter c o →
      Cat.isColour (c, o) = false)
    (hst : starts = Record.runStarts Cat K r)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {e e' : ℕ × ℕ × CExpr P.R.signature} (he' : e' ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (hmap : Record.privSiteMap Cat Ev K starts r e' = some e)
    {varOf : ℕ → ℕ} {st st' : ℕ × ℕ → H × Fin P.R.letters} {D₀ D₀' : DecoReading P.R} {pv pv' : ℕ → G}
    (hS : ∀ x v, (x, v) ∈ varLetters (Record.plusD Cat K r) 0 0 → st' (varOf v, 0) = st (v, 0) ∧
      ∀ a, (D₀'.start (varOf v, 0) a).val = (D₀.start (v, 0) a).val)
    (hdec : ∀ j, ∀ t ∈ (Record.plusP0R Cat wl K r).word j, ∀ h ∈ t.2.2, pv' h = pv h) :
    RefsSat (RefWordAgrees (Record.plusP0R Cat wl K r) varOf st st' D₀ D₀' pv pv')
      (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2 :
        DecoSel P.R ℕ) := by
  obtain ⟨he, -⟩ := privSiteMap_spec Cat Ev K starts r hst hsP hsQ he' hmap
  by_cases hJ : (∃ q, e.2.2 = .cup q ∨ e.2.2 = .cap q) ∨ ∃ l s t, e.2.2 = .table l s t
  · have hnce := not_colourHead_privSiteMap Cat Ev K starts r hwl hbank hinj htr hl hcl hwt hcov hst hsP hsQ he' hmap hJ
    refine refsSat_refWordAgrees_node hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha hlc he
      hnce (fun l s t ht => ?_) hS hdec
    obtain ⟨N, hN, -⟩ := privSiteMap_table_letter Cat Ev K starts r hbank hcl hwt hcov hsQ hmap ht
    intro h0
    have : (portWordAt (Cat.plusProgram r.program) t)[0]? = none := by
      rw [show portWordAt (Cat.plusProgram r.program) t = portWordAt (Record.tws Cat K r) t from rfl, h0]; rfl
    rw [this] at hN
    cases hN
  · obtain ⟨k, o, N⟩ := e
    cases N with
    | cup q => exact absurd (Or.inl ⟨q, Or.inl rfl⟩) hJ
    | cap q => exact absurd (Or.inl ⟨q, Or.inr rfl⟩) hJ
    | table l s t => exact absurd (Or.inr ⟨l, s, t, rfl⟩) hJ
    | _ => trivial

end Site

end SymPlGH.Paper.Section14Record
