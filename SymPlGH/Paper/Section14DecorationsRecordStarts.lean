module

public import SymPlGH.Paper.Section14RecordPlusRunsChainCutStarts
public import SymPlGH.Paper.Section14RecordPlusRunsChainColourBit
public import SymPlGH.Paper.Section14RecordPlusRunsFlowStarts
public import SymPlGH.Paper.Section14RecordPlusDecoRunOccurs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameWords
public import SymPlGH.Paper.Section14RecordPlusRunsChainRibbons

/-!
# Every labelled leaf of the program has a start (Section 14.10, Lemmas 14.40 and 14.47)

A leaf of the program whose letter is not a colour letter carries a label at the start of its run. In `D⁺`: the runs
are arcs (Lemma 14.40, `Record.RunsArcs`), the colour bit is constant along a run (`Record.colAt_runLinked`), an end of a
run without colour is an auxiliary end (`auxEnd_of_colAt`), and the letter of an occurrence of a letter node is its
letter, up to its direction (`portOccs_fst`). So the run of the first letter of the ribbon of a letter node whose
letter is no colour letter has an auxiliary end (`Record.startFound_of`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## The letters of an occurrence -/

theorem subOcc_fst (ws : WordProgram) (Q : ℕ) : ∀ (fuel P : ℕ) (kd : ℕ × Bool), kd ∈ subOcc ws Q fuel P →
    ∀ p < (ws.word Q).length,
      ((ws.word P)[kd.1 + (if kd.2 then (ws.word Q).length - 1 - p else p)]?).map Prod.fst =
        ((ws.word Q)[p]?).map Prod.fst
  | 0, _, _, h => by simp [subOcc] at h
  | fuel + 1, P, kd, h => by
    intro p hp
    have hw := word_eq_readBefore ws P
    simp only [subOcc, List.mem_append] at h
    rcases h with h | h
    · split at h
      · subst P; simp at h; subst h; simp
      · simp at h
    · cases hn : ws.getD P .empty with
      | empty => rw [hn] at h; simp at h
      | letter c o => rw [hn] at h; simp at h
      | cat a b =>
        rw [hn] at h hw
        simp only [WordNode.read] at hw
        dsimp only at h
        by_cases ha : a < P <;> by_cases hb : b < P <;>
          simp only [ha, hb, ↓reduceIte, List.mem_append, List.not_mem_nil, false_or, or_false, List.mem_map,
            List.append_nil, List.nil_append] at h hw
        · rcases h with h | ⟨kd', hkd', rfl⟩
          · have hin := subOcc_inside (ws := ws) Q fuel a kd h
            rw [hw, List.getElem?_append_left (by split <;> omega)]
            exact subOcc_fst ws Q fuel a kd h p hp
          · have hin := subOcc_inside (ws := ws) Q fuel b kd' hkd'
            have ih := subOcc_fst ws Q fuel b kd' hkd' p hp
            rw [hw, List.getElem?_append_right (by split <;> omega)]
            simp only at ih ⊢
            rw [show kd'.1 + (ws.word a).length + (if kd'.2 then (ws.word Q).length - 1 - p else p) -
              (ws.word a).length = kd'.1 + (if kd'.2 then (ws.word Q).length - 1 - p else p) by split <;> omega]
            exact ih
        · have hin := subOcc_inside (ws := ws) Q fuel a kd h
          rw [hw]
          exact subOcc_fst ws Q fuel a kd h p hp
        · obtain ⟨kd', hkd', rfl⟩ := h
          have ih := subOcc_fst ws Q fuel b kd' hkd' p hp
          rw [hw]
          simpa using ih
      | dual a =>
        rw [hn] at h hw
        simp only [WordNode.read] at hw
        dsimp only at h
        split_ifs at h with ha
        · obtain ⟨kd', hkd', rfl⟩ := List.mem_map.mp h
          have hin := subOcc_inside (ws := ws) Q fuel a kd' hkd'
          rw [hw, if_pos ha]
          simp only [WordNode.dualWord, List.getElem?_map, List.getElem?_reverse', Option.map_map]
          have hlt : (ws.word a).length - kd'.1 - (ws.word Q).length +
              (if (!kd'.2) = true then (ws.word Q).length - 1 - p else p) < (ws.word a).length := by
            cases kd'.2 <;> simp <;> omega
          rw [List.getElem?_reverse hlt]
          have e : (ws.word a).length - 1 - ((ws.word a).length - kd'.1 - (ws.word Q).length +
              (if (!kd'.2) = true then (ws.word Q).length - 1 - p else p)) =
              kd'.1 + (if kd'.2 then (ws.word Q).length - 1 - p else p) := by
            cases kd'.2 <;> simp <;> omega
          rw [e, ← subOcc_fst ws Q fuel a kd' hkd' p hp]
          cases (ws.word a)[kd'.1 + (if kd'.2 then (ws.word Q).length - 1 - p else p)]? <;> rfl
        · simp at h

theorem portOccs_fst (ws : WordProgram) (Q : ℕ) (w : ℕ × Bool) (kd : ℕ × Bool) (h : kd ∈ portOccs ws Q w) :
    ∀ p < (ws.word Q).length,
      ((portWordAt ws w)[kd.1 + (if kd.2 then (ws.word Q).length - 1 - p else p)]?).map Prod.fst =
        ((ws.word Q)[p]?).map Prod.fst := by
  intro p hp
  simp only [portOccs, List.mem_map] at h
  obtain ⟨kd', hkd', rfl⟩ := h
  have hin := subOcc_inside (ws := ws) Q _ _ kd' hkd'
  have ih := subOcc_fst ws Q _ _ kd' hkd' p hp
  unfold portWordAt
  cases hw : w.2
  · simpa [hw] using ih
  · simp only [hw, ↓reduceIte, WordNode.dualWord, List.getElem?_map, Option.map_map]
    have hlt : (ws.word w.1).length - kd'.1 - (ws.word Q).length +
        (if (!kd'.2) = true then (ws.word Q).length - 1 - p else p) < (ws.word w.1).length := by
      cases kd'.2 <;> simp <;> omega
    rw [List.getElem?_reverse hlt]
    have e : (ws.word w.1).length - 1 - ((ws.word w.1).length - kd'.1 - (ws.word Q).length +
        (if (!kd'.2) = true then (ws.word Q).length - 1 - p else p)) =
        kd'.1 + (if kd'.2 then (ws.word Q).length - 1 - p else p) := by
      cases kd'.2 <;> simp <;> omega
    rw [e, ← ih]
    cases (ws.word w.1)[kd'.1 + (if kd'.2 then (ws.word Q).length - 1 - p else p)]? <;> rfl

/-! ## Ends without colour are auxiliary -/

section Ends

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  (htr : Cat.TransColour) (hcov : r.Covered Cat K)
include htr hcov

/-- **An end of a run without colour is an auxiliary end.** -/
theorem auxEnd_of_colAt (hinj : Cat.LettersApart) {y : ℕ × ℕ} (hyE : Record.RunEnd Cat K r y)
    (hcol : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0) y = false) : Record.AuxEnd Cat K r y := by
  obtain ⟨e, he, hye⟩ := hyE
  obtain ⟨i, j, off, a, u, v, hQ, hl, ha, hle, h2⟩ := (runEnd_iff htr hcov).mp ⟨e, he, hye⟩
  have hal : a ∈ Cat.letters := hl a (List.mem_of_getElem? ha)
  have hy' : y = (y.1, 0) := by ext <;> simp [h2]
  rw [hy', colAt_of_leaf (leavesFrom_nodup _ 0) hle 0] at hcol
  have hw : portWordAt (Cat.plusProgram r.program) (Cat.leafAddr r.program a, true) = [(a.1, !a.2)] := by
    simp [portWordAt, Cat.word_leafAddr r.program a hal, WordNode.dualWord]
  simp only [leafLetterF, PlusCatalogue.legTag, hw, List.length_singleton, Nat.lt_one_iff, ↓reduceIte,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some] at hcol
  rw [colF_flip hinj hal, colF_letter hinj hal] at hcol
  refine ⟨e, he, hye, ?_⟩
  unfold Record.markerAux
  rw [marker_code htr hcov hle he hye]
  unfold Record.legAux Record.legLetter
  rw [hQ]
  simp only [Option.bind_some, ha, hcol, Bool.not_false]

end Ends

/-! ## The start of the run of a labelled leaf -/

section Start

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **A labelled leaf of the program**: a letter node whose letter is no colour letter. -/
def Record.LabelLeaf (X : ℕ) : Prop :=
  ∃ c o, (Record.tws Cat K r).getD X .empty = .letter c o ∧ Cat.isColour (c, o) = false

theorem isColour_fst {a b : Letter} (h : a.1 = b.1) : Cat.isColour a = Cat.isColour b := by
  simp [PlusCatalogue.isColour, h]

/-- **The colour bit of the letter of an occurrence of a labelled leaf is unset.** -/
theorem colAt_labelLeaf (hinj : Cat.LettersApart) (hl : Cat.WordsListed r.program) {X : ℕ}
    (hX : Record.LabelLeaf (Cat := Cat) (K := K) (r := r) X) {B : OccBlock}
    (hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) :
    colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0) (blockLetter (Record.tws Cat K r) X B 0) =
      false := by
  obtain ⟨c, o, hn, hcol⟩ := hX
  have hword : (Record.tws Cat K r).word X = [(c, o)] := by
    rw [word_eq_readBefore, hn]; rfl
  have hco : (c, o) ∈ Cat.letters := hl X (c, o) (by
    show (c, o) ∈ (Record.tws Cat K r).word X
    rw [hword]; simp)
  obtain ⟨e, he, he1, bp, hbp, hbp1, hkd⟩ := hB
  have hnd := leavesFrom_nodup (Record.plusTagged Cat K r).2 0
  have hfst := portOccs_fst (Record.tws Cat K r) X bp.2 (B.off, B.rev) hkd 0 (by rw [hword]; simp)
  rw [hword] at hfst
  simp only [List.length_singleton, Nat.sub_self, ite_self, Nat.add_zero, List.getElem?_cons_zero,
    Option.map_some] at hfst
  have hx : blockLetter (Record.tws Cat K r) X B 0 = (e.1, bp.1 + B.off) := by
    simp [blockLetter, hword, he1, hbp1]
  rw [hx]
  have he' : (e.1, e.2) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 := he
  rw [colAt_of_leaf hnd he' (bp.1 + B.off)]
  have hcolF : ∀ a', (portWordAt (Cat.plusProgram r.program) bp.2)[B.off]? = some a' →
      colF Cat (P.X.letterOf a') = false := by
    intro a' ha'
    have ha'l : a' ∈ Cat.letters := port_listed hinj hl hnd bp.2 a' (List.mem_of_getElem? ha')
    have h1 : a'.1 = c := by
      have := hfst; rw [show (Record.tws Cat K r) = Cat.plusProgram r.program from rfl, ha'] at this
      simpa using this
    rw [colF_letter hinj ha'l, isColour_fst (b := (c, o)) h1, hcol]
  have hsome : ∃ a', (portWordAt (Cat.plusProgram r.program) bp.2)[B.off]? = some a' := by
    rw [show (Record.tws Cat K r) = Cat.plusProgram r.program from rfl] at hfst
    cases h' : (portWordAt (Cat.plusProgram r.program) bp.2)[B.off]? with
    | none => rw [h'] at hfst; cases hfst
    | some a' => exact ⟨a', rfl⟩
  obtain ⟨a', ha'⟩ := hsome
  cases hc : e.2 with
  | identity w =>
    rw [hc] at hbp; simp [leafPorts] at hbp; subst hbp
    simp [leafLetterF, ha', hcolF a' ha']
  | cup w =>
    rw [hc] at hbp; simp [leafPorts] at hbp; subst hbp
    simp [leafLetterF, ha', hcolF a' ha']
  | cap w =>
    rw [hc] at hbp; simp [leafPorts] at hbp; subst hbp
    simp [leafLetterF, ha', hcolF a' ha']
  | table l s t =>
    rw [hc] at hbp
    simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
    rcases hbp with rfl | rfl
    · dsimp only at ha' hcolF
      have hlt : B.off < (portWordAt (Cat.plusProgram r.program) s).length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at ha'; cases ha'
      have hget : (portWordAt (Cat.plusProgram r.program) s)[B.off] = a' := by
        rw [List.getElem?_eq_getElem hlt] at ha'; exact Option.some.inj ha'
      simp [leafLetterF, hlt, hget, hcolF a' ha']
    · dsimp only at ha' hcolF
      have hlt : B.off < (portWordAt (Cat.plusProgram r.program) t).length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at ha'; cases ha'
      have hget : (portWordAt (Cat.plusProgram r.program) t)[B.off] = a' := by
        rw [List.getElem?_eq_getElem hlt] at ha'; exact Option.some.inj ha'
      rw [show (Record.tws Cat K r) = Cat.plusProgram r.program from rfl]
      simp [leafLetterF, hlt, hget, hcolF a' ha']
  | occ k => rw [hc] at hbp; simp [leafPorts] at hbp
  | read a => rw [hc] at hbp; simp [leafPorts] at hbp
  | select ls => rw [hc] at hbp; simp [leafPorts] at hbp
  | comp f g => rw [hc] at hbp; simp [leafPorts] at hbp
  | tensor f g => rw [hc] at hbp; simp [leafPorts] at hbp

/-- **The run of the first letter of the ribbon of a labelled leaf has an auxiliary end** (Lemma 14.40: the runs are
arcs; the run carries no colour). -/
theorem Record.startFound_of (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
    (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
    (hA : Record.RunsArcs Cat K r) {root : ℕ} (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r)
    (hflat : Cat.FlatTops r.program) {X : ℕ} (hX : X < Cat.n0 r.program)
    (hlab : Record.LabelLeaf (Cat := Cat) (K := K) (r := r) X) {C : Chain} (hC : Record.chainOfF Cat K r X = some C) :
    ∃ a, Record.AuxEnd Cat K r a ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2
      (blockLetter (Record.tws Cat K r) X C.2.1 0) a := by
  obtain ⟨c, o, hn, hcol⟩ := hlab
  have hword : (Record.tws Cat K r).word X = [(c, o)] := by rw [word_eq_readBefore, hn]; rfl
  have hL : 0 < Record.flen Cat K r X := by simp [Record.flen, hword]
  have hspec := (Record.chainOfF_spec htr hcov hc hinv hflat hX hL).1 C hC
  have hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X C.2.1 :=
    (hspec.cover _).mpr (List.mem_of_mem_head? hspec.path.1)
  have hrl : RunLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2
      (blockLetter (Record.tws Cat K r) X C.2.1 0) :=
    runLetter_of_occ _ _ _ _ _ ((occLetter_iff _ _ _ 0 _).mpr ⟨by rw [hword]; simp, _, hB, rfl⟩)
  obtain ⟨a, -, -, haE, -, hxa, -, -⟩ := hA.2.1 _ hrl
  refine ⟨a, auxEnd_of_colAt htr hcov hinj haE ?_, hxa⟩
  rw [← Record.colAt_runLinked hinj htr hl hold hwt hcov hroot hwords hxa]
  exact colAt_labelLeaf hinj hl ⟨c, o, hn, hcol⟩ hB

end Start

end SymPlGH.Paper.Section14Record
