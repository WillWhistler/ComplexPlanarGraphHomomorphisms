module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivTop
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivPorts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivLens
public import SymPlGH.Paper.Section14RecordPlusRunsExpansionTotal
public import SymPlGH.Paper.Section14RecordMoveM2RunCuts
public import SymPlGH.Paper.Section14RecordMoveM2FacesCupMatch

/-!
# The content of the face of `ra` after the subdivision (Lemma 14.8)

At the face `fa` of `ra`, whose reading is cut at the letter position of the cups after the items `Pre`, the content
has target items `tgt`, cut there into `s`; the expansion of the content of `fa` after the subdivision is the old one,
renamed, with the chain of cups on the pieces placed at the cut (`m2Subdiv_top_data`); the old target has the letters
of the ports of `s.1 ++ s.2`, and the ports of `s.1` as many letters as the reading before the cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The bends of a readout leaf stay over an extended program.** -/
theorem readoutPairs_ext {r r' : Record} (hB : Backward r.program) (h : ∃ more, r'.program = r.program ++ more) :
    ∀ (d p : ℕ), p < r.program.length → ∀ off,
      Record.readoutPairs Cat r' p d off = Record.readoutPairs Cat r p d off
  | 0, _, _, _ => rfl
  | d + 1, p, hp, off => by
    obtain ⟨more, hm⟩ := h
    simp only [Record.readoutPairs]
    have hn : nodeAt r'.program p = nodeAt r.program p := by unfold nodeAt; rw [hm, getD_prefix hp]
    rw [hn]
    cases hc : nodeAt r.program p with
    | cat l x =>
      have hlx : l < p ∧ x < p := by
        have := hB p hp; unfold nodeAt at hc; rw [List.getD_eq_getElem _ _ hp] at hc; rw [hc] at this; exact this
      simp only []
      have hn' : nodeAt r'.program l = nodeAt r.program l := by unfold nodeAt; rw [hm, getD_prefix (by omega)]
      rw [hn']
      cases hc' : nodeAt r.program l with
      | cat dx z =>
        have hdz : dx < l ∧ z < l := by
          have := hB l (by omega); unfold nodeAt at hc'; rw [List.getD_eq_getElem _ _ (by omega)] at hc'
          rw [hc'] at this; exact this
        simp only []
        rw [itemLen_extend Cat ⟨more, hm⟩ (by omega), itemLen_extend Cat ⟨more, hm⟩ (by omega),
          itemLen_extend Cat ⟨more, hm⟩ (by omega), readoutPairs_ext hB ⟨more, hm⟩ d z (by omega)]
      | _ => rfl
    | _ => rfl

variable {v rs r₁ : Record} {d : ℕ} (hs : m2Subdiv v d = some rs)
include hs

/-- **The content of the face of `ra` after the subdivision, and its cut.** -/
theorem m2Subdiv_top_data (hcore : m2Core v d = some r₁) (hC₁ : RunInvCore K r₁) (hI : RunInvCore K v)
    (hcov : Record.Covered Cat K v) (hCI : v.ContentItems K)
    (hCW : ∀ f ∈ v.faces, (nodeValue K v f.2.2).tgt = (Record.faceReading f).flatMap v.itemWord)
    (hl : Cat.WordsListed v.program) (hold : Cat.OldWords v.program) (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (hps : intervalPieces (v.m2Fz d) ≠ []) {fa : ℕ} (hfa : fa < v.faces.length)
    (hraIn : v.m2Ra d ∈ (v.faces[fa]).1) {Pre Rest : List RItem}
    (hread : Record.faceReading (v.faces[fa]) = Pre ++ Rest) (hpos : itemLetters v.program Pre = v.m2Pos d) :
    ∃ tgt s, v.exprLegs K (v.faces[fa]).2.2 = some ([], tgt) ∧ splitItems v.program (v.m2Pos d) tgt = some s ∧
      Record.tagF Cat K rs fa = Cat.chainE rs.program (renameP (extRen Cat v rs) (Record.tagF Cat K (v.m2Relab d) fa))
        (Cat.cupDatas rs.program s (v.m2Pn d) (v.m2Pn d).length) ∧
      (runTgt (Cat.plusProgram (v.m2Relab d).program) (Record.tagF Cat K (v.m2Relab d) fa) 0).length =
        Cat.pLen rs.program (Cat.ports rs.program (s.1 ++ s.2)) ∧
      Cat.pLen rs.program (Cat.ports rs.program s.1) = (slotsOf Cat v Pre).length := by
  have hmem : v.faces[fa] ∈ v.faces := List.getElem_mem hfa
  have hface : ∃ f ∈ v.faces, v.m2Ra d ∈ f.1 := ⟨_, hmem, hraIn⟩
  have hcf : v.m2CupFace d = v.faces[fa] := m2CupFace_eq hI hmem hraIn
  -- the cut of the content
  have hcut : ∀ tgt, v.exprLegs K (v.m2CupFace d).2.2 = some ([], tgt) →
      ∃ s, splitItems v.program (v.m2Pos d) tgt = some s := by
    intro tgt htgt
    obtain ⟨its, hlits, hF⟩ := hCI _ hmem
    rw [hread] at hF
    rw [hcf, hlits] at htgt
    obtain rfl : its.flatten = tgt := (Prod.mk.inj (Option.some.inj htgt)).2
    obtain ⟨itsP, itsS, _, _, _, hsp⟩ := splitItems_of_groups _ hF (items_word_ne hI hlits)
    rw [← hpos]; exact ⟨_, hsp⟩
  have hne : ∀ p < rs.program.length, rs.program.word p ≠ [] := by
    rw [m2Subdiv_program_core hs hcore]; exact hC₁.wordsNonempty
  have hpn : v.m2Pn d ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [Record.m2Pn, length_pieceNodes, List.length_nil] at this
    exact hps (List.eq_nil_of_length_eq_zero this)
  obtain ⟨la, hla⟩ := hI.contentLegs _ (m2CupFace_mem hface).1
  have hsome := Record.plusFrom_some (Cat := Cat) hl hold hI.typed hcov hla
  obtain ⟨tgt, s, hlc, hsp, htop⟩ := m2Subdiv_tagged_top' hs hCat hK hI hcov hface hcut hne hpn hsome
  rw [hcf] at hlc
  have hct : Record.faceContent v fa = (v.faces[fa]).2.2 := faceContent_getElem hfa
  have hX : Record.tagF Cat K (v.m2Relab d) fa = Record.nodeTagged Cat K v (v.m2CupFace d).2.2 := by
    rw [tagF_m2Relab, hcf]; unfold Record.tagF; rw [hct]
  refine ⟨tgt, s, hlc, hsp, ?_, ?_, ?_⟩
  · show Record.nodeTagged Cat K rs (Record.faceContent rs fa) = _
    rw [m2Subdiv_faceContent hs hfa, if_pos hraIn, hX, ← htop, Record.m2CupTop, hcf]
  · obtain ⟨src', tgt', he, -, -, hon⟩ := hI.typed _ (content_lt_core hI hfa)
    rw [hct, hlc] at he; cases he
    have hon' : ∀ it ∈ tgt, it.InProgram v.program := fun it hit => hon it (List.mem_append_right _ hit)
    obtain ⟨e, -⟩ := splitItems_spec v.program _ _ _ hsp
    rw [hX]
    show (runTgt (Cat.plusProgram v.program) _ 0).length = _
    rw [(Record.nodeTagged_lengths (c := (v.m2CupFace d).2.2) hl hold hI.typed hcov (by rw [hcf]; exact hlc) 0).2, ← e,
      pLen_ports_flat _ _ hon']
    obtain ⟨more, hm⟩ := m2Subdiv_program_ext hs
    rw [hm, pLen_ports_flat _ _ (fun it hit => (hon' it hit).append _), flatLenItems_ext _ _ _ hon']
  · obtain ⟨src', tgt', he, -, hw, hon⟩ := hI.typed _ (content_lt_core hI hfa)
    rw [hct, hlc] at he; cases he
    have hon' : ∀ it ∈ tgt, it.InProgram v.program := fun it hit => hon it (List.mem_append_right _ hit)
    obtain ⟨e, -⟩ := splitItems_spec v.program _ _ _ hsp
    have hon1 : ∀ it ∈ s.1, it.InProgram v.program := fun it hit => hon' it (by rw [e]; exact List.mem_append_left _ hit)
    obtain ⟨more, hm⟩ := m2Subdiv_program_ext hs
    rw [hm, pLen_ports_flat _ _ (fun it hit => (hon1 it hit).append _), flatLenItems_ext _ _ _ hon1]
    refine flatLen_cut_prefix Cat hsp (Rest := Rest) ?_ hpos
    rw [hw, hct, hCW _ hmem, hread]

end SymPlGH.Paper.Section14Record
