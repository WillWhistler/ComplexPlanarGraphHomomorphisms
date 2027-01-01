module

public import SymPlGH.Paper.Section14RecordPlusRunsCupSubGeneric
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivData
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivRelab
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChainFields
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeLegs
public import SymPlGH.Paper.Section14RecordMoveM2Assembly

/-!
# The subdivision is a subdivision by cups and a crossing (Lemma 14.8)

When the moved interval has a piece, the subdivision of the view of the rotated record is a subdivision by cups and a
crossing of the re-rooted record (`m2Subdiv_cupSub_of`, `Record.CupSub`, an instance of `Record.cupSub_of_chain`): the faces away from `ra` expand as before,
renamed; the face `fa` of `ra` expands to the chain of cups on the pieces at the cut `A`, the letters of the ports of
the items before the cut; the moved letters of the white face around `z` are replaced by the far side of `K₀`, and read
with the near side in `fa` at `A` (given as the shape of the readings); the crossings are those of the re-rooted
record with `K₀` by the node `Y` of the string of the pieces, which has as many letters as the moved items.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem flatMap_zip_congr {α β γ : Type} {F : α → List γ} {G : β → List γ} :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length → (∀ y ∈ l₁.zip l₂, F y.1 = G y.2) →
      l₁.flatMap F = l₂.flatMap G
  | [], [], _, _ => rfl
  | a :: l₁, b :: l₂, hl, h => by
    simp only [List.flatMap_cons]
    rw [h (a, b) (by simp), flatMap_zip_congr l₁ l₂ (by simpa using hl) fun y hy => h y (by simp [hy])]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- **The pieces written as nodes spell the string of the pieces.** -/
theorem itemsWord_fwdItems_pieceNodes {ws : WordProgram} (hB : Backward ws) (ps : List (ℕ × Bool))
    (hps : ∀ x ∈ ps, x.1 < ws.length) (more : WordProgram) :
    itemsWord ((writePieces ws ps).1 ++ more) (fwdItems (pieceNodes ws ps)) = piecesWord ws ps := by
  have hz := pieceNodes_word hB ps hps
  unfold itemsWord fwdItems piecesWord
  rw [List.flatMap_map]
  refine flatMap_zip_congr _ _ (length_pieceNodes ws ps) fun y hy => ?_
  obtain ⟨h1, h2⟩ := hz y hy
  simp only [Item.word]
  rw [WordProgram.word_append _ _ h1, h2]

variable {v rs r₁ : Record} {d : ℕ} (hs : m2Subdiv v d = some rs)
include hs

/-- **The ports of the pieces have as many letters as the moved items.** -/
theorem m2Subdiv_pLen_pieces (hcore : m2Core v d = some r₁) (hI : RunInvCore K v)
    (hps : intervalPieces (v.m2Fz d) ≠ []) :
    Cat.pLen rs.program (Cat.ports rs.program (fwdItems (v.m2Pn d))) =
      ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length := by
  have hlt := m2Pieces_below (d := d) hI
  have hon : ∀ it ∈ fwdItems (v.m2Pn d), it.InProgram rs.program := by
    intro it hit
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hit
    have := m2Pn_below hI hcore p hp
    rw [← m2Subdiv_program_core hs hcore] at this
    exact this
  rw [pLen_ports_flat _ _ hon, ← m2Subdiv_itemLen_Y Cat hs hI.backward hps hlt]
  unfold flatLenItems Record.itemLen
  have hwy : v.m2Wy d = writePieces v.program (intervalPieces (v.m2Fz d)) := by
    unfold Record.m2Wy m2Write; rw [if_neg hps]
  obtain ⟨m₂, h₂⟩ := RTree.norm_grow
    (m2Merge (intervalPieces (v.m2Fz d)) (2 * v.keyBound) (v.m2Wy d).2 (v.m2Tx d) (v.m2Tx' d))
    ((v.m2Wy d).1, 2 * v.keyBound + 1)
  have hprog : rs.program = (writePieces v.program (intervalPieces (v.m2Fz d))).1 ++ m₂ := by
    rw [m2Subdiv_program hs]; unfold Record.m2Nf; rw [h₂, hwy]
  rw [m2Subdiv_program hs, m2Nf_word_pieces' hI.backward hps hlt, ← m2Subdiv_program hs, hprog]
  unfold Record.m2Pn
  rw [itemsWord_fwdItems_pieceNodes hI.backward _ hlt]

/-- **The subdivision is a subdivision by cups and a crossing**, given the shape of its readings. -/
theorem m2Subdiv_cupSub_of (hcore : m2Core v d = some r₁) (hC₁ : RunInvCore K r₁) (hI : RunInvCore K v)
    (hcov : Record.Covered Cat K v) (hCI : v.ContentItems K)
    (hCW : ∀ f ∈ v.faces, (nodeValue K v f.2.2).tgt = (Record.faceReading f).flatMap v.itemWord)
    (hl : Cat.WordsListed v.program) (hold : Cat.OldWords v.program) (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (hps : intervalPieces (v.m2Fz d) ≠ []) {fa fW : ℕ} (hfa : fa < v.faces.length) (hfW : fW < v.faces.length)
    (hraIn : v.m2Ra d ∈ (v.faces[fa]).1) (hraNot : ∀ g (hg : g < v.faces.length), g ≠ fa → v.m2Ra d ∉ (v.faces[g]).1)
    {Pre Rest : List RItem} (hread : Record.faceReading (v.faces[fa]) = Pre ++ Rest)
    (hpos : itemLetters v.program Pre = v.m2Pos d) (u : ℕ)
    (hsO : ∀ g < v.faces.length, g ≠ fa → g ≠ fW → Record.readingSlots Cat rs g = Record.readingSlots Cat (v.m2Relab d) g)
    (hsW : fW ≠ fa → Record.readingSlots Cat rs fW = replL u (farSlots (2 * v.keyBound)
      ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length) (Record.readingSlots Cat (v.m2Relab d) fW))
    (hsA : Record.readingSlots Cat rs fa = insL (slotsOf Cat v Pre).length
      (((Record.readingSlots Cat (v.m2Relab d) fW).drop u).take ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length ++
        nearSlots (2 * v.keyBound) ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length)
      (if fa = fW then replL u (farSlots (2 * v.keyBound) ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length)
        (Record.readingSlots Cat (v.m2Relab d) fa) else Record.readingSlots Cat (v.m2Relab d) fa))
    (huL : u + ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length ≤
      (Record.readingSlots Cat (v.m2Relab d) fW).length)
    (hAle : (slotsOf Cat v Pre).length ≤ (Record.readingSlots Cat (v.m2Relab d) fa).length)
    (hapart : fa = fW → (slotsOf Cat v Pre).length ≤ u ∨
      u + ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length ≤ (slotsOf Cat v Pre).length)
    (hcross : ∀ κ p, (κ, p) ∈ Record.crossingItems rs ↔
      (κ = 2 * v.keyBound ∧ p = (v.m2Wy d).2) ∨ (κ, p) ∈ Record.crossingItems (v.m2Relab d))
    (hcrossRel : ∀ κ p, (κ, p) ∈ Record.crossingItems (v.m2Relab d) → κ ≠ 2 * v.keyBound ∧ p < v.program.length)
    (hreads : ∀ κ p e, (κ, p, e) ∈ Record.readoutItems rs ↔ (κ, p, e) ∈ Record.readoutItems (v.m2Relab d))
    (hreadRel : ∀ κ p e, (κ, p, e) ∈ Record.readoutItems (v.m2Relab d) → κ ≠ 2 * v.keyBound ∧ p < v.program.length)
    (hfreshS : ∀ g < v.faces.length, ∀ t ∈ Record.readingSlots Cat (v.m2Relab d) g, t.1 ≠ 2 * v.keyBound) :
    ∃ A tr CF, Record.CupSub Cat K (v.m2Relab d) rs fa fW u ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length
      (2 * v.keyBound) (v.m2Wy d).2 A tr CF := by
  obtain ⟨tgt, s, -, -, htagA, hX, hA⟩ := m2Subdiv_top_data hs hcore hC₁ hI hcov hCI hCW hl hold hCat hK hps hfa hraIn
    hread hpos
  have hlen : (v.m2Relab d).faces.length = v.faces.length := m2Relab_faces_length
  obtain ⟨more, hm⟩ := m2Subdiv_program_ext hs
  have hexprs : rs.exprs = v.exprs ++ (cupChain (v.m2Nf d).2.1.1 (v.m2Pn d) (v.m2CupFace d).2.2 (v.m2Pos d)
      v.exprs.length ++ cupChain (v.m2Nf d).2.1.1 (v.m2Pn d) (v.m2Form d).map (v.m2Pos d)
        (v.exprs.length + (v.m2Pn d).length)) := by
    rw [m2Subdiv_exprs hs, List.append_assoc]
  have hes : ∀ e ∈ cupChain (v.m2Nf d).2.1.1 (v.m2Pn d) (v.m2CupFace d).2.2 (v.m2Pos d) v.exprs.length ++
      cupChain (v.m2Nf d).2.1.1 (v.m2Pn d) (v.m2Form d).map (v.m2Pos d) (v.exprs.length + (v.m2Pn d).length),
      e.NoLegs := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨p, a', i', rfl⟩ := cupChain_placeCup _ _ _ _ _ e he; trivial
    · obtain ⟨p, a', i', rfl⟩ := cupChain_placeCup _ _ _ _ _ e he; trivial
  have hR0 := m2Subdiv_ren (Cat := Cat) hs hCat hI.backward
  have hR : ProgRename (Cat.plusProgram (v.m2Relab d).program) (Cat.plusProgram rs.program) (extRen Cat v rs) := hR0
  exact ⟨_, _, _, Record.cupSub_of_chain (r := v.m2Relab d) hR hK
    hI.backward hI.exprsBelow hm hexprs hes (by rw [m2Subdiv_faces_length hs, hlen]) (by rw [hlen]; exact hfa)
    (by rw [hlen]; exact hfW)
    (fun f hf hne => m2Subdiv_tagF_old hs hCat hK hI hcov (by rwa [hlen] at hf) (hraNot f (by rwa [hlen] at hf) hne))
    s (v.m2Pn d) htagA hX rfl (m2Subdiv_pLen_pieces hs hcore hI hps)
    (fun f hf => by
      have hf' : f < v.faces.length := by rwa [hlen] at hf
      rw [length_readingSlots_m2Relab v d hf', tagF_m2Relab]
      exact length_runTgt_tagF hI hcov hl hold hCW hf')
    (fun f hf hne hneW => hsO f (by rwa [hlen] at hf) hne hneW) hsW (by rw [hA]; exact hsA) huL
    (by rw [hA]; exact hAle) (fun h => by rw [hA]; exact hapart h) hcross hcrossRel hreads hreadRel
    (m2Subdiv_itemLen_Y Cat hs hI.backward hps (m2Pieces_below (d := d) hI))
    (fun f hf t ht => hfreshS f (by rwa [hlen] at hf) t ht)⟩

end SymPlGH.Paper.Section14Record

