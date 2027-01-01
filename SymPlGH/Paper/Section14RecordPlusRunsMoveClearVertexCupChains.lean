module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexSegs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexAlignProof
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexChainDefs

/-!
# The two halves of a cup at a gap, on one chain (Theorem 14.10, Lemma 14.23)

The content of a face after the clearing is its old content with the cups of its atoms placed (`clear_face_segs`), so
its target is read by the segments that follow the atoms (`seg_main`). At a gap of the cleared tree the first half of
its cup ends the item before the gap and the second half starts the item after it; the reading reads both halves at
the places of the two segments of the cup, so an occurrence in the node of the cup at the first half is chained, by
the step at the reading, through the identities back to the cup and forward to the second half, and by the step at
the reading to the second item (`clearCupChains_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Even.Open

section Data

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record}
  {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}

/-- **The content of a face after the clearing**: its old content with the cups of the atoms of the face placed, on
the items of its old content, which spell the old atoms one by one. -/
theorem clear_face_segs (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hs : ClearSpot r x)
    (hS : StageInv K letters r) (hfs : r.FormsSound K Kt) (hcov : Record.Covered Cat K r)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hfc : FaceCover Cat K (r.clearGrown x))
    (hd : r.clearData x = some (ρ, ch, gp, ws)) {f : ℕ} (hf : f < r.faces.length) :
    ∃ its' : List (List Item),
      Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent (r.clearVertex x) f) =
        Cat.chainE ws (Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f))
          (cupChainData Cat ws its'.flatten
            (atomCups ws (tokAtoms (r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[f])) 0)) ∧
      Cupped (tokAtoms (r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[f])) ∧
      (∀ a ∈ tokAtoms (r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[f]), a.isCorner = false) ∧
      (∀ P, CAtom.cupA P ∈ tokAtoms (r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[f]) →
        P < ws.length ∧ ws.word P ≠ []) ∧
      List.Forall₂ (fun (a : CAtom) (l : List Item) => itemsWord ws l = a.word ws)
        (cleanA (tokAtoms (r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[f]))) its' ∧
      (∀ l ∈ its', ∀ it ∈ l, it.InProgram ws ∧ it.word ws ≠ []) ∧
      (∀ l ∈ its', ∀ it ∈ l, it.InProgram r.program) ∧
      (r.clearGrown x).exprLegs K (Record.faceContent (r.clearGrown x) f) = some ([], its'.flatten) ∧
      (r.clearGrown x).program = ws ∧
      Record.readingSlots Cat (r.clearGrown x) f =
        (Record.faceReading r.faces[f]).flatMap (oldSlotsOf fun it => Record.itemLen Cat (r.clearGrown x) it.node) ∧
      (∀ it inv, Record.itemLen Cat (r.clearGrown x) (it.unren r.freshKey).node = (CAtom.old it inv).flen Cat ws) := by
  obtain ⟨m, hm, hx⟩ := hs.x_at
  set secs := splitCorners (chainToks ch gp)
  set fr := r.faces[f]
  set FT := r.faceTok x secs.length fr
  set its' := r.contentIts K hS.contentItems f
  obtain ⟨hl₀, -, htag, -⟩ := clearVertex_content_chain (Kt := Kt) hCat hK hs hS hfs hcov hl hold hd hf
  obtain ⟨hlc, hfit⟩ := r.contentIts_spec K hS.contentItems hf
  have hc₀ : fr.2.2 < r.exprs.length := by
    obtain ⟨fm, hfm, hn⟩ := hfs.2 _ (List.getElem_mem hf); have := (hfs.1 fm hfm).1; rw [hn] at this; exact this
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := face_atoms hs hS hd (r'' := r.clearBase x ch gp ws) rfl rfl hm hx
    (List.getElem_mem hf) 0
  have hP := face_cups_ok hs hS hd hm hx (List.getElem_mem hf) a₂
  have hA : tokAtoms FT = r.faceAtoms x secs (splitAC ((r.cvTree x).midA none r.cvState)) fr := by
    have e : tokAtoms FT = (FT.flatMap Prod.snd).map PAtom.erase := by simp [tokAtoms, List.map_flatMap]
    rw [e, faceTok_atoms hs hS hd, faceAtomsP_erase, hub_splitAP_erase]
  have hcups : clearFaceCups r ws x secs fr = atomCups ws (tokAtoms FT) 0 := by rw [hA]; exact a₅.symm
  obtain ⟨-, more, hws⟩ := clearData_program hd hS.backward hS.treesBelow hS.fit
  have hg : (r.clearGrown x) = { r with program := ws } := by unfold Record.clearGrown; rw [hd]
  -- the items of the content
  have hne := content_items_nonempty hS hlc hc₀
  have hits : ∀ l ∈ its', ∀ it ∈ l, it.InProgram ws ∧ it.word ws ≠ [] := by
    intro l hl' it hit
    have h₁ := (hne l hl').2 it hit
    refine ⟨?_, ?_⟩
    · cases it with
      | node i b => simp only [Item.InProgram] at h₁ ⊢; rw [hws]; simp; omega
      | wire a => trivial
    · rw [hws, Item.word_append _ _ _ h₁]; exact (hne l hl').1 it hit
  have hw : itemsWord r.program its'.flatten = (Record.faceReading fr).flatMap r.itemWord := by
    have := Record.itemsWord_faceTarget hS hf (s := []) (t := its'.flatten) (by
      simpa [Record.faceContent, List.getElem?_eq_getElem hf] using hlc)
    simpa [List.getElem?_eq_getElem hf] using this
  have hfit' : List.Forall₂ (fun it l => itemsWord r.program l = r.itemWord it) (Record.faceReading fr) its' :=
    forall₂_words_of_flatten (itemsWord r.program) r.itemWord (fun a b => by simp [itemsWord]) rfl _ _
      (cvForall₂_imp_right_mem hfit fun it l _ h => by rw [h, length_itemWord_S]) (by
        rw [← hw])
  have hf₂ : List.Forall₂ (fun (a : CAtom) (l : List Item) => itemsWord ws l = a.word ws) (cleanA (tokAtoms FT)) its' := by
    have hfit'' : List.Forall₂ (fun it l => itemsWord ws l = r.itemWord it) (Record.faceReading fr) its' :=
      cvForall₂_imp_right_mem hfit' fun it l hl' h => by
        rw [hws, itemsWord_append_prog _ _ _ (hne l hl').2, h]
    rw [hA]
    exact cvForall₂_comp (fun a it l h₁ h₂ => by rw [h₂, h₁]) a₄ hfit''
  have hInIts : ∀ it ∈ its'.flatten, it.InProgram ws := fun it hi => by
    obtain ⟨l, hl', hi⟩ := List.mem_flatten.mp hi; exact (hits l hl' it hi).1
  have hp₀ : (r.clearGrown x).program = ws := by rw [hg]
  have hf₀ : f < (r.clearGrown x).faces.length := by rw [hg]; exact hf
  have hcover := hfc f hf₀ its'.flatten hl₀
  rw [hp₀] at hcover
  obtain ⟨hS₁, hS₂, -⟩ := hcover
  have hRS : (Record.readingSlots Cat (r.clearGrown x) f).length =
      (runTgt (Cat.plusProgram ws) (Record.nodeTagged Cat K (r.clearGrown x)
        (Record.faceContent (r.clearGrown x) f)) 0).length := by
    rw [← hS₂]; simp [tgtL]
  have hlen : (runTgt (Cat.plusProgram ws) (Record.nodeTagged Cat K (r.clearGrown x)
      (Record.faceContent (r.clearGrown x) f)) 0).length = flatLenItems (Cat := Cat) (ws := ws) its'.flatten := by
    rw [← hRS, hS₁, hp₀, pLen_ports_flatW _ hInIts]; rfl
  have ha₂ : Cupped (tokAtoms FT) := by rw [hA]; exact a₂
  have ha₃ : ∀ a ∈ tokAtoms FT, a.isCorner = false := by rw [hA]; exact a₃
  have hP' : ∀ P, CAtom.cupA P ∈ tokAtoms FT → P < ws.length ∧ ws.word P ≠ [] := by
    rw [hA]; intro P hm'; exact ⟨(hP P hm').1, (hP P hm').2.2⟩
  refine ⟨its', by rw [htag, hcups], ha₂, ha₃, hP', hf₂, hits, fun l hl' it hit => (hne l hl').2 it hit, hl₀, hp₀, ?_, ?_⟩
  · unfold Record.readingSlots
    rw [show (r.clearGrown x).faces = r.faces by rw [hg]]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf, Option.getD_some]
    rfl
  · intro it inv
    have e : (it.unren r.freshKey).node = it.node := by unfold RItem.unren; split <;> rfl
    simp only [Record.itemLen, e, hp₀, CAtom.flen, CAtom.word, flatW_itemWordS_length]

end Data

section Gap

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {letters : List ℕ} {r : Record}
  {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}

/-- **A gap of the cleared tree is read by a face**, with the items on both sides. -/
theorem cup_gap_face (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
    {pre post : List (CTok × List PAtom)} {itA itB : RItem} {A' B : List PAtom} {P : ℕ} {S : List CAtom}
    (hhub : r.hubTok x = pre ++ (CTok.item itA, A' ++ [PAtom.cupA P S]) :: (CTok.gap (some P), [PAtom.gapM (some P)]) ::
      (CTok.item itB, PAtom.cupB P S :: B) :: post) :
    ∃ fi, ∃ hfi : fi < r.faces.length, ∃ preF postF : List (CTok × List PAtom),
      r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[fi] =
        preF ++ (CTok.item itA, A' ++ [PAtom.cupA P S]) :: (CTok.gap (some P), [PAtom.gapM (some P)]) ::
          (CTok.item itB, PAtom.cupB P S :: B) :: postF := by
  obtain ⟨m, hm, hx⟩ := hs.x_at
  obtain ⟨hl₁, -⟩ := hub_secs_length hs hS hd hm hx
  set secs := splitCorners (chainToks ch gp) with hsecs
  -- the sector of the gap
  obtain ⟨hj, sp, sq, hpiece, -, ⟨after, hpost, hafter⟩⟩ :=
    splitBy_locate (fun tk : CTok × List PAtom => tk.1.isCornerB) pre (CTok.item itA, A' ++ [PAtom.cupA P S])
      ((CTok.gap (some P), [PAtom.gapM (some P)]) :: (CTok.item itB, PAtom.cupB P S :: B) :: post) rfl
  rw [← hhub] at hj hpiece
  set j := markCount (fun tk : CTok × List PAtom => tk.1.isCornerB) pre
  obtain ⟨sq', rfl⟩ : ∃ sq', sq = (CTok.gap (some P), [PAtom.gapM (some P)]) ::
      (CTok.item itB, PAtom.cupB P S :: B) :: sq' := by
    rcases sq with _ | ⟨z₁, _ | ⟨z₂, sq'⟩⟩
    · simp only [List.nil_append] at hpost
      have := hafter (CTok.gap (some P), [PAtom.gapM (some P)]) (by rw [← hpost]; simp); simp [CTok.isCornerB] at this
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpost
      obtain ⟨rfl, hpost⟩ := hpost
      have := hafter (CTok.item itB, PAtom.cupB P S :: B) (by rw [← hpost]; simp); simp [CTok.isCornerB] at this
    · simp only [List.cons_append, List.cons.injEq] at hpost
      obtain ⟨rfl, rfl, -⟩ := hpost
      exact ⟨sq', rfl⟩
  have hlenS : (r.hubSecTok x).length = secs.length := by
    have := congrArg List.length (hubTok_split_toks hs hS hd); simpa using this
  have hjn : j < (r.hubSecs x).length := by rw [← hl₁, ← hlenS]; exact hj
  -- a face reading it
  obtain ⟨f₀, hf₀, q, hq, hρ⟩ := hs.sectorsRead ((j + m) % (r.hubSecs x).length) (Nat.mod_lt _ (by omega))
  obtain ⟨j', hsx⟩ : ∃ j', r.graph.sectorOf x secs.length (r.graph.R q.1.2) = some j' := by
    have := sectorOf_back hs.orbit hm hx hρ
    rw [← hl₁] at this
    exact Option.isSome_iff_exists.mp this
  have hj' : j' = j := by
    have h₁ := sectorOf_shift hs.orbit hs.orbit_inj hx (by rw [← hl₁]; exact hsx)
    rw [hρ] at h₁
    have hj'n := (sectorOf_some hsx).1
    exact mod_shift_inj (by omega) hjn (Option.some.inj h₁).symm
  subst hj'
  obtain ⟨fi, hfi, rfl⟩ := List.getElem_of_mem hf₀
  obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem (List.mem_reverse.mpr hq)
  have hslot : r.slotTok x secs.length q = (q.2.take (r.slotK q)).map
      (fun it => (CTok.item it, [PAtom.old it (invR r.rtrees it.key)])) ++ (r.hubSecTok x).getD j [] := by
    unfold Record.slotTok; rw [hsx]
  have eFT : r.faceTok x secs.length r.faces[fi] =
      (L₁.flatMap (r.slotTok x secs.length) ++ (q.2.take (r.slotK q)).map
        (fun it => (CTok.item it, [PAtom.old it (invR r.rtrees it.key)])) ++ sp) ++
      (CTok.item itA, A' ++ [PAtom.cupA P S]) :: (CTok.gap (some P), [PAtom.gapM (some P)]) ::
        (CTok.item itB, PAtom.cupB P S :: B) :: (sq' ++ L₂.flatMap (r.slotTok x secs.length)) := by
    unfold Record.faceTok
    rw [hL, List.flatMap_append, List.flatMap_cons, hslot]
    simp only [Record.hubSecTok] at hpiece ⊢
    rw [hpiece]
    simp
  exact ⟨fi, hfi, _, _, eFT⟩

end Gap

/-! ## The chains of the diagram from the chains of a content -/

section Diagram

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

theorem cv_plusProgram_getD_empty (ws : WordProgram) :
    (Cat.plusProgram ws).getD (Cat.emptyAddr ws) .empty = .empty := by
  unfold PlusCatalogue.plusProgram PlusCatalogue.plusProgram0 PlusCatalogue.emptyAddr PlusCatalogue.n0
  simp [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right]

/-- An old node has no occurrence in the empty port. -/
theorem cv_portOccs_emptyAddr (ws : WordProgram) {i : ℕ} (hi : i < ws.length) :
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws i) (Cat.emptyAddr ws, false) = [] := by
  have hlt := Cat.flatAddr_lt ws i hi
  have hne : Cat.emptyAddr ws ≠ Cat.flatAddr ws i := by
    unfold PlusCatalogue.emptyAddr PlusCatalogue.n0; omega
  unfold portOccs
  simp only
  unfold subOcc
  rw [if_neg hne, cv_plusProgram_getD_empty]
  rfl

/-- **A chain of occurrences in the content of a face is a chain of the diagram.** -/
theorem wChainLinked_content {r : Record} {q f : ℕ} (hf : f < r.faces.length) {B B' : OccBlock}
    (h : ChainLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f))
      (Cat.flatAddr r.program q) B B') :
    Record.WChainLinked Cat K r q (.content f B) (.content f B') := by
  induction h with
  | rel a b hab =>
    exact Relation.EqvGen.rel _ _ ⟨⟨hf, hab.1⟩, ⟨hf, hab.2.1⟩, ⟨rfl, hab.2.2⟩⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **The step at the reading**: an occurrence in the content whose letters stand at the places of the target where
the reading reads the letters of an occurrence in an item. -/
theorem wStep_reading {r : Record} {q f : ℕ} (hf : f < r.faces.length) {B : OccBlock} {κ c off : ℕ} {rev : Bool}
    (h : ∀ p < Record.itemLen Cat r q, ∃ (j : ℕ) (b : Bool),
      (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0)[j]? =
        some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p, b) ∧
      (Record.readingSlots Cat r f)[j]? = some (κ, c, if rev then off + Record.itemLen Cat r q - 1 - p else off + p)) :
    Record.WStep Cat K r q (.content f B) (.side κ c off rev) := by
  intro p hp
  obtain ⟨j, b, h₁, h₂⟩ := h p hp
  exact ⟨hf, j, b, h₁, h₂⟩

theorem flatMap_mid_getElem? {α β : Type} (g : α → List β) (U₁ U₂ : List α) (s : α) {j : ℕ} (hj : j < (g s).length) :
    ((U₁ ++ s :: U₂).flatMap g)[(U₁.flatMap g).length + j]? = (g s)[j]? := by
  rw [List.flatMap_append, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.flatMap_cons,
    List.getElem?_append_left hj]

theorem map_shape_split {segs : List TgtSeg} {T₁ T₂ : List SegShape} {a b : SegShape}
    (h : segs.map TgtSeg.shape = T₁ ++ a :: b :: T₂) :
    ∃ U₁ sA sB U₂, segs = U₁ ++ sA :: sB :: U₂ ∧ U₁.map TgtSeg.shape = T₁ ∧ sA.shape = a ∧ sB.shape = b := by
  obtain ⟨U₁, R, rfl, h₁, h₂⟩ := List.map_eq_append_iff.mp h
  obtain ⟨sA, R', rfl, h₃, h₄⟩ := List.map_eq_cons_iff.mp h₂
  obtain ⟨sB, U₂, rfl, h₅, -⟩ := List.map_eq_cons_iff.mp h₄
  exact ⟨U₁, sA, sB, U₂, rfl, h₁, h₃, h₅⟩

theorem flatMap_segLetters_shapes (W : WordProgram) {U : List TgtSeg} {T : List SegShape} (ws : WordProgram)
    (hW : W = Cat.plusProgram ws) (h : U.map TgtSeg.shape = T) :
    (U.flatMap (segLetters W)).length = shapesLen (Cat := Cat) (ws := ws) T := by
  subst h; subst hW
  rw [length_flatMap_segLetters]
  simp [shapesLen, List.map_map, Function.comp_def, TgtSeg.shape]

end Diagram

/-! ## The two halves of a cup -/

section Cups

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record}
  {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}

theorem tokAtoms_gap (preF postF : List (CTok × List PAtom)) (itA itB : RItem) (A' B : List PAtom) (P : ℕ)
    (S : List CAtom) :
    tokAtoms (preF ++ (CTok.item itA, A' ++ [PAtom.cupA P S]) :: (CTok.gap (some P), [PAtom.gapM (some P)]) ::
      (CTok.item itB, PAtom.cupB P S :: B) :: postF) =
      (tokAtoms preF ++ A'.map PAtom.erase) ++ .cupA P :: .gapM (some P) :: .cupB P ::
        (B.map PAtom.erase ++ tokAtoms postF) := by
  simp [tokAtoms, PAtom.erase]

/-- The places of the reading before a token are the letters of its atoms. -/
theorem tokSlots_len_atoms (T : List (CTok × List PAtom)) (hT : ∀ tk ∈ T, FaceTokOK tk) :
    (T.flatMap (tokSlots Cat ws)).length = (Cat.flatW (atomsWord ws (tokAtoms T))).length := by
  rw [length_tokSlots_flatMap Cat ws T hT 0 0, length_tagsOf Cat ws _ 0 0 (tokAtoms_noCorner T hT)]

theorem atoms_base_len (preF : List (CTok × List PAtom)) (hT : ∀ tk ∈ preF, FaceTokOK tk) (A' : List PAtom) :
    (preF.flatMap (tokSlots Cat ws)).length + patomsFlen Cat ws A' =
      (Cat.flatW (atomsWord ws (tokAtoms preF ++ A'.map PAtom.erase))).length := by
  rw [tokSlots_len_atoms preF hT]
  simp [patomsFlen, patomsWord, atomsWord, Cat.flatW_append]

/-- **The two halves of the cup at a gap carry each occurrence in the node of the cup on one chain of steps.** -/
theorem clearCupChains_of (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hs : ClearSpot r x)
    (hS : StageInv K letters r) (hfs : r.FormsSound K Kt) (hcov : Record.Covered Cat K r)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hfc : FaceCover Cat K (r.clearGrown x))
    (hd : r.clearData x = some (ρ, ch, gp, ws)) : ClearCupChains Cat K r x ws := by
  intro pre post itA itB A' B P S hhub q hq kd hkd hA hB
  obtain ⟨-, hprog, -, -⟩ := clearVertex_extends hS hd
  have hqw : q < ws.length := hprog ▸ hq
  obtain ⟨fi, hfi, preF, postF, eFT⟩ := cup_gap_face hs hS hd hhub
  have hfi' : fi < (r.clearVertex x).faces.length := by rw [clearVertex_faces_length]; exact hfi
  obtain ⟨its', htag, hcup, hco, hP, hf₂, hits, -, -, -, -, -⟩ :=
    clear_face_segs (Kt := Kt) hCat hK hs hS hfs hcov hl hold hfc hd hfi
  set FT := r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[fi] with hFT
  set W := Cat.plusProgram ws with hW
  set Q := Cat.flatAddr ws q with hQ
  set E₀ := Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) fi) with hE₀
  have hE : portOccs W Q (Cat.emptyAddr ws, false) = [] := cv_portOccs_emptyAddr ws hqw
  obtain ⟨segs, hinv, hshp⟩ := seg_main Q E₀ hE hcup hco hP hf₂ hits
  have hok := faceTok_ok hs hS hd r.faces[fi]
  rw [← hFT, eFT] at hok
  have hAt := tokAtoms_gap preF postF itA itB A' B P S
  rw [← eFT] at hAt
  obtain ⟨T₁, ℓ, k', T₂, hT, hlT⟩ := atomShapes_cup hshp _ P _ hAt
  obtain ⟨U₁, sA, sB, U₂, hsegs, hU₁, hsA, hsB⟩ := map_shape_split hT
  have hPin : CAtom.cupA P ∈ tokAtoms FT := by rw [hAt]; simp
  obtain ⟨hPl, -⟩ := hP P hPin
  -- the invariant of the segments
  have hmA : sA ∈ segs := by rw [hsegs]; simp
  have hmB : sB ∈ segs := by rw [hsegs]; simp
  have horgA : sA.org = some (ℓ, false, k') := congrArg (fun z => z.2.1) hsA
  have horgB : sB.org = some (ℓ, true, k') := congrArg (fun z => z.2.1) hsB
  have hportA : sA.port = (Cat.flatAddr ws P, false) := congrArg Prod.fst hsA
  have hportB : sB.port = (Cat.flatAddr ws P, true) := congrArg Prod.fst hsB
  have I : SegInv W Q E₀ (Cat.chainE ws E₀ (cupChainData Cat ws its'.flatten (atomCups ws (tokAtoms FT) 0))) segs := by
    rcases hinv with ⟨-, hnone⟩ | I
    · rw [hnone sA hmA] at horgA; cases horgA
    · exact I
  have hrevA : sA.rev = false := by
    rcases I.leaf sA hmA with ⟨-, hp, -⟩ | ⟨h, -⟩
    · rw [hportA] at hp; cases hp
    · exact h
  -- lengths
  set n := (W.word (Cat.flatAddr ws P)).length with hn
  have hnP : n = (Cat.flatW (ws.word P)).length := by
    rw [hn, ← portWordAt_length W (Cat.flatAddr ws P, false)]
    exact length_portWordAt_flatAddr (Cat := Cat) (ws := ws) hPl false
  have hIL : Record.itemLen Cat (r.clearVertex x) q = (W.word Q).length := by
    rw [itemLen_eq_qLen (Cat := Cat) hq, hprog]
  have hbA := portOccs_bound W Q _ kd hkd
  rw [portWordAt_length] at hbA
  simp only at hbA
  set kdB : ℕ × Bool := (n - kd.1 - (W.word Q).length, !kd.2) with hkdB
  have hkdB' : kdB ∈ portOccs W Q (Cat.flatAddr ws P, true) := portOccs_flip_mem' W hkd
  have hbB := portOccs_bound W Q _ kdB hkdB'
  rw [portWordAt_length] at hbB
  simp only at hbB
  -- the places of the two segments in the target and in the reading
  have hbase : (U₁.flatMap (segLetters W)).length =
      (preF.flatMap (tokSlots Cat ws)).length + patomsFlen Cat ws A' := by
    rw [flatMap_segLetters_shapes W ws hW hU₁, hlT,
      atoms_base_len preF (fun tk h => hok tk (by simp [h])) A']
  have hlenA : (segLetters W sA).length = n := by rw [length_segLetters, hportA]
  have htgt : runTgt (Cat.plusProgram (r.clearVertex x).program)
      (Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent (r.clearVertex x) fi)) 0 =
      segs.flatMap (segLetters W) := by
    rw [hprog, htag, ← I.layout]
  have hslots := faceTok_slots (Cat := Cat) hs hS hd hfi
  rw [← hFT, eFT] at hslots
  have hok' : ∀ tk ∈ preF ++ (CTok.item itA, A' ++ [PAtom.cupA P S]) ::
      (CTok.gap (some P), [PAtom.gapM (some P)]) :: (CTok.item itB, PAtom.cupB P S :: B) :: postF, FaceTokOK tk := hok
  -- the content blocks
  set YA := segBlk W Q sA.leaf sA.rev sA.port kd with hYA
  set YB := segBlk W Q sB.leaf sB.rev sB.port kdB with hYB
  have hYAo : Record.WBlockAt Cat K (r.clearVertex x) q (.content fi YA) := by
    refine ⟨hfi', ?_⟩
    rw [hprog, htag]
    exact (I.leaf sA hmA).occAt W Q (by rw [hportA]; exact hkd)
  have hYBo : Record.WBlockAt Cat K (r.clearVertex x) q (.content fi YB) := by
    refine ⟨hfi', ?_⟩
    rw [hprog, htag]
    exact (I.leaf sB hmB).occAt W Q (by rw [hportB]; exact hkdB')
  -- the step at the first half
  have hstepA : Record.WStep Cat K (r.clearVertex x) q (.content fi YA)
      (.side itA.key itA.sideCode (patomsFlen Cat ws A' + kd.1) kd.2) := by
    apply wStep_reading hfi'
    intro p hp
    rw [hIL] at hp
    have hsp := segPlace_lt W Q hbA hp
    refine ⟨(preF.flatMap (tokSlots Cat ws)).length + patomsFlen Cat ws A' + segPlace W Q kd p, sA.rev, ?_, ?_⟩
    · rw [htgt, hsegs, ← hbase, flatMap_mid_getElem? _ _ _ _ (by rw [hlenA]; exact hsp)]
      have := segLetters_blk W Q sA (kd := kd) (by rw [hportA]; exact hbA) hp
      rw [this, hprog]
    · rw [hslots, (pair_place Cat ws preF postF itA itB A' B P S (o := segPlace W Q kd p) (by omega) hok').1, hIL]
      unfold segPlace; split <;> simp_all <;> omega
  -- the step at the second half
  have hstepB : Record.WStep Cat K (r.clearVertex x) q (.content fi YB)
      (.side itB.key itB.sideCode (n - kd.1 - (W.word Q).length) (!kd.2)) := by
    apply wStep_reading hfi'
    intro p hp
    rw [hIL] at hp
    have hsp := segPlace_lt W Q hbB hp
    refine ⟨(preF.flatMap (tokSlots Cat ws)).length + (patomsFlen Cat ws A' + n) + segPlace W Q kdB p, sB.rev, ?_, ?_⟩
    · have e : (preF.flatMap (tokSlots Cat ws)).length + (patomsFlen Cat ws A' + n) + segPlace W Q kdB p =
          ((U₁ ++ [sA]).flatMap (segLetters W)).length + segPlace W Q kdB p := by
        rw [List.flatMap_append, List.length_append, hbase]
        simp [hlenA]
        all_goals omega
      rw [htgt, hsegs, e, show U₁ ++ sA :: sB :: U₂ = (U₁ ++ [sA]) ++ sB :: U₂ by simp,
        flatMap_mid_getElem? _ _ _ _ (by rw [length_segLetters, hportB]; exact hsp)]
      have := segLetters_blk W Q sB (kd := kdB) (by rw [hportB]; exact hbB) hp
      rw [this, hprog]
    · have ho : n - 1 - segPlace W Q kdB p < (Cat.flatW (ws.word P)).length := by omega
      have h₂ := (pair_place Cat ws preF postF itA itB A' B P S (o := n - 1 - segPlace W Q kdB p) ho hok').2.1
      rw [← hnP] at h₂
      have e : n - 1 - (n - 1 - segPlace W Q kdB p) = segPlace W Q kdB p := by omega
      rw [e] at h₂
      rw [hslots, h₂, hIL]
      unfold segPlace; simp only [hkdB]
  -- the chains through the cup
  have hlinkA := I.link sA hmA kd (by rw [hportA]; exact hkd)
  unfold OrgLink at hlinkA
  rw [horgA] at hlinkA
  dsimp only at hlinkA
  have hlinkB := I.link sB hmB kdB (by rw [hportB]; exact hkdB')
  unfold OrgLink at hlinkB
  rw [horgB] at hlinkB
  dsimp only at hlinkB
  have hcupB : segBlk W Q ℓ true sB.port kdB = segBlk W Q ℓ false sA.port kd := by
    rw [hportA, hportB, segBlk_true_flip]
    congr 1
    ext <;> simp [hkdB] <;> omega
  rw [hcupB] at hlinkB
  have eA : segBlk W Q ℓ false sA.port kd = segBlk W Q ℓ false sA.port kd := rfl
  have hprog' : Cat.plusProgram (r.clearVertex x).program = W := by rw [hprog]
  have hQ' : Cat.flatAddr (r.clearVertex x).program q = Q := by rw [hprog]
  have htag' : Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent (r.clearVertex x) fi) =
      Cat.chainE ws E₀ (cupChainData Cat ws its'.flatten (atomCups ws (tokAtoms FT) 0)) := htag
  have hconv : ∀ B₁ B₂, ChainLinked W (Cat.chainE ws E₀ (cupChainData Cat ws its'.flatten
      (atomCups ws (tokAtoms FT) 0))) Q B₁ B₂ →
      Record.WChainLinked Cat K (r.clearVertex x) q (.content fi B₁) (.content fi B₂) := by
    intro B₁ B₂ h
    apply wChainLinked_content hfi'
    rw [hprog', hQ', htag']; exact h
  have c₁ : Record.WChainLinked Cat K (r.clearVertex x) q
      (.side itA.key itA.sideCode (patomsFlen Cat ws A' + kd.1) kd.2) (.content fi YA) :=
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hYAo, hA, hstepA⟩)
  have c₄ : Record.WChainLinked Cat K (r.clearVertex x) q (.content fi YB)
      (.side itB.key itB.sideCode (n - kd.1 - (W.word Q).length) (!kd.2)) :=
    Relation.EqvGen.rel _ _ ⟨hYBo, hB, hstepB⟩
  exact Relation.EqvGen.trans _ _ _ c₁ (Relation.EqvGen.trans _ _ _ (hconv _ _ hlinkA)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hconv _ _ hlinkB)) c₄))

end Cups

end SymPlGH.Paper.Section14Record
