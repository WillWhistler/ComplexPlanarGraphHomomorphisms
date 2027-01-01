module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexTagOrder
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexBackSlots
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlotLayout

/-!
# The faces of the clearing against the faces before it, proved (Theorem 14.10, Lemma 14.23)

At the place of a clearing, every face of the cleared record has its content placed with the cups of its atoms on the
old content, its target traced back tag by tag, its reading read at its tokens, and its old atoms the items of its old
reading (`clear_face_data`). From these, the face is aligned with the face before it (`clearFaceAlign_of`), and the two
halves of every cup at a gap of the cleared tree are read at the two places of one letter of a cup in the face of the
sector of the gap (`clearCupRead_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Even.Open

/-- Items whose strings have the lengths of strings, and together their letters, have those strings one by one. -/
theorem forall₂_words_of_flatten {α : Type} (W : List Item → Word) (g : α → Word)
    (hW : ∀ l₁ l₂, W (l₁ ++ l₂) = W l₁ ++ W l₂) (hW0 : W [] = []) :
    ∀ (R : List α) (L : List (List Item)), List.Forall₂ (fun it l => (W l).length = (g it).length) R L →
      W L.flatten = R.flatMap g → List.Forall₂ (fun it l => W l = g it) R L
  | _, _, .nil, _ => .nil
  | _, _, .cons (a := it) (b := l) (l₁ := R) (l₂ := L) h₁ h₂, h => by
    rw [List.flatten_cons, hW, List.flatMap_cons] at h
    obtain ⟨e₁, e₂⟩ := List.append_inj h h₁
    exact .cons e₁ (forall₂_words_of_flatten W g hW hW0 R L h₂ e₂)

section Data

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record}
  {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}

/-- **The data of a face of the clearing.** -/
theorem clear_face_data (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hs : ClearSpot r x)
    (hS : StageInv K letters r) (hfs : r.FormsSound K Kt) (hcov : Record.Covered Cat K r)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hfc : FaceCover Cat K (r.clearGrown x))
    (hd : r.clearData x = some (ρ, ch, gp, ws)) {f : ℕ} (hf : f < r.faces.length) :
    ∃ (its : List Item) (labs : List ℕ),
      Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent (r.clearVertex x) f) =
        Cat.chainE ws (Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f))
          (cupChainData Cat ws its
            (atomCups ws (tokAtoms (r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[f])) 0)) ∧
      tracedTgt Cat ws (Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f))
          (cupChainData Cat ws its
            (atomCups ws (tokAtoms (r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[f])) 0)) =
        (tagsOf Cat ws (tokAtoms (r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[f])) 0 0).map
          (CTag.interp ((runTgt (Cat.plusProgram ws) (Record.nodeTagged Cat K (r.clearGrown x)
            (Record.faceContent (r.clearGrown x) f)) 0).map Prod.fst) labs) ∧
      (∀ c ∈ Cat.cupFwdR ws (Cat.plusProgram ws) (Record.nodeTagged Cat K (r.clearGrown x)
          (Record.faceContent (r.clearGrown x) f)) (cupChainData Cat ws its
            (atomCups ws (tokAtoms (r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[f])) 0)).reverse,
        ∃ k i, CTag.cup k i ∈ tagsOf Cat ws (tokAtoms (r.faceTok x (splitCorners (chainToks ch gp)).length
          r.faces[f])) 0 0 ∧ c = (labs.getD k 0, i)) ∧
      ChainLens Cat ws (Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f))
        (cupChainData Cat ws its
          (atomCups ws (tokAtoms (r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[f])) 0)).reverse ∧
      labs.Pairwise (· < ·) ∧
      (∀ t ∈ tagsOf Cat ws (tokAtoms (r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[f])) 0 0,
        t.cupBelow labs.length) ∧
      Cupped (tokAtoms (r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[f])) ∧
      (runTgt (Cat.plusProgram ws) (Record.nodeTagged Cat K (r.clearGrown x)
        (Record.faceContent (r.clearGrown x) f)) 0).length =
        oldFlen Cat ws (tokAtoms (r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[f])) ∧
      (Record.readingSlots Cat (r.clearGrown x) f).length =
        (runTgt (Cat.plusProgram ws) (Record.nodeTagged Cat K (r.clearGrown x)
          (Record.faceContent (r.clearGrown x) f)) 0).length ∧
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
  obtain ⟨labs, h₁, h₂, h₃, h₄, h₅⟩ := trace_tags (Cat := Cat) (ws := ws)
    (E₀ := Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f)) ha₂ ha₃ hP' hf₂ hits hlen
  have hword : ∀ (X : List CAtom) (L : List (List Item)),
      List.Forall₂ (fun (a : CAtom) (l : List Item) => itemsWord ws l = a.word ws) X L →
      itemsWord ws L.flatten = atomsWord ws X := by
    intro X L h
    induction h with
    | nil => rfl
    | cons h₀ _ ih => simp only [List.flatten_cons, itemsWord, List.flatMap_append] at ih ⊢; rw [ih, ← itemsWord, h₀]; rfl
  refine ⟨its'.flatten, labs, by rw [htag, hcups], h₁, h₂, h₃, h₄, h₅, ha₂, ?_, hRS, ?_, ?_⟩
  · rw [hlen]; unfold flatLenItems oldFlen; rw [hword _ _ hf₂]
  · unfold Record.readingSlots
    rw [show (r.clearGrown x).faces = r.faces by rw [hg]]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf, Option.getD_some]
    rfl
  · intro it inv
    have e : (it.unren r.freshKey).node = it.node := by unfold RItem.unren; split <;> rfl
    simp only [Record.itemLen, e, hp₀, CAtom.flen, CAtom.word, flatW_itemWordS_length]

end Data

theorem getD_inj_of_pairwise {l : List ℕ} (h : l.Pairwise (· < ·)) {a b : ℕ} (ha : a < l.length) (hb : b < l.length)
    (e : l.getD a 0 = l.getD b 0) : a = b := by
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at e
  exact (List.Nodup.getElem_inj_iff (h.imp (fun h => Nat.ne_of_lt h))).mp e

section Align

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record}
  {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}

/-- **The face `f` of the clearing at `x` is aligned with the face before it.** -/
theorem clearFaceAlign_of (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hs : ClearSpot r x)
    (hS : StageInv K letters r) (hfs : r.FormsSound K Kt) (hcov : Record.Covered Cat K r)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hfc : FaceCover Cat K (r.clearGrown x))
    (hd : r.clearData x = some (ρ, ch, gp, ws)) {f : ℕ} (hf : f < r.faces.length) :
    ClearFaceAlign Cat K r x ws f := by
  obtain ⟨its, labs, htag, hTT, hcf, hCL, hpw, hcb, hcup, hN, hRS0, hrs0, hL⟩ :=
    clear_face_data (Kt := Kt) hCat hK hs hS hfs hcov hl hold hfc hd hf
  set FT := r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[f] with hFT
  set E₀ := Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f) with hE₀
  set W := Cat.plusProgram ws with hW
  set ss := cupChainData Cat ws its (atomCups ws (tokAtoms FT) 0) with hss
  set tags := tagsOf Cat ws (tokAtoms FT) 0 0 with htags
  set OT := (runTgt W E₀ 0).map Prod.fst with hOT
  set N := (runTgt W E₀ 0).length with hNdef
  have hok := faceTok_ok hs hS hd r.faces[f]
  have hrs' := faceTok_slots (Cat := Cat) hs hS hd hf
  have hlenR : (FT.flatMap (tokSlots Cat ws)).length = tags.length := length_tokSlots_flatMap Cat ws FT hok 0 0
  have hlenT : (runTgt W (Cat.chainE ws E₀ ss) 0).length = tags.length := by
    have := congrArg List.length hTT; simpa [tracedTgt] using this
  have htr : ∀ (p : ℕ) (t : CTag), tags[p]? = some t → ∃ vb : (ℕ × ℕ) × Bool, (runTgt W (Cat.chainE ws E₀ ss) 0)[p]? = some vb ∧
      Cat.traceR ws W E₀ ss.reverse vb.1 = t.interp OT labs := by
    intro p t hp
    have := congrArg (·[p]?) hTT
    simp only [tracedTgt, List.getElem?_map, hp, Option.map_some] at this
    obtain ⟨vb, h₁, h₂⟩ := Option.map_eq_some_iff.mp this
    exact ⟨vb, h₁, h₂⟩
  have htr' : ∀ (p : ℕ) (vb : (ℕ × ℕ) × Bool), (runTgt W (Cat.chainE ws E₀ ss) 0)[p]? = some vb → ∃ t : CTag, tags[p]? = some t ∧
      Cat.traceR ws W E₀ ss.reverse vb.1 = t.interp OT labs := by
    intro p vb hp
    have := congrArg (·[p]?) hTT
    simp only [tracedTgt, List.getElem?_map] at this
    rw [hp, Option.map_some] at this
    obtain ⟨t, h₁, h₂⟩ := Option.map_eq_some_iff.mp this.symm
    exact ⟨t, h₁, h₂.symm⟩
  -- the places of the old letters
  have hcover : ∀ j₀ < N, ∃ p : ℕ, tags[p]? = some (CTag.old j₀) := fun j₀ h => by
    obtain ⟨p, hp⟩ := tagsOf_old_cover Cat ws (tokAtoms FT) 0 0 j₀ (by rw [← hN]; exact h)
    exact ⟨p, by simpa using hp⟩
  let θ : ℕ → ℕ := fun j₀ => if h : j₀ < N then Classical.choose (hcover j₀ h) else tags.length + j₀
  have hθ : ∀ j₀ (h : j₀ < N), tags[θ j₀]? = some (CTag.old j₀) := by
    intro j₀ h; simp only [θ, h, ↓reduceDIte]; exact Classical.choose_spec (hcover j₀ h)
  have hθlt : ∀ j₀ < N, θ j₀ < tags.length := fun j₀ h => by
    have := hθ j₀ h
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at this; cases this
  have huniq : ∀ p a, tags[p]? = some (CTag.old a) → a < N ∧ θ a = p := by
    intro p a hp
    have ha := (tagsOf_old_range Cat ws (tokAtoms FT) 0 0 p a hp).2
    rw [Nat.zero_add, ← hN] at ha
    refine ⟨ha, ?_⟩
    rcases Nat.lt_trichotomy (θ a) p with h | h | h
    · have := tagsOf_old_mono Cat ws (tokAtoms FT) 0 0 _ _ a a h (hθ a ha) hp; omega
    · exact h
    · have := tagsOf_old_mono Cat ws (tokAtoms FT) 0 0 _ _ a a h hp (hθ a ha); omega
  have hmono : StrictMono θ := by
    intro a b hab
    by_cases hb : b < N
    · have ha : a < N := by omega
      rcases Nat.lt_trichotomy (θ a) (θ b) with h | h | h
      · exact h
      · have := hθ a ha; rw [h, hθ b hb] at this; simp at this; omega
      · have := tagsOf_old_mono Cat ws (tokAtoms FT) 0 0 _ _ b a h (hθ b hb) (hθ a ha); omega
    · show θ a < θ b
      simp only [θ, hb, ↓reduceDIte]
      by_cases ha : a < N
      · simp only [ha, ↓reduceDIte]; have := hθlt a ha; simp only [θ, ha, ↓reduceDIte] at this; omega
      · simp only [ha, ↓reduceDIte]; omega
  refine ⟨ss, θ, htag, hmono, ?_, ?_, ?_⟩
  · intro j₀ hj₀
    obtain ⟨vb, hvb, htv⟩ := htr _ _ (hθ j₀ hj₀)
    have hvb₀ : (runTgt W E₀ 0)[j₀]? = some ((runTgt W E₀ 0)[j₀]) := List.getElem?_eq_getElem hj₀
    refine ⟨_, vb, hvb₀, hvb, ?_, ?_⟩
    · rw [htv]; simp [CTag.interp, OT, List.getD_eq_getElem?_getD, List.getElem?_map, hvb₀]
    · have hp : θ j₀ < (FT.flatMap (tokSlots Cat ws)).length := by rw [hlenR]; exact hθlt j₀ hj₀
      obtain ⟨pre, tk, post, it, o, eFT, htk1, ho, hpo, hslot, htag'⟩ := tokens_place Cat ws FT hok 0 0 (θ j₀) hp
      obtain ⟨t₀, C⟩ := tk
      simp only at htk1; subst htk1
      have hmem : (CTok.item it, C) ∈ FT := by rw [eFT]; simp
      have hlet : ∀ a ∈ C, a.erase.IsLetter := (hok _ hmem).2.2 it rfl
      obtain ⟨Cp, a, Cs, o', eC, ho', hoo, htagC, hback⟩ := chunk_place Cat ws C hlet _ _ o ho
      rw [hθ j₀ hj₀, htagC] at htag'
      cases a with
      | old it₁ inv₁ =>
        simp only [PAtom.erase, tagsOf, List.append_nil] at htag'
        obtain ⟨-, e⟩ := getElem?_range_map _ _ _ htag'.symm
        simp only [CTag.old.injEq] at e
        have hb : backL Cat ws C o = some (it₁, inv₁, o') := by rw [hback]; rfl
        have hcv := faceTok_cvBack Cat hs hS hd (List.getElem_mem hf) hmem hb
        rw [hrs', hslot, Option.map_some, hcv, hrs0]
        have hrel := faceTok_old_items hs hS hd (List.getElem_mem hf)
        have eA : tokAtoms FT = (tokAtoms pre ++ Cp.map PAtom.erase) ++
            CAtom.old it₁ inv₁ :: (Cs.map PAtom.erase ++ tokAtoms post) := by
          rw [eFT, eC]; simp [tokAtoms, PAtom.erase]
        rw [← hFT, eA] at hrel
        have hj : j₀ = oldFlen Cat ws (tokAtoms pre ++ Cp.map PAtom.erase) + o' := by
          rw [e, oldFlen_append]; omega
        have h₀ := oldSlots_at Cat ws r.freshKey (fun it => Record.itemLen Cat (r.clearGrown x) it.node) hL _ _ it₁ inv₁ _
          hrel ho'
        rw [hj, h₀]
        rfl
      | cupA P S =>
        simp only [PAtom.erase, tagsOf, List.append_nil] at htag'
        exact absurd (List.mem_of_getElem? htag'.symm) (not_old_cups _ _ _)
      | cupB P S =>
        simp only [PAtom.erase, tagsOf, List.append_nil] at htag'
        exact absurd (List.mem_of_getElem? htag'.symm) (not_old_cups_rev _ _ _)
      | gapM g => exact absurd (hlet (PAtom.gapM g) (by rw [eC]; simp)) gapM_not_letter
      | corner c => exact absurd (hlet (PAtom.corner c) (by rw [eC]; simp)) (by simp [PAtom.erase, CAtom.IsLetter])
  · intro j hj hnot
    have hjt : j < tags.length := hlenT ▸ hj
    obtain ⟨t, ht⟩ : ∃ t, tags[j]? = some t := ⟨tags[j], List.getElem?_eq_getElem hjt⟩
    cases t with
    | old a =>
      exfalso
      obtain ⟨ha, hθa⟩ := huniq j a ht
      exact hnot a ha hθa
    | cup k i =>
      obtain ⟨vb, hvb, htv⟩ := htr _ _ ht
      refine ⟨vb, (labs.getD k 0, i), hvb, by rw [htv]; rfl, ?_⟩
      obtain ⟨jA, jB, tA, tB, hne, hjAB, hpair, hsA, hsB, htA, htB⟩ : ∃ (jA jB : ℕ) (tA tB : ℕ × ℕ × ℕ), jA ≠ jB ∧
          (j = jA ∨ j = jB) ∧ r.CupGapPair Cat x ws tA tB ∧ (FT.flatMap (tokSlots Cat ws))[jA]? = some tA ∧
          (FT.flatMap (tokSlots Cat ws))[jB]? = some tB ∧ tags[jA]? = some (CTag.cup k i) ∧
          tags[jB]? = some (CTag.cup k i) := by
        have hp : j < (FT.flatMap (tokSlots Cat ws)).length := by rw [hlenR]; exact hjt
        obtain ⟨pre, tk, post, it, o, eFT, htk1, ho, hpo, hslot, htag'⟩ := tokens_place Cat ws FT hok 0 0 j hp
        obtain ⟨t₀, C⟩ := tk
        simp only at htk1; subst htk1
        have hmem : (CTok.item it, C) ∈ FT := by rw [eFT]; simp
        have hlet : ∀ a ∈ C, a.erase.IsLetter := (hok _ hmem).2.2 it rfl
        obtain ⟨Cp, a, Cs, o', eC, ho', hoo, htagC, -⟩ := chunk_place Cat ws C hlet _ _ o ho
        rw [ht, htagC] at htag'
        cases a with
        | old it₁ inv₁ =>
          simp only [PAtom.erase, tagsOf, List.append_nil] at htag'
          exact absurd (List.mem_of_getElem? htag'.symm) (by simp)
        | gapM g => exact absurd (hlet (PAtom.gapM g) (by rw [eC]; simp)) gapM_not_letter
        | corner c => exact absurd (hlet (PAtom.corner c) (by rw [eC]; simp)) (by simp [PAtom.erase, CAtom.IsLetter])
        | cupA P S =>
          simp only [PAtom.erase, tagsOf, List.append_nil] at htag'
          obtain ⟨hon, e⟩ := getElem?_range_map _ _ _ htag'.symm
          simp only [CTag.cup.injEq] at e
          obtain ⟨rfl, hio⟩ := e
          rw [hio]
          rw [eC] at eFT
          obtain ⟨hCs, itB, B, post', hpre₀, hpost₀, hpost, hhub⟩ := faceTok_cupA hs hS hd eFT
          subst hCs; subst hpost
          have hok' : ∀ tk ∈ _, FaceTokOK tk := fun tk h => hok tk (by rw [← hFT, eFT]; exact h)
          obtain ⟨s₁, s₂, t₁, t₂⟩ := pair_place Cat ws pre post' it itB Cp B P S hon hok'
          refine ⟨(pre.flatMap (tokSlots Cat ws)).length + patomsFlen Cat ws Cp + o',
            (pre.flatMap (tokSlots Cat ws)).length + (patomsFlen Cat ws Cp + (Cat.flatW (ws.word P)).length) +
              ((Cat.flatW (ws.word P)).length - 1 - o'), _, _, by omega, Or.inl (by rw [hpo, hoo]; omega),
            ⟨hpre₀, hpost₀, it, itB, Cp, B, P, S, o', hhub, hon, rfl, rfl⟩, by rw [eFT]; exact s₁,
            by rw [eFT]; exact s₂, ?_, ?_⟩
          · rw [htags, eFT, Nat.zero_add]; exact t₁
          · rw [htags, eFT, Nat.zero_add]; exact t₂
        | cupB P S =>
          simp only [PAtom.erase, tagsOf, List.append_nil] at htag'
          have hlen' : o' < (Cat.flatW (ws.word P)).length := by
            simpa [PAtom.flen, CAtom.flen, PAtom.erase, CAtom.word, flatW_dualWord_length] using ho'
          rw [List.getElem?_reverse (by simpa using hlen')] at htag'
          obtain ⟨-, e⟩ := getElem?_range_map _ _ _ htag'.symm
          simp only [List.length_map, List.length_range, CTag.cup.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          rw [eC] at eFT
          obtain ⟨hCp, itA, A'', preF', hpre₀, hpost₀, hpre, hhub⟩ := faceTok_cupB hs hS hd eFT
          subst hCp; subst hpre
          have eFT' : FT = preF' ++ (CTok.item itA, A'' ++ [PAtom.cupA P S]) ::
              (CTok.gap (some P), [PAtom.gapM (some P)]) :: (CTok.item it, PAtom.cupB P S :: Cs) :: post := by
            rw [eFT]; simp
          have hok' : ∀ tk ∈ _, FaceTokOK tk := fun tk h => hok tk (by rw [← hFT, eFT']; exact h)
          have hon : (Cat.flatW (ws.word P)).length - 1 - o' < (Cat.flatW (ws.word P)).length := by omega
          obtain ⟨s₁, s₂, t₁, t₂⟩ := pair_place Cat ws preF' post itA it A'' Cs P S hon hok'
          have hfA : patomsFlen Cat ws (A'' ++ [PAtom.cupA P S]) = patomsFlen Cat ws A'' + (Cat.flatW (ws.word P)).length := by
            rw [patomsFlen_append, patomsFlen_cons, patomsFlen_nil]
            simp [PAtom.flen, CAtom.flen, PAtom.erase, CAtom.word]
          have hpreS : ((preF' ++ [(CTok.item itA, A'' ++ [PAtom.cupA P S]), (CTok.gap (some P), [PAtom.gapM (some P)])]).flatMap
              (tokSlots Cat ws)).length = (preF'.flatMap (tokSlots Cat ws)).length +
                (patomsFlen Cat ws A'' + (Cat.flatW (ws.word P)).length) := by
            simp [tokSlots, hfA]
          have hK : 0 + cupBCount (tokAtoms (preF' ++ [(CTok.item itA, A'' ++ [PAtom.cupA P S]),
              (CTok.gap (some P), [PAtom.gapM (some P)])])) + cupBCount (List.map PAtom.erase []) =
              cupBCount (tokAtoms preF') + cupBCount (A''.map PAtom.erase) := by
            simp [cupBCount_append, cupBCount, PAtom.erase, tokAtoms]
          have hi : (Cat.flatW (ws.word P)).length - 1 - ((Cat.flatW (ws.word P)).length - 1 - o') = o' := by omega
          refine ⟨(preF'.flatMap (tokSlots Cat ws)).length + patomsFlen Cat ws A'' +
              ((Cat.flatW (ws.word P)).length - 1 - o'),
            (preF'.flatMap (tokSlots Cat ws)).length + (patomsFlen Cat ws A'' + (Cat.flatW (ws.word P)).length) +
              ((Cat.flatW (ws.word P)).length - 1 - ((Cat.flatW (ws.word P)).length - 1 - o')), _, _, by omega,
            Or.inr (by rw [hpo, hoo, hpreS, hi]; simp [patomsFlen_nil]),
            ⟨hpre₀, hpost₀, itA, it, A'', Cs, P, S, (Cat.flatW (ws.word P)).length - 1 - o', hhub, hon, rfl, rfl⟩,
            by rw [eFT']; exact s₁, by rw [eFT']; exact s₂, ?_, ?_⟩
          · rw [htags, eFT', hK]; exact t₁
          · rw [htags, eFT', hK]; exact t₂
      obtain ⟨vbA, hvA, htA'⟩ := htr _ _ htA
      obtain ⟨vbB, hvB, htB'⟩ := htr _ _ htB
      refine ⟨jA, jB, vbA, vbB, tA, tB, hjAB, ?_, hpair, by rw [hrs']; exact hsA, by rw [hrs']; exact hsB, hvA, hvB,
        by rw [htA']; rfl, by rw [htB']; rfl⟩
      intro j' vb' hv' htv'
      obtain ⟨t', ht', ht''⟩ := htr' _ _ hv'
      rw [ht''] at htv'
      cases t' with
      | old a => simp [CTag.interp] at htv'
      | cup k' i' =>
        simp only [CTag.interp, Sum.inr.injEq, Prod.mk.injEq] at htv'
        obtain ⟨hk', rfl⟩ := htv'
        have hk1 := hcb _ (List.mem_of_getElem? ht')
        have hk2 := hcb _ (List.mem_of_getElem? ht)
        simp only [CTag.cupBelow] at hk1 hk2
        have := getD_inj_of_pairwise hpw hk1 hk2 hk'
        subst this
        exact at_two_places (tagsOf_cup_count Cat ws hcup 0 0 k' i') hne htA htB ht'
  · intro y u hy hu
    have hy' : RunLetter W (Cat.cupChainR ws E₀ ss.reverse) y := by
      rw [← PlusCatalogue.chainE_eq_cupChainR]; exact hy
    rcases PlusCatalogue.traceR_letter (Cat := Cat) (ws := ws) (W := W) E₀ ss.reverse hCL y hy' with
      ⟨z, hz, -⟩ | ⟨c, hc, hcm⟩
    · rw [hz] at hu; cases hu
    · have hcu : c = u := by rw [hc] at hu; exact Sum.inr.inj hu
      subst hcu
      obtain ⟨k, i, hm, he⟩ := hcf c hcm
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hm
      obtain ⟨vb, hvb, htv⟩ := htr p _ hp
      refine ⟨p, vb, hvb, by rw [htv, he]; rfl, fun j₀ hj₀ e => ?_⟩
      have := hθ j₀ hj₀; rw [e, hp] at this; cases this

theorem mod_shift_inj {a b m n : ℕ} (ha : a < n) (hb : b < n) (h : (a + m) % n = (b + m) % n) : a = b := by
  have e : a ≡ b [MOD n] := Nat.ModEq.add_right_cancel' m h
  unfold Nat.ModEq at e
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e

/-- **The two halves of every cup at a gap of the cleared tree are read at the two places of one letter of a cup**, in
the face whose reading reads the sector of the gap. -/
theorem clearCupRead_of (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hs : ClearSpot r x)
    (hS : StageInv K letters r) (hfs : r.FormsSound K Kt) (hcov : Record.Covered Cat K r)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hfc : FaceCover Cat K (r.clearGrown x))
    (hd : r.clearData x = some (ρ, ch, gp, ws)) : ClearCupRead Cat K r x ws := by
  rintro tA tB ⟨pre, post, itA, itB, A', B, P, S, o, hhub, ho, rfl, rfl⟩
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
  obtain ⟨its, labs, htag, hTT, -, -, -, -, -, -, -, -, -⟩ :=
    clear_face_data (Kt := Kt) hCat hK hs hS hfs hcov hl hold hfc hd hfi
  rw [← hsecs] at hTT htag
  have hok := faceTok_ok hs hS hd r.faces[fi]
  rw [eFT] at hok
  obtain ⟨s₁, s₂, t₁, t₂⟩ := pair_place Cat ws _ _ itA itB A' B P S ho hok
  have hrs' := faceTok_slots (Cat := Cat) hs hS hd hfi
  have htr : ∀ (p : ℕ) (t : CTag), (tagsOf Cat ws (tokAtoms (r.faceTok x secs.length r.faces[fi])) 0 0)[p]? = some t →
      ∃ vb : (ℕ × ℕ) × Bool, (runTgt (Cat.plusProgram ws) (Cat.chainE ws (Record.nodeTagged Cat K (r.clearGrown x)
        (Record.faceContent (r.clearGrown x) fi)) (cupChainData Cat ws its
          (atomCups ws (tokAtoms (r.faceTok x secs.length r.faces[fi])) 0))) 0)[p]? = some vb ∧
        Cat.traceR ws (Cat.plusProgram ws) (Record.nodeTagged Cat K (r.clearGrown x)
          (Record.faceContent (r.clearGrown x) fi)) (cupChainData Cat ws its
            (atomCups ws (tokAtoms (r.faceTok x secs.length r.faces[fi])) 0)).reverse vb.1 =
          t.interp ((runTgt (Cat.plusProgram ws) (Record.nodeTagged Cat K (r.clearGrown x)
            (Record.faceContent (r.clearGrown x) fi)) 0).map Prod.fst) labs := by
    intro p t hp
    have := congrArg (·[p]?) hTT
    simp only [tracedTgt, List.getElem?_map, hp, Option.map_some] at this
    obtain ⟨vb, h₁, h₂⟩ := Option.map_eq_some_iff.mp this
    exact ⟨vb, h₁, h₂⟩
  rw [← eFT] at t₁ t₂
  obtain ⟨vbA, hvA, htA⟩ := htr _ _ t₁
  obtain ⟨vbB, hvB, htB⟩ := htr _ _ t₂
  have hlenF : (r.clearVertex x).faces.length = r.faces.length := by
    obtain ⟨-, -, -, hfaces⟩ := clearVertex_extends hS hd
    obtain ⟨hlen, -, -⟩ := clearFaces_placed r ws x secs r.faces r.exprs r.forms
    rw [hfaces, hlen]
  refine ⟨fi, by rw [hlenF]; exact hfi, _, htag,
    ((L₁.flatMap (r.slotTok x secs.length) ++ (q.2.take (r.slotK q)).map
        (fun it => (CTok.item it, [PAtom.old it (invR r.rtrees it.key)])) ++ sp).flatMap (tokSlots Cat ws)).length +
      patomsFlen Cat ws A' + o,
    ((L₁.flatMap (r.slotTok x secs.length) ++ (q.2.take (r.slotK q)).map
        (fun it => (CTok.item it, [PAtom.old it (invR r.rtrees it.key)])) ++ sp).flatMap (tokSlots Cat ws)).length +
      (patomsFlen Cat ws A' + (Cat.flatW (ws.word P)).length) + ((Cat.flatW (ws.word P)).length - 1 - o),
    vbA, vbB, _, ?_, ?_, ?_, ?_, htA, htB⟩
  · rw [hrs', eFT]; exact s₁
  · rw [hrs', eFT]; exact s₂
  · rw [htag]; exact hvA
  · rw [htag]; exact hvB

end Align

end SymPlGH.Paper.Section14Record
