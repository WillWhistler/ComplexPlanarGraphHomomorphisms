module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexCupChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenOcc
public import SymPlGH.Paper.Section14RecordPlusRunsChainRibbonJoins
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansLetters
public import SymPlGH.Paper.Section14RecordPlusEntryKitFacts

/-!
# The occurrences in the placed cups of a content, on chains (Theorem 14.10, Lemma 14.23)

An occurrence at a leaf of a placed cup of a content after the clearing is chained, through the identities of the
later cups, to an occurrence in a segment of the target (`SegInv.placed`). A segment of a cup reaches the first half
of its cup, which the item before its gap reads: the step at the reading ends the chain at an occurrence in that item
(`Record.ClearSideHalves`). A segment of an old item spells, by the cover of the faces before the clearing
(`FaceCover`), either an occurrence of the content before the clearing, to which the identities lead back, or an
occurrence in an old item of the reading, carried by the item after the clearing that spells the old item
(`Record.ClearSideOlds`): the step at the reading ends the chain there (`clearContentChains_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Even.Open

/-- **An atom of the tokens of a face stands in one token.** -/
theorem tokAtoms_split : ∀ (T : List (CTok × List PAtom)) (X Y : List CAtom) (a : CAtom), tokAtoms T = X ++ a :: Y →
    ∃ pre tk post Cp a' Cs, T = pre ++ tk :: post ∧ tk.2 = Cp ++ a' :: Cs ∧ a'.erase = a ∧
      X = tokAtoms pre ++ Cp.map PAtom.erase
  | [], X, Y, a, h => by simp [tokAtoms] at h
  | tk :: T, X, Y, a, h => by
    rw [tokAtoms_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨X', rfl, h'⟩ | ⟨c', h₁, h₂⟩
    · obtain ⟨pre, tk', post, Cp, a', Cs, rfl, h₃, h₄, rfl⟩ := tokAtoms_split T X' Y a h'
      exact ⟨tk :: pre, tk', post, Cp, a', Cs, rfl, h₃, h₄, by simp [tokAtoms_cons]⟩
    · cases c' with
      | nil =>
        simp only [List.append_nil, List.nil_append] at h₁ h₂
        obtain ⟨pre, tk', post, Cp, a', Cs, rfl, h₃, h₄, h₅⟩ := tokAtoms_split T [] Y a h₂.symm
        exact ⟨tk :: pre, tk', post, Cp, a', Cs, rfl, h₃, h₄, by simp [tokAtoms_cons, ← h₁, ← h₅]⟩
      | cons c c'' =>
        simp only [List.cons_append, List.cons.injEq] at h₂
        obtain ⟨rfl, -⟩ := h₂
        obtain ⟨Cp, R, h₃, rfl, h₄⟩ := List.map_eq_append_iff.mp h₁
        obtain ⟨a', Cs, rfl, h₅, -⟩ := List.map_eq_cons_iff.mp h₄
        exact ⟨[], tk, T, Cp, a', Cs, rfl, h₃, h₅, by simp [tokAtoms]⟩

/-- **The place of a letter of an item token in the reading.** -/
theorem tokSlots_mid {Pd : PlusData} (Cat : PlusCatalogue Pd) (ws : WordProgram) (pre post : List (CTok × List PAtom))
    (it : RItem) (C : List PAtom) {o : ℕ} (ho : o < patomsFlen Cat ws C) :
    ((pre ++ (CTok.item it, C) :: post).flatMap (tokSlots Cat ws))[(pre.flatMap (tokSlots Cat ws)).length + o]? =
      some (it.key, it.sideCode, o) := by
  rw [flatMap_mid_getElem? _ _ _ _ (by simp [tokSlots]; exact ho)]
  simp [tokSlots, ho]

theorem mid_eq_of_length {α : Type} {U₁ U₂ V₁ V₂ : List α} {s t : α} (h : U₁ ++ s :: U₂ = V₁ ++ t :: V₂)
    (hl : U₁.length = V₁.length) : s = t := by
  obtain ⟨-, h₂⟩ := List.append_inj h hl
  exact (List.cons.inj h₂).1

section NewPorts

variable {Pd : PlusData} {Cat : PlusCatalogue Pd}

/-- **A new node has no occurrence in a port of an old item.** -/
theorem oldPort_noNewOcc (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) {ws₀ more : WordProgram} (hB : Backward ws₀)
    {q : ℕ} (hq₀ : ws₀.length ≤ q) (hq : q < (ws₀ ++ more).length) {it : Item} (hit : it.InProgram ws₀) :
    ∀ π ∈ Cat.itemPorts (ws₀ ++ more) it,
      portOccs (Cat.plusProgram (ws₀ ++ more)) (Cat.flatAddr (ws₀ ++ more) q) π = [] := by
  have hE := hCat ws₀ more hB
  have hlow := hNew ws₀ more hB q hq₀ (by simpa using hq)
  have hQ := Cat.flatAddr_lt (ws₀ ++ more) q hq
  intro π hπ
  cases it with
  | node i b =>
    simp only [PlusCatalogue.itemPorts, List.mem_singleton] at hπ
    subst hπ
    simp only [Item.InProgram] at hit
    have hi := Cat.flatAddr_lt ws₀ i hit
    rw [hE.addr i hit]
    rw [List.eq_nil_iff_forall_not_mem]
    intro kd hkd
    unfold portOccs at hkd
    obtain ⟨kd', hk', -⟩ := List.mem_map.mp hkd
    have := subOcc_le _ _ _ _ hk'
    omega
  | wire a =>
    simp only [PlusCatalogue.itemPorts, List.mem_map] at hπ
    obtain ⟨l, hl, rfl⟩ := hπ
    have hlet : l ∈ Cat.letters := flatW_mem_letters Cat [a] l (by simp [PlusCatalogue.flatW, hl])
    have hg : (Cat.plusProgram (ws₀ ++ more)).getD (Cat.leafAddr (ws₀ ++ more) l) .empty = .letter l.1 l.2 := by
      rw [List.getD_eq_getElem?_getD, Cat.getElem?_leafAddr (ws₀ ++ more) l hlet]; rfl
    unfold portOccs
    simp only
    rw [subOcc_letter _ hg, if_neg (by unfold PlusCatalogue.leafAddr PlusCatalogue.n0; omega)]
    rfl

end NewPorts

section Content

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record}
  {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}

/-- **Every occurrence in a placed cup of a content after the clearing, or in an identity of a placed cup, is on a
chain of steps to an occurrence in an item or to an occurrence in the content before the clearing.** -/
theorem clearContentChains_of (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hs : ClearSpot r x)
    (hS : StageInv K letters r) (hfs : r.FormsSound K Kt) (hcov : Record.Covered Cat K r)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hfc : FaceCover Cat K (r.clearGrown x))
    (hd : r.clearData x = some (ρ, ch, gp, ws)) : ClearContentChains Cat K r x ws := by
  intro f hf q hq hpos hHalves hOlds B hB hle
  obtain ⟨-, hprog, -, -⟩ := clearVertex_extends hS hd
  have hqw : q < ws.length := hprog ▸ hq
  have hf' : f < (r.clearVertex x).faces.length := by rw [clearVertex_faces_length]; exact hf
  obtain ⟨its', htag, hcup, hco, hP, hf₂, hits, hitsO, hl₀, hp₀, hrs₀, hL⟩ :=
    clear_face_segs (Kt := Kt) hCat hK hs hS hfs hcov hl hold hfc hd hf
  set FT := r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[f] with hFT
  set W := Cat.plusProgram ws with hW
  set Q := Cat.flatAddr ws q with hQ
  set E₀ := Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f) with hE₀
  set ss := cupChainData Cat ws its'.flatten (atomCups ws (tokAtoms FT) 0) with hss
  have hE : portOccs W Q (Cat.emptyAddr ws, false) = [] := cv_portOccs_emptyAddr ws hqw
  obtain ⟨segs, hinv, hshp⟩ := seg_main Q E₀ hE hcup hco hP hf₂ hits
  have hok := faceTok_ok hs hS hd r.faces[f]
  rw [← hFT] at hok
  have hle' : leafCount E₀ ≤ B.leaf := hle
  obtain ⟨-, hBo⟩ := hB
  rw [hprog, htag] at hBo
  have I : SegInv W Q E₀ (Cat.chainE ws E₀ ss) segs := by
    rcases hinv with ⟨h₀, -⟩ | I
    · exfalso
      rw [hss, h₀] at hBo
      obtain ⟨e, he, h₁, -⟩ := hBo
      have := leavesFrom_lt E₀ 0 e he
      omega
    · exact I
  have hIL : Record.itemLen Cat (r.clearVertex x) q = (W.word Q).length := by
    rw [itemLen_eq_qLen (Cat := Cat) hq, hprog]
  have hprog' : Cat.plusProgram (r.clearVertex x).program = W := by rw [hprog]
  have hQ' : Cat.flatAddr (r.clearVertex x).program q = Q := by rw [hprog]
  have hconv : ∀ B₁ B₂, ChainLinked W (Cat.chainE ws E₀ ss) Q B₁ B₂ →
      Record.WChainLinked Cat K (r.clearVertex x) q (.content f B₁) (.content f B₂) := by
    intro B₁ B₂ h
    apply wChainLinked_content hf'
    rw [hprog', hQ', htag]; exact h
  have htgt : runTgt (Cat.plusProgram (r.clearVertex x).program)
      (Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent (r.clearVertex x) f)) 0 =
      segs.flatMap (segLetters W) := by
    rw [hprog, htag, ← I.layout]
  have hslots := faceTok_slots (Cat := Cat) hs hS hd hf
  rw [← hFT] at hslots
  have hblk : ∀ s ∈ segs, ∀ kd ∈ portOccs W Q s.port,
      Record.WBlockAt Cat K (r.clearVertex x) q (.content f (segBlk W Q s.leaf s.rev s.port kd)) := by
    intro s hs' kd hkd
    refine ⟨hf', ?_⟩
    rw [hprog, htag]
    exact (I.leaf s hs').occAt W Q hkd
  -- the segment of the occurrence
  obtain ⟨s, hs', kd, hkd, hBs⟩ := I.placed B hBo hle'
  have c₀ := hconv _ _ hBs
  obtain ⟨U₁, U₂, hsplit⟩ := List.append_of_mem hs'
  have hmap : segs.map TgtSeg.shape = U₁.map TgtSeg.shape ++ s.shape :: U₂.map TgtSeg.shape := by
    rw [hsplit]; simp
  obtain ⟨hnone, hsome⟩ := atomShapes_mem hshp _ _ _ hmap
  have hbs := portOccs_bound W Q _ kd hkd
  rw [portWordAt_length] at hbs
  have hstart : (U₁.flatMap (segLetters W)).length = shapesLen (Cat := Cat) (ws := ws) (U₁.map TgtSeg.shape) :=
    flatMap_segLetters_shapes W ws hW rfl
  -- the letters of the segment in the target
  have htgt_s : ∀ p < (W.word Q).length, (runTgt (Cat.plusProgram (r.clearVertex x).program)
      (Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent (r.clearVertex x) f)) 0)[
        (U₁.flatMap (segLetters W)).length + segPlace W Q kd p]? =
      some (blockLetter (Cat.plusProgram (r.clearVertex x).program) (Cat.flatAddr (r.clearVertex x).program q)
        (segBlk W Q s.leaf s.rev s.port kd) p, s.rev) := by
    intro p hp
    rw [htgt, hsplit, flatMap_mid_getElem? _ _ _ _ (by rw [length_segLetters]; exact segPlace_lt W Q hbs hp),
      segLetters_blk W Q s hbs hp, hprog]
  cases hso : s.org with
  | some v =>
    obtain ⟨ℓ, hh, k'⟩ := v
    obtain ⟨X, P, Y, T₁, T₂, hAt, hPl, hT, hlT, hc⟩ := hsome ℓ hh k' (by simp [TgtSeg.shape, hso])
    obtain ⟨V₁, sA, sB, V₂, hsegs, hV₁, hsA, hsB⟩ := map_shape_split hT
    have hmA : sA ∈ segs := by rw [hsegs]; simp
    have hmB : sB ∈ segs := by rw [hsegs]; simp
    have horgA : sA.org = some (ℓ, false, k') := congrArg (fun z => z.2.1) hsA
    have horgB : sB.org = some (ℓ, true, k') := congrArg (fun z => z.2.1) hsB
    have hportA : sA.port = (Cat.flatAddr ws P, false) := congrArg Prod.fst hsA
    have hportB : sB.port = (Cat.flatAddr ws P, true) := congrArg Prod.fst hsB
    -- the token of the first half
    obtain ⟨pre, tk, post, Cp, a', Cs, eT, htk, ha', hX⟩ := tokAtoms_split FT X _ (.cupA P) hAt
    obtain ⟨S', rfl⟩ : ∃ S', a' = PAtom.cupA P S' := by
      cases a' <;> simp [PAtom.erase] at ha'
      subst ha'; exact ⟨_, rfl⟩
    obtain ⟨itA, rfl⟩ : ∃ itA, tk = (CTok.item itA, Cp ++ PAtom.cupA P S' :: Cs) := by
      obtain ⟨t, C⟩ := tk
      simp only at htk; subst htk
      have hk := hok (t, Cp ++ PAtom.cupA P S' :: Cs) (by rw [eT]; simp)
      cases t with
      | item it => exact ⟨it, rfl⟩
      | gap g =>
        have := hk.2.1 g rfl
        rcases Cp with _ | ⟨c, Cp⟩ <;> simp at this
      | corner c => simp [FaceTokOK, CTok.isCornerB] at hk
    obtain ⟨rfl, itB, B', postF', pre', post', rfl, hhub⟩ := faceTok_cupA hs hS hd eT
    have hokE : ∀ tk ∈ pre ++ (CTok.item itA, Cp ++ [PAtom.cupA P S']) :: (CTok.gap (some P), [PAtom.gapM (some P)]) ::
        (CTok.item itB, PAtom.cupB P S' :: B') :: postF', FaceTokOK tk := by rw [← eT]; exact hok
    rw [eT] at hslots
    set n := (W.word (Cat.flatAddr ws P)).length with hn
    have hnP : n = (Cat.flatW (ws.word P)).length := by
      rw [hn, ← portWordAt_length W (Cat.flatAddr ws P, false)]
      exact length_portWordAt_flatAddr (Cat := Cat) (ws := ws) hPl false
    have hbase : (V₁.flatMap (segLetters W)).length = (pre.flatMap (tokSlots Cat ws)).length + patomsFlen Cat ws Cp := by
      rw [flatMap_segLetters_shapes W ws hW hV₁, hlT, hX,
        atoms_base_len pre (fun tk h => hokE tk (by simp [h])) Cp]
    -- the occurrence at the first half
    obtain ⟨kdA, hkdA, cA⟩ : ∃ kdA, kdA ∈ portOccs W Q (Cat.flatAddr ws P, false) ∧
        Record.WChainLinked Cat K (r.clearVertex x) q (.content f (segBlk W Q s.leaf s.rev s.port kd))
          (.content f (segBlk W Q sA.leaf sA.rev sA.port kdA)) := by
      rcases hc with ⟨-, hU⟩ | ⟨-, hU⟩
      · have e : s = sA := by
          rw [hsplit] at hsegs
          exact mid_eq_of_length hsegs (by
            have h1 := congrArg List.length hU; have h2 := congrArg List.length hV₁
            rw [List.length_map] at h1 h2; omega)
        subst e
        exact ⟨kd, by rw [← hportA]; exact hkd, Relation.EqvGen.refl _⟩
      · have e : s = sB := by
          rw [hsplit] at hsegs
          have hsegs' : U₁ ++ s :: U₂ = (V₁ ++ [sA]) ++ sB :: V₂ := by rw [hsegs]; simp
          exact mid_eq_of_length hsegs' (by
            have h1 := congrArg List.length hU; have h2 := congrArg List.length hV₁
            rw [List.length_map, List.length_append] at h1; rw [List.length_map] at h2
            simp only [List.length_append, List.length_singleton]; simp only [List.length_singleton] at h1; omega)
        subst e
        rw [hportB] at hkd
        refine ⟨(n - kd.1 - (W.word Q).length, !kd.2), (portOccs_flip_mem_seg W hkd).1, ?_⟩
        have hlB := I.link s hmB kd (by rw [hportB]; exact hkd)
        unfold OrgLink at hlB; rw [horgB] at hlB; dsimp only at hlB
        have hlA := I.link sA hmA (n - kd.1 - (W.word Q).length, !kd.2)
          (by rw [hportA]; exact (portOccs_flip_mem_seg W hkd).1)
        unfold OrgLink at hlA; rw [horgA] at hlA; dsimp only at hlA
        have key : segBlk W Q ℓ true s.port kd = segBlk W Q ℓ false sA.port (n - kd.1 - (W.word Q).length, !kd.2) := by
          rw [hportB, hportA, segBlk_true_flip]
        rw [key] at hlB
        exact hconv _ _ (Relation.EqvGen.trans _ _ _ hlB (Relation.EqvGen.symm _ _ hlA))
    have hbA := portOccs_bound W Q _ kdA hkdA
    rw [portWordAt_length] at hbA
    simp only at hbA
    have hlenA : (segLetters W sA).length = n := by rw [length_segLetters, hportA]
    have hstepA : Record.WStep Cat K (r.clearVertex x) q (.content f (segBlk W Q sA.leaf sA.rev sA.port kdA))
        (.side itA.key itA.sideCode (patomsFlen Cat ws Cp + kdA.1) kdA.2) := by
      apply wStep_reading hf'
      intro p hp
      rw [hIL] at hp
      have hsp := segPlace_lt W Q hbA hp
      refine ⟨(pre.flatMap (tokSlots Cat ws)).length + patomsFlen Cat ws Cp + segPlace W Q kdA p, sA.rev, ?_, ?_⟩
      · rw [htgt, hsegs, ← hbase, flatMap_mid_getElem? _ _ _ _ (by rw [hlenA]; exact hsp)]
        have := segLetters_blk W Q sA (kd := kdA) (by rw [hportA]; exact hbA) hp
        rw [this, hprog]
      · rw [hslots, (pair_place Cat ws pre postF' itA itB Cp B' P S' (o := segPlace W Q kdA p) (by omega)
          hokE).1, hIL]
        unfold segPlace; split <;> simp_all <;> omega
    have hside := hHalves pre' post' itA itB Cp B' P S' hhub kdA hkdA
    refine ⟨_, hside, Relation.EqvGen.trans _ _ _ c₀ (Relation.EqvGen.trans _ _ _ cA
      (Relation.EqvGen.rel _ _ ⟨hblk sA hmA kdA (by rw [hportA]; exact hkdA), hside, hstepA⟩)), Or.inl ⟨_, _, _, _, rfl⟩⟩
  | none =>
    obtain ⟨X, it, inv, Y, l, L₁, L₂, its₁, its₂, hAt, hits₁, hpl, hw, hin, hpl₂, hpos', hlen⟩ :=
      hnone (by simp [TgtSeg.shape, hso])
    simp only [TgtSeg.shape] at hpos' hpl₂
    -- the cover of the face before the clearing
    have hf₀ : f < (r.clearGrown x).faces.length := by rw [clearGrown_faces]; exact hf
    obtain ⟨-, -, hsl⟩ := hfc f hf₀ its'.flatten hl₀
    rw [hp₀] at hsl
    have hIL₀ : Record.itemLen Cat (r.clearGrown x) q = (W.word Q).length := by
      rw [itemLen_eq_qLen (Cat := Cat) (r := r.clearGrown x) (by rw [hp₀]; exact hqw), hp₀]
    have hqo : q < r.program.length := by
      by_contra hqn
      obtain ⟨-, more, hws⟩ := clearData_program hd hS.backward hS.treesBelow hS.fit
      have hmem : s.port ∈ Cat.ports ws l := by rw [hpl₂]; simp
      obtain ⟨it', hit', hπ⟩ := List.mem_flatMap.mp hmem
      have hl' : l ∈ its' := by rw [hits₁]; simp
      have h0 := oldPort_noNewOcc (Cat := Cat) hCat hNew (more := more) hS.backward (Nat.le_of_not_lt hqn)
        (by rw [← hws]; exact hqw) (hitsO l hl' it' hit') s.port (by rw [← hws]; exact hπ)
      rw [← hws] at h0
      rw [h0] at hkd; cases hkd
    have hpos₀ : 0 < Record.itemLen Cat (r.clearGrown x) q := by rw [hIL₀, ← hIL]; exact hpos hqo
    have hWL : Cat.ports ws its'.flatten =
        (Cat.ports ws its₁.flatten ++ L₁) ++ s.port :: (L₂ ++ Cat.ports ws its₂.flatten) := by
      have e : Cat.ports ws (its₁ ++ l :: its₂).flatten =
          Cat.ports ws its₁.flatten ++ Cat.ports ws l ++ Cat.ports ws its₂.flatten := by
        simp [PlusCatalogue.ports]
      rw [hits₁, e, hpl₂]; simp
    have hpLen : Cat.pLen ws (Cat.ports ws its₁.flatten ++ L₁) = s.pos := by
      have e : Cat.pLen ws (Cat.ports ws its₁.flatten ++ L₁) =
          portsLen (Cat := Cat) (ws := ws) (Cat.ports ws its₁.flatten ++ L₁) := by
        unfold PlusCatalogue.pLen portsLen PlusCatalogue.plen
        congr 1; apply List.map_congr_left; intro π _; exact portWordAt_length _ π
      rw [e, portsLen_append, hpl, hpos']; omega
    have hocc : ∀ (kd' : ℕ × Bool) (p : ℕ), occPos (Record.itemLen Cat (r.clearGrown x) q) kd' p = segPlace W Q kd' p := by
      intro kd' p; rw [hIL₀]; rfl
    rcases hsl q hqw hpos₀ _ s.port _ hWL kd hkd with ⟨κ, c, sd, hside, hsl'⟩ | ⟨f'', X₀, hX₀, hT⟩
    · -- an occurrence in an old item of the reading
      have hrel := faceTok_old_items hs hS hd (List.getElem_mem hf)
      rw [← hFT, hAt] at hrel
      have hlenl : portsLen (Cat := Cat) (ws := ws) (Cat.ports ws l) = (CAtom.old it inv).flen Cat ws := by
        unfold portsLen; rw [portsLen_items l hin]; simp [flatLenItems, hw, CAtom.flen]
      rw [hpl₂, portsLen_append] at hlenl
      have h3 : portsLen (Cat := Cat) (ws := ws) (s.port :: L₂) =
          (W.word s.port.1).length + portsLen (Cat := Cat) (ws := ws) L₂ := by
        simp only [portsLen, List.map_cons, List.sum_cons]; rfl
      rw [h3] at hlenl
      have hop : ∀ p < (W.word Q).length, portsLen (Cat := Cat) (ws := ws) L₁ + segPlace W Q kd p <
          (CAtom.old it inv).flen Cat ws := by
        intro p hp; have := segPlace_lt W Q hbs hp; omega
      have hslot : ∀ p < (W.word Q).length, ((it.unren r.freshKey).key, (it.unren r.freshKey).sideCode,
          portsLen (Cat := Cat) (ws := ws) L₁ + segPlace W Q kd p) = (κ, c, occPos (Record.itemLen Cat
            (r.clearGrown x) q) sd p) := by
        intro p hp
        have h₁ := hsl' p (by rw [hIL₀]; exact hp)
        have h₂ := oldSlots_at Cat ws r.freshKey (fun it => Record.itemLen Cat (r.clearGrown x) it.node) hL X Y it inv _
          hrel (hop p hp)
        rw [← hrs₀] at h₂
        rw [hpLen, hocc, hpos'] at h₁
        rw [show 0 + oldFlen Cat ws X + portsLen (Cat := Cat) (ws := ws) L₁ + segPlace W Q kd p =
          oldFlen Cat ws X + (portsLen (Cat := Cat) (ws := ws) L₁ + segPlace W Q kd p) by omega, h₂] at h₁
        exact Option.some.inj h₁
      have hQpos : 0 < (W.word Q).length := by rw [← hIL]; exact hpos hqo
      have h0 := hslot 0 hQpos
      simp only [Prod.mk.injEq] at h0
      obtain ⟨hκ, hc, -⟩ := h0
      have hside' : Record.SideOcc Cat (r.clearGrown x) q (it.unren r.freshKey).key (it.unren r.freshKey).sideCode sd := by
        rw [hκ, hc]; exact hside
      -- the token of the old atom
      obtain ⟨pre, tk, post, Cp, a', Cs, eT, htk, ha', hX⟩ := tokAtoms_split FT X Y (.old it inv) hAt
      obtain rfl : a' = PAtom.old it inv := by
        cases a' <;> simp [PAtom.erase] at ha'
        obtain ⟨rfl, rfl⟩ := ha'; rfl
      obtain ⟨itN, rfl⟩ : ∃ itN, tk = (CTok.item itN, Cp ++ PAtom.old it inv :: Cs) := by
        obtain ⟨t, C⟩ := tk
        simp only at htk; subst htk
        have hk := hok (t, Cp ++ PAtom.old it inv :: Cs) (by rw [eT]; simp)
        cases t with
        | item it' => exact ⟨it', rfl⟩
        | gap g =>
          have := hk.2.1 g rfl
          rcases Cp with _ | ⟨c', Cp⟩ <;> simp at this
        | corner c' => simp [FaceTokOK, CTok.isCornerB] at hk
      have hlenS : (r.hubSecTok x).length = (splitCorners (chainToks ch gp)).length := by
        have := congrArg List.length (hubTok_split_toks hs hS hd); simpa using this
      have hmemT : (CTok.item itN, Cp ++ PAtom.old it inv :: Cs) ∈
          r.faceTok x (r.hubSecTok x).length (r.faces.getD f ([], [], 0)) := by
        rw [hlenS, List.getD_eq_getElem _ _ hf, ← hFT, eT]; simp
      have hsideW := hOlds itN it inv Cp Cs hmemT sd hside'
      have hokP : ∀ tk ∈ pre, FaceTokOK tk := fun tk h => hok tk (by rw [eT]; simp [h])
      have hstep : Record.WStep Cat K (r.clearVertex x) q (.content f (segBlk W Q s.leaf s.rev s.port kd))
          (.side itN.key itN.sideCode (patomsFlen Cat ws Cp + sd.1) sd.2) := by
        apply wStep_reading hf'
        intro p hp
        rw [hIL] at hp
        refine ⟨(U₁.flatMap (segLetters W)).length + segPlace W Q kd p, s.rev, htgt_s p hp, ?_⟩
        have hpos₂ : (U₁.flatMap (segLetters W)).length + segPlace W Q kd p =
            (pre.flatMap (tokSlots Cat ws)).length + (patomsFlen Cat ws Cp + (portsLen (Cat := Cat) (ws := ws) L₁ +
              segPlace W Q kd p)) := by
          rw [hstart, hlen, hX, ← atoms_base_len pre hokP Cp]; omega
        have hoC : patomsFlen Cat ws Cp + (portsLen (Cat := Cat) (ws := ws) L₁ + segPlace W Q kd p) <
            patomsFlen Cat ws (Cp ++ PAtom.old it inv :: Cs) := by
          rw [patomsFlen_append, patomsFlen_cons]
          have := hop p hp
          simp only [PAtom.flen, PAtom.erase]; omega
        rw [hslots, eT, hpos₂, tokSlots_mid Cat ws pre post itN _ hoC]
        have h₃ := hslot p hp
        simp only [Prod.mk.injEq] at h₃
        obtain ⟨-, -, h₃⟩ := h₃
        rw [hocc] at h₃
        rw [hIL, h₃]
        have hb₀ : p < (W.word Q).length := hp
        cases hsd : sd.2 <;>
          simp only [segPlace, hsd, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] <;>
          omega
      exact ⟨_, hsideW, Relation.EqvGen.trans _ _ _ c₀
        (Relation.EqvGen.rel _ _ ⟨hblk s hs' kd hkd, hsideW, hstep⟩), Or.inl ⟨_, _, _, _, rfl⟩⟩
    · -- an occurrence in the content before the clearing
      have hT0 := hT 0 hpos₀
      simp only [List.getElem?_map, tgtL] at hT0
      obtain ⟨v, -, hv⟩ := Option.map_eq_some_iff.mp hT0
      have hff : f'' = f := by
        simp only [Record.wLetter, WPos.content.injEq] at hv; exact hv.1.symm
      rw [hff] at hX₀ hT
      have hX₀o : OccAt W E₀ Q X₀ := by have := hX₀.2; rw [hp₀] at this; exact this
      have hlink := I.link s hs' kd hkd
      unfold OrgLink at hlink; rw [hso] at hlink; dsimp only at hlink
      have hc := hlink X₀ hX₀o (fun p hp => by
        have h₁ := hT p (by rw [hIL₀]; exact hp)
        rw [hpLen, hocc] at h₁
        simp only [List.getElem?_map, tgtL, Record.wLetter, hp₀] at h₁
        obtain ⟨v, hv₁, hv₂⟩ := Option.map_eq_some_iff.mp h₁
        obtain ⟨vb, hvb, rfl⟩ := Option.map_eq_some_iff.mp hv₁
        simp only [WPos.content.injEq, true_and] at hv₂
        exact ⟨vb.2, by rw [hvb, ← hv₂]⟩)
      refine ⟨.content f X₀, ⟨hf', by rw [hprog, htag]; exact I.sub X₀ hX₀o⟩,
        Relation.EqvGen.trans _ _ _ c₀ (hconv _ _ hc), Or.inr ⟨X₀, rfl, ?_⟩⟩
      obtain ⟨e, he, h₁, -⟩ := hX₀o
      have := leavesFrom_lt E₀ 0 e he
      show X₀.leaf < leafCount E₀
      omega

/-- **A new node of the clearing has no occurrence in the content of a face before the clearing**: that content,
expanded in the program of the clearing, is the old expansion renamed, and the address of a new node is no renamed
address. -/
theorem oldContent_noNewOcc (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hS : StageInv K letters r) (hfs : r.FormsSound K Kt) (hcov : Record.Covered Cat K r)
    (hd : r.clearData x = some (ρ, ch, gp, ws)) {f : ℕ} (hf : f < r.faces.length)
    {q : ℕ} (hq₀ : r.program.length ≤ q) (hq : q < ws.length) (X : OccBlock) :
    ¬ OccAt (Cat.plusProgram ws) (r.cvE₀ Cat K x f) (Cat.flatAddr ws q) X := by
  obtain ⟨-, more, hws⟩ := clearData_program hd hS.backward hS.treesBelow hS.fit
  have hg : (r.clearGrown x) = { r with program := ws } := by unfold Record.clearGrown; rw [hd]
  have hp₀ : (r.clearGrown x).program = ws := by rw [hg]
  have hgext : r.Extends (r.clearGrown x) := ⟨⟨more, by rw [hp₀]; exact hws⟩, ⟨[], by rw [hg]; simp⟩⟩
  have hc₀ : (r.faces[f]).2.2 < r.exprs.length := by
    obtain ⟨fm, hfm, hn⟩ := hfs.2 _ (List.getElem_mem hf); have := (hfs.1 fm hfm).1; rw [hn] at this; exact this
  have hfc₀ : Record.faceContent (r.clearGrown x) f = (r.faces[f]).2.2 := by
    rw [hg]; simp [Record.faceContent, List.getElem?_eq_getElem hf]
  have e := nodeTagged_extend_grow hCat hK hS.growInv hcov hgext hc₀
  have hE : Cat.FlatExt r.program (r.clearGrown x).program := by
    rw [hp₀, hws]; exact hCat r.program more hS.backward
  show ¬ OccAt (Cat.plusProgram ws) (Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f))
    (Cat.flatAddr ws q) X
  rw [hfc₀, e, ← hp₀]
  exact occAt_extRen_new hE hNew hS.backward ⟨more, by rw [hp₀]; exact hws⟩ hq₀ (by rw [hp₀]; exact hq) _ X

/-- An occurrence at a leaf of the first expression of a chain of placed cups is an occurrence in it. -/
theorem occAt_chainE_old {W : WordProgram} {E₀ : CExpr Pd.R.signature} {ss : List PlusCatalogue.CupData} {Q : ℕ}
    {B : OccBlock} (h : OccAt W (Cat.chainE ws E₀ ss) Q B) (hlt : B.leaf < leafCount E₀) : OccAt W E₀ Q B := by
  obtain ⟨e, he, h₁, h₂⟩ := h
  obtain ⟨rest, hr, hrest⟩ := PlusCatalogue.leavesFrom_chainE_prefix (Cat := Cat) (ws := ws) E₀ ss
  rw [hr] at he
  rcases List.mem_append.mp he with he | he
  · exact ⟨e, he, h₁, h₂⟩
  · have := (hrest e he).1; omega

/-- **Every occurrence of a new node of the clearing in a content after the clearing is on a chain of steps to an
occurrence in an item**, when the items of the face carry the occurrences of their atoms. -/
theorem clearContentChains_new (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hs : ClearSpot r x) (hS : StageInv K letters r) (hfs : r.FormsSound K Kt) (hcov : Record.Covered Cat K r)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hfc : FaceCover Cat K (r.clearGrown x))
    (hd : r.clearData x = some (ρ, ch, gp, ws)) {f : ℕ} (hf : f < r.faces.length) {q : ℕ}
    (hq₀ : r.program.length ≤ q) (hq : q < ws.length)
    (hH : Record.ClearSideHalves Cat K r x ws q) (hO : Record.ClearSideOlds Cat K r x ws q f) (B : OccBlock)
    (hB : Record.WBlockAt Cat K (r.clearVertex x) q (.content f B)) :
    ∃ κ c off rev, Record.WBlockAt Cat K (r.clearVertex x) q (.side κ c off rev) ∧
      Record.WChainLinked Cat K (r.clearVertex x) q (.content f B) (.side κ c off rev) := by
  obtain ⟨-, hprog, -, -⟩ := clearVertex_extends hS hd
  obtain ⟨its', htag, -⟩ := clear_face_segs (Kt := Kt) hCat hK hs hS hfs hcov hl hold hfc hd hf
  have hno := oldContent_noNewOcc (Kt := Kt) hCat hNew hK hS hfs hcov hd hf hq₀ hq
  have hold' : ∀ X : OccBlock, Record.WBlockAt Cat K (r.clearVertex x) q (.content f X) →
      ¬ X.leaf < leafCount (r.cvE₀ Cat K x f) := by
    intro X hX hlt
    obtain ⟨-, hXo⟩ := hX
    rw [hprog, htag] at hXo
    exact hno X (occAt_chainE_old hXo hlt)
  by_cases hle : leafCount (r.cvE₀ Cat K x f) ≤ B.leaf
  · obtain ⟨B', hB', hc, h⟩ := clearContentChains_of (Kt := Kt) hCat hNew hK hs hS hfs hcov hl hold hfc hd f hf q
      (by rw [hprog]; exact hq) (fun h => absurd h (Nat.not_lt.mpr hq₀)) hH hO B hB hle
    rcases h with ⟨κ, c, off, rev, rfl⟩ | ⟨X, rfl, hX⟩
    · exact ⟨κ, c, off, rev, hB', hc⟩
    · exact absurd hX (hold' X hB')
  · exact absurd (Nat.lt_of_not_le hle) (hold' B hB)

end Content

end SymPlGH.Paper.Section14Record
