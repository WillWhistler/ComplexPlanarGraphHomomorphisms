module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexContentChains
public import SymPlGH.Paper.Section14RecordPlusRunsTgtCoverNodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexSideOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOccsSup
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexStepsDef
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexBlockFields
public import SymPlGH.Paper.Section14RecordPlusRunsMoveProgramPrefix

/-!
# An old step between a content and an item, after the clearing (Theorem 14.10, Lemma 14.23)

An occurrence of an old node in the content of a face before the clearing whose letters the face reads at the
letters of an occurrence in an item stands at the ports of the items of the content (`Record.tgtBlock_of_target`, the
content renamed by the program of the clearing), at a segment of the first target; through the identities of the
placed cups it is chained to the occurrence in that segment at the target after the clearing (`SegInv.link`), which
the face reads at the item of the token of the old atom of the item, carried there (`Record.ClearSideOlds`), at
letters that go back to those of the old item (`clearContentSteps_of`). With the statements on the contents proved,
the maps of the occurrences are the block fields of the subdivision of the clearing (`cvBlockFields_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Even.Open

/-! ## The places of the letters of an item in the reading -/

/-- **Two letters of one item stand in the reading at places as far apart as the letters.** -/
theorem oldSlots_pos (L : RItem → ℕ) :
    ∀ (R : List RItem), (R.map RItem.ks).Nodup → ∀ (j j' κ c k k' : ℕ),
      (R.flatMap (oldSlotsOf L))[j]? = some (κ, c, k) → (R.flatMap (oldSlotsOf L))[j']? = some (κ, c, k') →
      j + k' = j' + k
  | [], _, j, j', κ, c, k, k', h, _ => by simp at h
  | a :: R, hnd, j, j', κ, c, k, k', h, h' => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hlen : (oldSlotsOf L a).length = L a := by simp [oldSlotsOf]
    have hfirst : ∀ (i : ℕ) (t : ℕ × ℕ × ℕ), (oldSlotsOf L a)[i]? = some t → t = (a.key, a.sideCode, i) := by
      intro i t ht
      obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.mp ht
      simp [oldSlotsOf] at e
      exact e.symm
    have hrest : ∀ (i : ℕ) (t : ℕ × ℕ × ℕ), ((R.flatMap (oldSlotsOf L)))[i]? = some t → ∃ b ∈ R, t.1 = b.key ∧ t.2.1 = b.sideCode := by
      intro i t ht
      obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp (List.mem_of_getElem? ht)
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp hm
      exact ⟨b, hb, rfl, rfl⟩
    have hks : ∀ b ∈ R, ¬ (b.key = a.key ∧ b.sideCode = a.sideCode) := by
      rintro b hb ⟨e1, e2⟩
      apply hnd.1
      refine List.mem_map.mpr ⟨b, hb, ?_⟩
      obtain ⟨bk, bs, bn⟩ := b
      obtain ⟨ak, as, an⟩ := a
      simp only at e1 e2
      subst e1
      simp [RItem.ks, RItem.sideCode_inj _ _ _ e2]
    rw [List.flatMap_cons] at h h'
    by_cases hj : j < (oldSlotsOf L a).length <;> by_cases hj' : j' < (oldSlotsOf L a).length
    · rw [List.getElem?_append_left hj] at h
      rw [List.getElem?_append_left hj'] at h'
      have e := hfirst _ _ h
      have e' := hfirst _ _ h'
      simp only [Prod.mk.injEq] at e e'
      omega
    · rw [List.getElem?_append_left hj] at h
      rw [List.getElem?_append_right (by omega)] at h'
      have e := hfirst _ _ h
      simp only [Prod.mk.injEq] at e
      obtain ⟨b, hb, e1, e2⟩ := hrest _ _ h'
      exact absurd ⟨by rw [← e1, e.1], by rw [← e2, e.2.1]⟩ (hks b hb)
    · rw [List.getElem?_append_left hj'] at h'
      rw [List.getElem?_append_right (by omega)] at h
      have e := hfirst _ _ h'
      simp only [Prod.mk.injEq] at e
      obtain ⟨b, hb, e1, e2⟩ := hrest _ _ h
      exact absurd ⟨by rw [← e1, e.1], by rw [← e2, e.2.1]⟩ (hks b hb)
    · rw [List.getElem?_append_right (by omega)] at h h'
      have := oldSlots_pos L R hnd.2 _ _ κ c k k' h h'
      omega

section Shapes

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {ws : WordProgram}

/-- The segment of a port of the first target, among the segments of the ports. -/
theorem virtSegs_shape_at (W : WordProgram) : ∀ (L₁ R₁ : List (ℕ × Bool)) (w : ℕ × Bool) (j : ℕ),
    ∃ S₁ S₂, (virtSegs W (L₁ ++ w :: R₁) j).map TgtSeg.shape =
      S₁ ++ (w, none, j + (L₁.map fun π => (W.word π.1).length).sum) :: S₂
  | [], R₁, w, j => ⟨[], (virtSegs W R₁ (j + (W.word w.1).length)).map TgtSeg.shape, by simp [virtSegs, TgtSeg.shape]⟩
  | π :: L₁, R₁, w, j => by
    obtain ⟨S₁, S₂, e⟩ := virtSegs_shape_at W L₁ R₁ w (j + (W.word π.1).length)
    refine ⟨(π, none, j) :: S₁, S₂, ?_⟩
    simp only [List.cons_append, virtSegs, List.map_cons, e, List.sum_cons, TgtSeg.shape, Nat.add_assoc]

/-- **Every port of the items of an old atom has its segment**, at its place among the old letters. -/
theorem atomShapes_port {A : List CAtom} {its : List (List Item)} {j k : ℕ} {S : List SegShape}
    (h : AtomShapes Cat ws A its j k S) :
    ∀ (L₁ R₁ : List (ℕ × Bool)) (w : ℕ × Bool), Cat.ports ws its.flatten = L₁ ++ w :: R₁ →
      ∃ S₁ S₂, S = S₁ ++ (w, none, j + portsLen (Cat := Cat) (ws := ws) L₁) :: S₂ := by
  induction h with
  | nil j k => intro L₁ R₁ w e; simp [PlusCatalogue.ports] at e
  | gapNone A its j k S h ih => exact ih
  | old it inv l A its j k S hw hin h ih =>
    intro L₁ R₁ w e
    have hpl : portsLen (Cat := Cat) (ws := ws) (Cat.ports ws l) = (CAtom.old it inv).flen Cat ws := by
      unfold portsLen; rw [portsLen_items l hin]; simp [flatLenItems, hw, CAtom.flen]
    have e' : Cat.ports ws l ++ Cat.ports ws its.flatten = L₁ ++ w :: R₁ := by
      rw [← e]; simp [PlusCatalogue.ports]
    rcases List.append_eq_append_iff.mp e' with ⟨a', hL, hR⟩ | ⟨c', hl', hR'⟩
    · obtain ⟨S₁, S₂, e₂⟩ := ih a' R₁ w hR
      refine ⟨oldShapes Cat ws (Cat.ports ws l) j ++ S₁, S₂, ?_⟩
      rw [e₂, hL]
      simp only [List.append_assoc]
      rw [portsLen_append, hpl, ← Nat.add_assoc]
    · rcases c' with _ | ⟨c₀, c''⟩
      · simp only [List.append_nil] at hl'
        simp only [List.nil_append] at hR'
        obtain ⟨S₁, S₂, e₂⟩ := ih [] R₁ w hR'.symm
        refine ⟨oldShapes Cat ws (Cat.ports ws l) j ++ S₁, S₂, ?_⟩
        rw [e₂]
        simp only [List.append_assoc]
        rw [← hl', hpl]; simp [portsLen]
      · simp only [List.cons_append, List.cons.injEq] at hR'
        obtain ⟨rfl, hR''⟩ := hR'
        obtain ⟨S₁, S₂, e₂⟩ := virtSegs_shape_at (Cat.plusProgram ws) L₁ c'' w j
        refine ⟨S₁, S₂ ++ S, ?_⟩
        unfold oldShapes
        rw [hl', e₂]
        simp [portsLen]
  | cup P ℓ A its j k S hP h ih =>
    intro L₁ R₁ w e
    obtain ⟨S₁, S₂, e₂⟩ := ih L₁ R₁ w e
    exact ⟨_ :: _ :: S₁, S₂, by rw [e₂]; rfl⟩

/-- **The atoms of a face without cups are old items and empty gaps.** -/
theorem atomShapes_plain {A : List CAtom} {its : List (List Item)} {j k : ℕ} {S : List SegShape}
    (h : AtomShapes Cat ws A its j k S) (hn : ∀ sh ∈ S, sh.2.1 = none) :
    ∀ a ∈ A, (∃ it inv, a = .old it inv) ∨ a = .gapM none := by
  induction h with
  | nil => intro a ha; simp at ha
  | gapNone A its j k S h ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inr rfl
    · exact ih hn a ha
  | old it inv l A its j k S hw hin h ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inl ⟨it, inv, rfl⟩
    · exact ih (fun sh hsh => hn sh (List.mem_append_right _ hsh)) a ha
  | cup P ℓ A its j k S hP h ih =>
    exfalso
    have := hn _ (List.mem_cons_self)
    simp at this

/-- Without cups the old letters of a list of atoms are its letters. -/
theorem oldFlen_plain : ∀ (X : List CAtom), (∀ a ∈ X, (∃ it inv, a = .old it inv) ∨ a = .gapM none) →
    oldFlen Cat ws X = (Cat.flatW (atomsWord ws X)).length
  | [], _ => by simp [oldFlen, cleanA, atomsWord]
  | a :: X, h => by
    have ih := oldFlen_plain X (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rcases h a List.mem_cons_self with ⟨it, inv, rfl⟩ | rfl
    · rw [oldFlen_cons_old Cat ws it inv X, ih]
      simp [atomsWord, Cat.flatW_append, CAtom.flen]
    · rw [oldFlen_cons_other Cat ws (a := CAtom.gapM none) rfl X, ih]
      simp [atomsWord, CAtom.word]

end Shapes

section Steps

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record}
  {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}

/-- **An old step between a content and an item read by the face continues on the cleared record** (Theorem 14.10,
Lemma 14.23). -/
theorem clearContentSteps_of (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hF : Cat.FlatCat) (hs : ClearSpot r x)
    (hS : StageInv K letters r) (hS' : StageInv K letters (r.clearVertex x)) (hfs : r.FormsSound K Kt)
    (hcov : Record.Covered Cat K r) (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program)
    (hfc : FaceCover Cat K (r.clearGrown x)) (hd : r.clearData x = some (ρ, ch, gp, ws)) :
    ClearContentSteps Cat K r x ws := by
  intro f hf q B κ c off rev hq hpos hB hT hst
  obtain ⟨-, hprog, -, -⟩ := clearVertex_extends hS hd
  have hp₀ : (r.clearGrown x).program = ws := Record.clearGrown_program_eq hd
  obtain ⟨-, more, hmore⟩ := clearData_program hd hS.backward hS.treesBelow hS.fit
  have hqw : q < ws.length := by rw [hmore, List.length_append]; omega
  have hql : q < (r.clearVertex x).program.length := by rw [hprog]; exact hqw
  have hf' : f < (r.clearVertex x).faces.length := by rw [clearVertex_faces_length]; exact hf
  obtain ⟨its', htag, hcup, hco, hP, hf₂, hits, hitsO, hl₀, -, hrs₀, hL⟩ :=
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
  have hIL₀ : Record.itemLen Cat (r.clearGrown x) q = (W.word Q).length := by
    rw [itemLen_eq_qLen (Cat := Cat) (r := r.clearGrown x) (by rw [hp₀]; exact hqw), hp₀]
  have hIL : Record.itemLen Cat (r.clearVertex x) q = (W.word Q).length := by
    rw [itemLen_eq_qLen (Cat := Cat) hql, hprog]
  have hQpos : 0 < (W.word Q).length := by rw [← hIL₀]; exact hpos
  -- the places of the letters of the step
  have hst' : ∀ p < (W.word Q).length, ∃ (j : ℕ) (b : Bool), (runTgt W E₀ 0)[j]? = some (blockLetter W Q B p, b) ∧
      (Record.readingSlots Cat (r.clearGrown x) f)[j]? =
        some (κ, c, occPos (Record.itemLen Cat (r.clearGrown x) q) (off, rev) p) := by
    intro p hp
    obtain ⟨-, j, b, h1, h2⟩ := hst p (by rw [hIL₀]; exact hp)
    refine ⟨j, b, ?_, ?_⟩
    · rw [hp₀] at h1; exact h1
    · rw [h2]; rfl
  choose! jf bf hjf₁ hjf₂ using hst'
  have hks : ((Record.faceReading r.faces[f]).map RItem.ks).Nodup := by
    have h₁ := hS.keyed.1
    unfold Record.allItems at h₁
    rw [List.map_flatMap] at h₁
    have h₂ := (List.nodup_flatMap.mp h₁).1 _ (List.getElem_mem hf)
    unfold Record.faceReading
    exact ((List.reverse_perm _).flatten.map RItem.ks).nodup_iff.mpr h₂
  have hadj : AdjPlaces (Cat.qLen ws Q) jf := by
    intro p hp
    have hp' : p + 1 < (W.word Q).length := hp
    have e := oldSlots_pos (fun it => Record.itemLen Cat (r.clearGrown x) it.node) _ hks _ _ κ c _ _
      (by rw [← hrs₀]; exact hjf₂ p (by omega)) (by rw [← hrs₀]; exact hjf₂ (p + 1) hp')
    rw [hIL₀] at e
    unfold occPos at e
    cases rev <;> simp at e <;> omega
  -- the occurrence at the ports of the items of the content
  have hgrow := Record.clearGrown_progGrow hS x
  have hGI := hS.growInv
  have hR := Record.ProgGrow.ren hCat hGI hgrow
  have hPE := Record.ProgGrow.prog_ext hCat hGI hgrow
  have htag₀ := Record.ProgGrow.tagged hCat hK hGI hcov hgrow hf
  have hcf : Record.faceContent (r.clearGrown x) f = Record.faceContent r f := by
    unfold Record.faceContent; rw [hgrow.faces]
  have hci := Record.ProgGrow.content_lt hGI hgrow hf
  have hlegsr : r.exprLegs K (Record.faceContent r f) = some ([], its'.flatten) := by
    rw [← (exprLegs_of_prefix K hK (X := r.clearGrown x) (Y := r) hgrow.more.choose_spec hgrow.exprs hS.backward
      hS.exprsBelow _ hci).1, ← hcf]
    exact hl₀
  have hInP : ∀ it ∈ its'.flatten, it.InProgram r.program := by
    intro it hit
    obtain ⟨l', hl', hi'⟩ := List.mem_flatten.mp hit
    exact hitsO l' hl' it hi'
  have htc := tgtCover_ren hR (Record.tgtCover_nodeTagged (Cat := Cat) (K := K) hl hold hS.typed hcov hq _ hlegsr)
  rw [← htag₀, ← PlusCatalogue.ports_ren hPE its'.flatten hInP, extRen_flat hPE.flat hq, hp₀] at htc
  have hBo : OccAtO Cat ws E₀ 0 Q B := by have := hB.2; rw [hp₀] at this; exact this
  obtain ⟨L₁, w, R₁, kd, ⟨hW', hk, -, -⟩, hposj⟩ := htc B hBo hQpos jf hadj (fun p hp => by
    simpa [tgtL] using congrArg (Option.map Prod.fst) (hjf₁ p hp))
  -- the segment of the port
  obtain ⟨S₁, S₂, hS12⟩ := atomShapes_port hshp L₁ R₁ w hW'
  obtain ⟨U₁, R', hsplit, hU₁, hR'⟩ := List.map_eq_append_iff.mp hS12
  obtain ⟨s, U₂, rfl, hsh, hU₂⟩ := List.map_eq_cons_iff.mp hR'
  have hs' : s ∈ segs := by rw [hsplit]; simp
  have hso : s.org = none := congrArg (fun z => z.2.1) hsh
  have hsport : s.port = w := congrArg Prod.fst hsh
  have hspos : s.pos = 0 + portsLen (Cat := Cat) (ws := ws) L₁ := congrArg (fun z => z.2.2) hsh
  have hmap : segs.map TgtSeg.shape = U₁.map TgtSeg.shape ++ s.shape :: U₂.map TgtSeg.shape := by
    rw [hsplit]; simp
  obtain ⟨hnone, -⟩ := atomShapes_mem hshp _ _ _ hmap
  obtain ⟨X, it, inv, Y, l, L₁', L₂', its₁, its₂, hAt, hits₁, hpl, hw, hin, hpl₂, hpos', hlen⟩ :=
    hnone (by simp [TgtSeg.shape, hso])
  simp only [TgtSeg.shape] at hpos' hpl₂
  have hpLen : ∀ L : List (ℕ × Bool), Cat.pLen ws L = portsLen (Cat := Cat) (ws := ws) L := by
    intro L
    unfold PlusCatalogue.pLen portsLen PlusCatalogue.plen
    congr 1; apply List.map_congr_left; intro π _; exact portWordAt_length _ π
  have hocc : ∀ (kd' : ℕ × Bool) (p : ℕ), Cat.occPos ws Q kd' p = segPlace W Q kd' p := fun _ _ => rfl
  have hjs : ∀ p < (W.word Q).length, jf p = s.pos + segPlace W Q kd p := by
    intro p hp
    rw [← hposj p hp, hpLen, hspos, hocc]; omega
  -- the old slots of the item
  have hrel := faceTok_old_items hs hS hd (List.getElem_mem hf)
  rw [← hFT, hAt] at hrel
  have hlenl : portsLen (Cat := Cat) (ws := ws) (Cat.ports ws l) = (CAtom.old it inv).flen Cat ws := by
    unfold portsLen; rw [portsLen_items l hin]; simp [flatLenItems, hw, CAtom.flen]
  rw [hpl₂, portsLen_append] at hlenl
  have h3 : portsLen (Cat := Cat) (ws := ws) (s.port :: L₂') =
      (W.word s.port.1).length + portsLen (Cat := Cat) (ws := ws) L₂' := by
    simp only [portsLen, List.map_cons, List.sum_cons]; rfl
  rw [h3] at hlenl
  have hkd : kd ∈ portOccs W Q s.port := by rw [hsport]; exact hk
  have hbs := portOccs_bound W Q _ kd hkd
  rw [portWordAt_length] at hbs
  have hop : ∀ p < (W.word Q).length, portsLen (Cat := Cat) (ws := ws) L₁' + segPlace W Q kd p <
      (CAtom.old it inv).flen Cat ws := by
    intro p hp; have := segPlace_lt W Q hbs hp; omega
  have hslot : ∀ p < (W.word Q).length, ((it.unren r.freshKey).key, (it.unren r.freshKey).sideCode,
      portsLen (Cat := Cat) (ws := ws) L₁' + segPlace W Q kd p) =
        (κ, c, occPos (Record.itemLen Cat (r.clearGrown x) q) (off, rev) p) := by
    intro p hp
    have h₁ := hjf₂ p hp
    have h₂ := oldSlots_at Cat ws r.freshKey (fun it => Record.itemLen Cat (r.clearGrown x) it.node) hL X Y it inv _
      hrel (hop p hp)
    rw [← hrs₀] at h₂
    rw [hjs p hp, hpos', show 0 + oldFlen Cat ws X + portsLen (Cat := Cat) (ws := ws) L₁' + segPlace W Q kd p =
      oldFlen Cat ws X + (portsLen (Cat := Cat) (ws := ws) L₁' + segPlace W Q kd p) by omega, h₂] at h₁
    exact Option.some.inj h₁
  have h0 := hslot 0 hQpos
  simp only [Prod.mk.injEq] at h0
  obtain ⟨hκ, hc, -⟩ := h0
  have hside' : Record.SideOcc Cat (r.clearGrown x) q (it.unren r.freshKey).key (it.unren r.freshKey).sideCode
      (off, rev) := by rw [hκ, hc]; exact hT
  -- the token of the old atom
  obtain ⟨pre, tk, post, Cp, a', Cs, eT, htk, ha', hX⟩ := tokAtoms_split FT X Y (.old it inv) hAt
  obtain rfl : a' = PAtom.old it inv := by
    cases a' <;> simp [PAtom.erase] at ha'
    obtain ⟨rfl, rfl⟩ := ha'; rfl
  obtain ⟨itN, rfl⟩ : ∃ itN, tk = (CTok.item itN, Cp ++ PAtom.old it inv :: Cs) := by
    obtain ⟨t, C⟩ := tk
    simp only at htk; subst htk
    have hk' := hok (t, Cp ++ PAtom.old it inv :: Cs) (by rw [eT]; simp)
    cases t with
    | item it' => exact ⟨it', rfl⟩
    | gap g =>
      have := hk'.2.1 g rfl
      rcases Cp with _ | ⟨c', Cp⟩ <;> simp at this
    | corner c' => simp [FaceTokOK, CTok.isCornerB] at hk'
  have hlenS : (r.hubSecTok x).length = (splitCorners (chainToks ch gp)).length := by
    have := congrArg List.length (hubTok_split_toks hs hS hd); simpa using this
  have hmemT : (CTok.item itN, Cp ++ PAtom.old it inv :: Cs) ∈
      r.faceTok x (r.hubSecTok x).length (r.faces.getD f ([], [], 0)) := by
    rw [hlenS, List.getD_eq_getElem _ _ hf, ← hFT, eT]; simp
  have hSup := hubTok_occsSup Cat K hF hs hS hd
  have hsideW := clearSideOlds Cat K hs hS hd hS' hSup hql f itN it inv Cp Cs hmemT (off, rev) hside'
  have hokP : ∀ tk ∈ pre, FaceTokOK tk := fun tk h => hok tk (by rw [eT]; simp [h])
  have hslots := faceTok_slots (Cat := Cat) hs hS hd hf
  rw [← hFT] at hslots
  -- the occurrence at the target after the clearing that the old occurrence is chained to
  have hprog' : Cat.plusProgram (r.clearVertex x).program = W := by rw [hprog]
  have hQ' : Cat.flatAddr (r.clearVertex x).program q = Q := by rw [hprog]
  have hconv : ∀ B₁ B₂, ChainLinked W (Cat.chainE ws E₀ ss) Q B₁ B₂ →
      Record.WChainLinked Cat K (r.clearVertex x) q (.content f B₁) (.content f B₂) := by
    intro B₁ B₂ h
    apply wChainLinked_content hf'
    rw [hprog', hQ', htag]; exact h
  obtain ⟨Yb, hYo, hYc, hYt⟩ : ∃ Yb : OccBlock, Record.WBlockAt Cat K (r.clearVertex x) q (.content f Yb) ∧
      Record.WChainLinked Cat K (r.clearVertex x) q (.content f B) (.content f Yb) ∧
      ∀ p < (W.word Q).length, ∃ b, (runTgt (Cat.plusProgram (r.clearVertex x).program)
        (Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent (r.clearVertex x) f)) 0)[
          (Cat.flatW (atomsWord ws X)).length + portsLen (Cat := Cat) (ws := ws) L₁' + segPlace W Q kd p]? =
        some (blockLetter (Cat.plusProgram (r.clearVertex x).program) (Cat.flatAddr (r.clearVertex x).program q)
          Yb p, b) := by
    rcases hinv with ⟨h₀, hnone'⟩ | I
    · -- no placed cups: the old occurrence itself
      have hplain := atomShapes_plain hshp (fun sh hsh' => by
        obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hsh'; exact hnone' s₁ hs₁)
      have hXp : oldFlen Cat ws X = (Cat.flatW (atomsWord ws X)).length :=
        oldFlen_plain X (fun a ha => hplain a (by rw [hAt]; exact List.mem_append_left _ ha))
      have htag' : Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent (r.clearVertex x) f) = E₀ := by
        have h₀' : ss = [] := h₀
        rw [htag]
        show Cat.chainE ws E₀ ss = E₀
        rw [h₀']; rfl
      refine ⟨B, ⟨hf', by rw [htag', hprog]; exact hBo⟩, Relation.EqvGen.refl _, fun p hp => ⟨bf p, ?_⟩⟩
      rw [htag', hprog, ← hXp, show oldFlen Cat ws X + portsLen (Cat := Cat) (ws := ws) L₁' + segPlace W Q kd p =
        s.pos + segPlace W Q kd p by rw [hpos']; omega, ← hjs p hp]
      exact hjf₁ p hp
    · -- through the identities of the placed cups to the segment
      have hlink := I.link s hs' kd hkd
      unfold OrgLink at hlink; rw [hso] at hlink; dsimp only at hlink
      have hcB := hlink B hBo (fun p hp => ⟨bf p, by rw [← hjs p hp]; exact hjf₁ p hp⟩)
      have hstart : (U₁.flatMap (segLetters W)).length = shapesLen (Cat := Cat) (ws := ws) (U₁.map TgtSeg.shape) :=
        flatMap_segLetters_shapes W ws hW rfl
      have htgt : runTgt (Cat.plusProgram (r.clearVertex x).program)
          (Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent (r.clearVertex x) f)) 0 =
          segs.flatMap (segLetters W) := by
        rw [hprog, htag, ← I.layout]
      refine ⟨segBlk W Q s.leaf s.rev s.port kd, ⟨hf', by rw [hprog, htag]; exact (I.leaf s hs').occAt W Q hkd⟩,
        Relation.EqvGen.symm _ _ (hconv _ _ hcB), fun p hp => ⟨s.rev, ?_⟩⟩
      rw [htgt, hsplit, show (Cat.flatW (atomsWord ws X)).length + portsLen (Cat := Cat) (ws := ws) L₁' +
          segPlace W Q kd p = (U₁.flatMap (segLetters W)).length + segPlace W Q kd p by rw [hstart, hlen],
        flatMap_mid_getElem? _ _ _ _ (by rw [length_segLetters]; exact segPlace_lt W Q hbs hp),
        segLetters_blk W Q s hbs hp, hprog]
  -- the step at the reading
  have hstep : Record.WStep Cat K (r.clearVertex x) q (.content f Yb)
      (.side itN.key itN.sideCode (patomsFlen Cat ws Cp + off) rev) := by
    apply wStep_reading hf'
    intro p hp
    rw [hIL] at hp
    obtain ⟨b, hb⟩ := hYt p hp
    refine ⟨_, b, hb, ?_⟩
    have hpos₂ : (Cat.flatW (atomsWord ws X)).length + portsLen (Cat := Cat) (ws := ws) L₁' + segPlace W Q kd p =
        (pre.flatMap (tokSlots Cat ws)).length + (patomsFlen Cat ws Cp + (portsLen (Cat := Cat) (ws := ws) L₁' +
          segPlace W Q kd p)) := by
      rw [hX, ← atoms_base_len pre hokP Cp]; omega
    have hoC : patomsFlen Cat ws Cp + (portsLen (Cat := Cat) (ws := ws) L₁' + segPlace W Q kd p) <
        patomsFlen Cat ws (Cp ++ PAtom.old it inv :: Cs) := by
      rw [patomsFlen_append, patomsFlen_cons]
      have := hop p hp
      simp only [PAtom.flen, PAtom.erase]; omega
    rw [hslots, eT, hpos₂, tokSlots_mid Cat ws pre post itN _ hoC]
    have h₃ := hslot p hp
    simp only [Prod.mk.injEq] at h₃
    obtain ⟨-, -, h₃⟩ := h₃
    rw [h₃, hIL, hIL₀]
    unfold occPos
    cases rev <;> simp <;> omega
  refine ⟨itN.key, itN.sideCode, patomsFlen Cat ws Cp + off, rev, hsideW,
    Relation.EqvGen.trans _ _ _ hYc (Relation.EqvGen.rel _ _ ⟨hYo, hsideW, hstep⟩), fun p hp => ?_⟩
  -- the letters go back to those of the old item
  have hreg := block_letter Cat K hS'.keysNodup hS'.treesBelow hql hsideW hp
  rw [wLetter_side, cv_itemLen Cat hd] at hreg ⊢
  rw [wLetter_side]
  have hp₀' : p < (W.word Q).length := by rw [← hIL]; exact hp
  have hoo : occPos (Record.itemLen Cat (r.clearGrown x) q) (off, rev) p < (CAtom.old it inv).flen Cat ws := by
    have h₃ := hslot p hp₀'
    simp only [Prod.mk.injEq] at h₃
    rw [← h₃.2.2]; exact hop p hp₀'
  have hpp : occPos (Record.itemLen Cat (r.clearGrown x) q) (patomsFlen Cat ws Cp + off, rev) p =
      patomsFlen Cat ws Cp + occPos (Record.itemLen Cat (r.clearGrown x) q) (off, rev) p := by
    unfold occPos; simp only; split <;> omega
  rw [hpp] at hreg ⊢
  rw [← hκ, ← hc]
  have hmT : (CTok.item itN, Cp ++ PAtom.old it inv :: Cs) ∈ FT := by rw [eT]; simp
  rcases faceTok_mem hs hS hd (List.getElem_mem hf) hmT with htok | ⟨it', hit', e⟩
  · have hoo' : occPos (Record.itemLen Cat (r.clearGrown x) q) (off, rev) p < (PAtom.old it inv).flen Cat ws := by
      simpa [PAtom.flen, PAtom.erase] using hoo
    have hv : backL Cat ws (Cp ++ PAtom.old it inv :: Cs)
        (patomsFlen Cat ws Cp + occPos (Record.itemLen Cat (r.clearGrown x) q) (off, rev) p) =
          some (it, inv, occPos (Record.itemLen Cat (r.clearGrown x) q) (off, rev) p) := by
      rw [backL_at Cat ws Cp Cs _ hoo']; rfl
    rw [cvBack_chain_letter Cat K hs hS hd hS' htok hv (.inl hreg)]
    rfl
  · simp only [Prod.mk.injEq, CTok.item.injEq] at e
    obtain ⟨h1, e₂⟩ := e
    subst h1
    have hCp : Cp = [] := by
      rcases Cp with _ | ⟨a, Cp⟩
      · rfl
      · simp at e₂
    subst hCp
    simp only [List.nil_append, List.cons.injEq, PAtom.old.injEq] at e₂
    obtain ⟨⟨h2, -⟩, -⟩ := e₂
    subst h2
    have hlt := restItem_key_lt hS hit'
    have hu : it.unren r.freshKey = it := by simp [RItem.unren, Nat.not_le.mpr hlt]
    obtain ⟨T₀, hT₀, hiT₀⟩ := rest_tree hs hS hit'
    have hκo : it.key ∈ (r.otherTrees x).flatMap RTree.keys :=
      List.mem_flatMap.mpr ⟨T₀, hT₀, RTree.ritems_keys T₀ _ hiT₀⟩
    rw [hu, cvBack_side Cat K hs hS hd hS' (.inl hreg), cvBackSide_other Cat K hs hS hd hκo, patomsFlen_nil, Nat.zero_add]

/-- **The chains of the old nodes through the clearing** (Theorem 14.10, Lemma 14.23): the block fields of the
subdivision of the clearing. -/
theorem cvBlockFields_of (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hs : ClearSpot r x) (hS : StageInv K letters r) (hS' : StageInv K letters (r.clearVertex x))
    (hfs : r.FormsSound K Kt) (hcov : Record.Covered Cat K r) (hl : Cat.WordsListed r.program)
    (hold : Cat.OldWords r.program) (hfc : FaceCover Cat K (r.clearGrown x))
    (hd : r.clearData x = some (ρ, ch, gp, ws)) : CvBlockFields Cat K r x :=
  cvBlockFields Cat K hs hS hd hS' hF
    (fun _ hf => clearFaceAlign_of (Kt := Kt) hCat hK hs hS hfs hcov hl hold hfc hd hf)
    (clearCupChains_of (Kt := Kt) hCat hK hs hS hfs hcov hl hold hfc hd)
    (clearContentChains_of (Kt := Kt) hCat hNew hK hs hS hfs hcov hl hold hfc hd)
    (clearContentSteps_of hCat hK hF hs hS hS' hfs hcov hl hold hfc hd)

end Steps

end SymPlGH.Paper.Section14Record
