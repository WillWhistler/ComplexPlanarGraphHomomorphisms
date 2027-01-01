module

public import SymPlGH.Paper.Section14RecordMoveM2NextFacesDeadEntry
public import SymPlGH.Paper.Section14RecordMoveShadedFacesCleanForm
public import SymPlGH.Paper.Section14OpenUnmarkedLiftOpen
public import SymPlGH.Paper.Section14RecordMoveM2NextFacesWhite

/-!
# The cleaned state after the contraction at a leg that ends nowhere (Lemma 14.8 with Lemma 14.23)

When the tree of `x` is a leg that ends nowhere and the moved interval has a piece, the cleaning after the contraction
removes one ghost with legs, the strip of the moved interval: its legs are the strip legs reversed, then the old legs of
the interval. The cleaned state reads every entry and every face of the state after the contraction without these
legs, its inner white maps and its outer map are those of the state after the contraction capped at them, and the
entries of the white darts other than `ra` do not read them (`M2Run.dead_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

theorem OState.deco_seg_m2n {E : Type} [Fintype E] [DecidableEq E] (u : OState E) : u.deco.seg = u.seg := rfl

theorem OState.deco_right_m2n {E : Type} [Fintype E] [DecidableEq E] (u : OState E) :
    u.deco.right = ⇑u.S.right := rfl

theorem uinv_iterate_dropGhost {E : Type} [Fintype E] [DecidableEq E] (laws : KitLaws Kt letters decs)
    {ds₀ : List E} : ∀ (n : ℕ) (s : OState E), UInv Kt letters decs PM s → s.pieces = [.face ds₀] →
      UInv Kt letters decs PM ((OState.dropGhost Kt)^[n] s)
  | 0, _, hu, _ => hu
  | n + 1, s, hu, hp => by
    rw [Function.iterate_succ_apply]
    exact uinv_iterate_dropGhost laws n _ (uinv_dropGhost laws hu hp).1
      (by rw [(dropGhost_kept Kt s).2.2.1]; exact hp)

/-- **The cleaned state after the contraction at a leg that ends nowhere**: its entries and readings are those of the
state after the contraction without the legs `gl` of the strip, its inner white maps and its outer map those capped at
`gl` with the word `Y`; the entries of white darts other than `ra` do not read `gl`. -/
theorem M2Run.dead_state (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (laws : KitLaws Kt letters decs) (hI : RunInv K r) (R : M2Run Kt K letters decs PM r nm d st)
    (htx : r.m2Tx d = .equality .nil) (hps : intervalPieces (r.m2Fz d) ≠ [])
    {ds' : List (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart} (hpc : R.next.pieces = [.face ds']) :
    ∃ Y : Word,
      (∀ y p, (R.next.clean₃ Kt).frame.dc.entry y p =
        (R.next.frame.dc.entry y p).filter (ghostKeep (R.ys.reverse ++ r.m2OldLegs nm d))) ∧
      (∀ L, (R.next.clean₃ Kt).frame.dc.reading L =
        (R.next.frame.dc.reading L).filter (ghostKeep (R.ys.reverse ++ r.m2OldLegs nm d))) ∧
      (R.next.clean₃ Kt).whites = R.next.whites.map (fun w => ⟨w.ds, ghostCap Kt.dim Y
        (R.ys.reverse ++ r.m2OldLegs nm d) (itemLegs (R.next.frame.dc.reading w.ds)) w.R⟩) ∧
      (R.next.clean₃ Kt).frame.outerReading = afterMark ((R.next.clean₃ Kt).frame.dc.reading ds') markOne ∧
      (∃ G : List ℕ → ℂ, (∀ ℓ : ℕ → ℕ, (R.next.clean₃ Kt).outerMap
          ((itemLegs (R.next.clean₃ Kt).frame.outerReading).map ℓ) =
          ghostCap Kt.dim Y (R.ys.reverse ++ r.m2OldLegs nm d) (itemLegs (R.next.frame.dc.reading ds')) G
            ((itemLegs ((R.next.clean₃ Kt).frame.dc.reading ds')).map ℓ)) ∧
        ∀ ℓ : ℕ → ℕ, G ((itemLegs (R.next.frame.dc.reading ds')).map ℓ) =
          R.next.outerMap ((itemLegs R.next.frame.outerReading).map ℓ)) ∧
      (∀ y, R.next.C.faceColour y = false →
        (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y ≠ st.S.left⁻¹ (st.S.right R.x₀) →
        ∀ n ∈ itemLegs (R.next.frame.dc.entry y ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ y)),
          n ∉ R.ys.reverse ++ r.m2OldLegs nm d) ∧
      (R.ys.reverse ++ r.m2OldLegs nm d).Nodup ∧ R.ys.reverse.map R.next.ltr = Y ∧
      (r.m2OldLegs nm d).map R.next.ltr = SymPlGH.NativeOwner.WordNode.dualWord Y ∧
      Y = SymPlGH.NativeOwner.WordNode.dualWord (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)) := by
  obtain ⟨k, s, hs, ⟨y₁, ds₁, tl, hv⟩, hKs, hSs, hpcs, hls, hgl, hY, hgo, hKt⟩ := R.dead_clean hu hc htx
  have hiL : intervalLegs (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) = r.m2OldLegs nm d := (R.next_lens hu hI.toCore).1.symm
  rw [hiL] at hgl hgo hv
  set gl := R.ys.reverse ++ r.m2OldLegs nm d with hgldef
  set Y := SymPlGH.NativeOwner.WordNode.dualWord (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)) with hYdef
  have hu' := (R.next_spec hu laws).1
  have hus : UInv Kt letters decs PM s := by rw [hs]; exact uinv_iterate_dropGhost laws k _ hu' hpc
  set v : VRec _ := ⟨y₁, ds₁, m2HeadTree (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)) R.ys.reverse
    (r.m2OldLegs nm d) (.copy .nil) ((st.liftAt R.c).m2X' R.x₀).tree.stripMarks⟩ with hvdef
  have hvv : s.verts = [] ++ v :: tl := hv
  have hg : v.tree.hasGhost = true := by simp [hvdef, m2HeadTree, CTree.hasGhost, CForest.hasGhost, CTree.isGhost]
  have hthe : v.tree.theGhost = .strip (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)) R.ys.reverse
      (r.m2OldLegs nm d) (.copy .nil) := by
    simp [hvdef, m2HeadTree, CTree.theGhost, CForest.theGhost, CTree.isGhost]
  have hgg : v.tree.theGhost.isGhost = true := CTree.theGhost_isGhost hg
  have hglegs : v.tree.theGhost.legs = gl := by rw [hthe]; simp [CTree.legs, CForest.legs, hgldef]
  have hnf := ghost_not_fringe hus hvv hg
  rw [hglegs] at hnf
  have hnd := ghost_legs_nodup hus hvv hg
  rw [hglegs] at hnd
  -- the letters of the ghost
  have hvm : v ∈ s.verts := by rw [hv]; exact List.mem_cons_self
  obtain ⟨hwf, hword, -⟩ := hus.tree_ok v hvm
  have hread := (CTree.nodesRead_iff s.ltr v.tree hwf).mp hword.symm
  obtain ⟨h₁, h₂⟩ := CTree.ghost_letters s.ltr hgg (CTree.nodesRead_theGhost hread)
  rw [hthe] at h₁ h₂
  simp only [CTree.ghostFirst, CTree.ghostSecond, CTree.ghostWord, List.append_nil, List.nil_append] at h₁ h₂
  have hlt : s.ltr = R.next.ltr := hls
  rw [hlt] at h₁ h₂
  -- the fringes do not read the ghost legs
  have hblk' : ∀ n, ((OState.dropGhost Kt)^[n] R.next).blacks = R.next.blacks := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', (dropGhost_kept Kt _).2.1, ih]
  have hblk : s.blacks = R.next.blacks := by rw [hs]; exact hblk' k
  have hfrfree : ∀ e, ∀ n ∈ R.next.deco.fringeLegs e, n ∉ gl := by
    intro e n hn
    by_cases hb : R.next.C.faceColour e = true
    · have he : e ∈ s.blacks.flatten := by rw [hblk]; exact (mem_blacks_iff_m2d hu' e).2 hb
      have hn' : n ∈ s.deco.fringeLegs e := by rw [← hKs.fringeLegs e] at hn; exact hn
      exact hnf e he n hn'
    · have hw : R.next.C.faceColour e = false := by simpa using hb
      rw [R.next_white hD hu hI e hw] at hn
      exact absurd hn List.not_mem_nil
  -- the cleaned state against `s` and the state after the move
  have hC' : ∀ n x, ((OState.dropGhost Kt)^[n] R.next).C.faceColour x = R.next.C.faceColour x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply']
      have e : ∀ u : OState (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart,
          (u.dropGhost Kt).C.faceColour x = u.C.faceColour x := by
        intro u
        by_cases hc : u.verts.any (fun v => v.tree.hasGhost) = true
        · have e : u.dropGhost Kt = u.dropGhost₁ Kt := by unfold OState.dropGhost; rw [if_pos hc]
          rw [e]; rfl
        · cases hge : u.ghostEdge with
          | none =>
            have e : u.dropGhost Kt = u := by unfold OState.dropGhost; rw [if_neg hc, hge]
            rw [e]
          | some e' =>
            have e : u.dropGhost Kt = u.dropFringe₁ Kt e' := by unfold OState.dropGhost; rw [if_neg hc, hge]
            rw [e]; rfl
      rw [e, ih]
  have hCs : ∀ x, s.C.faceColour x = R.next.C.faceColour x := by rw [hs]; exact hC' k
  set s' := s.dropGhost₁ Kt with hs'
  obtain ⟨hSt, -, hpt, -, -, -, -, -⟩ := clean₃_kept Kt R.next
  have hSt' : (R.next.clean₃ Kt).S = s'.S := hSt.trans hSs.symm
  have hseg' : (R.next.clean₃ Kt).seg = fun e => (R.next.seg e).filter (ghostKeep gl) := by
    rw [hKt.seg]
    show (fun e => (s.seg e).filter (ghostKeep s.ghostLegs)) = _
    rw [hKs.seg, hgl]
  have hfl' : ∀ e, (R.next.clean₃ Kt).deco.fringeLegs e = R.next.deco.fringeLegs e := fun e =>
    (hKt.fringeLegs e).trans (hKs.fringeLegs e)
  have hreadS := FacesKept.reading_eq hKs hSs
  have hfrs : ∀ L : List (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart, ∀ w ∈ L,
      ∀ n ∈ s.deco.fringeLegs (s.deco.right w), n ∉ gl := fun L w _ n hn =>
    hfrfree _ n (by rw [← hKs.fringeLegs]; exact hn)
  have hread' : ∀ L, (R.next.clean₃ Kt).frame.dc.reading L =
      (R.next.frame.dc.reading L).filter (ghostKeep gl) := by
    intro L
    rw [FacesKept.reading_eq hKt hSt' L, ← hreadS L]
    show (s.dropGhost₁ Kt).deco.reading L = (s.deco.reading L).filter (ghostKeep gl)
    rw [OState.dropGhost₁_deco, hgl]
    exact s.deco.dropSeg_reading (hfrs L)
  -- the ghost lies in one white corner of `s`
  obtain ⟨e, P, Q, -, heb, hse, hPQ, hother⟩ := uinv_ghost_locate hus hvv hg
  rw [hglegs] at hPQ hother
  -- the dart `ra` after the move and the corner before it
  obtain ⟨yra, hyra⟩ := m2ra_survives ((st.liftAt R.c).m2Norm R.x₀).C R.move₁
  have hys : R.ys ≠ [] := by
    intro h0
    have hlen := (R.next_lens hu hI.toCore).2.2.1
    rw [h0] at hlen
    have hO : r.m2OldLegs nm d = [] := List.eq_nil_of_length_eq_zero hlen.symm
    have hit : intervalItems (r.m2Fz d) ≠ [] := by
      intro h
      apply hps
      apply List.eq_nil_of_length_eq_zero
      have : (intervalPieces (r.m2Fz d)).length = (intervalItems (r.m2Fz d)).length := by
        simp only [intervalPieces, intervalItems, List.length_flatMap, RTree.length_pieces]
      rw [this, h]; rfl
    obtain ⟨it, hit'⟩ := List.exists_mem_of_ne_nil _ hit
    obtain ⟨g, hg', hitg⟩ := List.mem_flatMap.mp hit'
    have hgt : g.2 ∈ r.rtrees := m2Fz_mem_rtrees hg'
    have hb := (RTree.mem_ritems g.2 (hI.treesBelow g.2 hgt) it hitg).2
    have hne := hI.wordsNonempty it.node hb
    have : it.legs r.program nm ∈ (intervalItems (r.m2Fz d)).map (RItem.legs r.program nm) := List.mem_map_of_mem hit'
    have hl0 : readingLegs r.program nm (intervalItems (r.m2Fz d)) = [] := hO
    unfold readingLegs at hl0
    have := List.flatMap_eq_nil_iff.mp hl0 it hit'
    simp [RItem.legs, names, hne] at this
  obtain ⟨n₀, hn₀⟩ := List.exists_mem_of_ne_nil _ (by simpa using hys : R.ys.reverse ≠ [])
  have hcolra : st.C.faceColour (st.S.left⁻¹ (st.S.right R.x₀)) = false := by
    have hbx := R.black
    unfold OState.black at hbx
    have h₀ : st.C.faceColour R.x₀ = false := by
      have := st.C.colour_at_next_vertex R.x₀; rw [hbx] at this
      revert this; cases st.C.faceColour R.x₀ <;> decide
    have hb₁ : st.C.faceColour (st.S.right R.x₀) = true := by rw [st.C.colourAcrossEdge, h₀]; rfl
    have hv₀ := st.C.colour_at_next_vertex (st.S.left⁻¹ (st.S.right R.x₀))
    have e : st.S.left (st.S.left⁻¹ (st.S.right R.x₀)) = st.S.right R.x₀ := by simp
    rw [e, hb₁] at hv₀
    revert hv₀; cases st.C.faceColour (st.S.left⁻¹ (st.S.right R.x₀)) <;> decide
  have hwflag : st.C.faceColour ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag yra) = false := by
    rw [hyra]; exact hcolra
  have hwra : R.next.C.faceColour yra = false :=
    ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).faceColour yra).trans hwflag
  obtain ⟨W, hW, -, -, hLbW⟩ := R.W_face hu hI.toCore
  have heq := (R.x_deg2 hu (by rw [htx]; rfl)).2
  have hmov := R.moved_renamed (M2RotAgree.refl r) hu hI.toCore hI.toCore
  have hyv : (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag yra)).val = r.m2Ra d := by
    rw [hyra]; exact R.ra_enum
  obtain ⟨hlegsra, -⟩ := R.dead_ra_legs hu hI.toCore hD hps htx hmov hW (heq ▸ hLbW) yra hwflag hyv
  have hblackS : ∀ y, R.next.C.faceColour y = false →
      s.black (R.next.S.right ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ y)) = false := by
    intro y hy
    unfold OState.black
    rw [hCs, hSs]
    have : R.next.S.left (R.next.S.right ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ y)) = y := by
      show SymPlGH.Decision.Even.Open.facePerm R.next.S ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ y) = y
      simp
    rw [this]; exact hy
  have hentry_legs : ∀ y p, itemLegs (R.next.frame.dc.entry y p) =
      R.next.deco.fringeLegs (R.next.S.right y) ++ itemLegs (R.next.seg (R.next.S.right p)) := by
    intro y p
    show itemLegs ((R.next.deco.fringeLegs (R.next.deco.right y)).map Sum.inl ++ R.next.deco.seg (R.next.deco.right p)) = _
    rw [SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl]; rfl
  have hcorner : R.next.S.right ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ yra) = e := by
    by_contra hne
    have hn₀gl : n₀ ∈ gl := List.mem_append_left _ hn₀
    have hmem : n₀ ∈ itemLegs (R.next.frame.dc.entry yra ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ yra)) := by
      rw [show R.next.frame.dc.entry yra _ = R.next.deco.entry yra _ from rfl, hlegsra]
      simp [hn₀]
    rw [hentry_legs] at hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hfrfree _ n₀ h hn₀gl
    · have h' : n₀ ∈ itemLegs (s.seg (R.next.S.right ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ yra))) := by
        rw [hKs.seg]; exact h
      exact hother _ (hblackS yra hwra) hne n₀ h' hn₀gl
  have hpcs' : s.pieces = [.face ds'] := hpcs.trans hpc
  have hps' : s'.pieces = [.face ds'] := hpcs'
  refine ⟨Y, ?_, hread', ?_, ?_, ⟨rotMap s.outerMap 0 (legShift (R.next.frame.dc.reading ds')
    ((R.next.frame.dc.reading ds').idxOf (Sum.inr markOne) + 1)), ?_, ?_⟩, ?_, hnd, h₁, h₂, rfl⟩
  · intro y p
    show (R.next.clean₃ Kt).deco.entry y p = (R.next.deco.entry y p).filter (ghostKeep gl)
    have hr : (R.next.clean₃ Kt).deco.right = R.next.deco.right := by
      rw [OState.deco_right_m2n, OState.deco_right_m2n, hSt]
    have hsg : ∀ z, (R.next.clean₃ Kt).deco.seg z = (R.next.deco.seg z).filter (ghostKeep gl) := fun z => by
      rw [OState.deco_seg_m2n, OState.deco_seg_m2n, hseg']
    unfold Deco.entry
    rw [List.filter_append, ghostKeep_map_inl (fun n hn => hfrfree _ n hn), hr, hfl', hsg]
  · rw [hKt.whites]
    show s.whites.map (fun w => (⟨w.ds, ghostCap Kt.dim s.ghostY s.ghostLegs (itemLegs (s.deco.reading w.ds)) w.R⟩ :
      WRec _)) = _
    rw [hKs.whites, hgl, hY]
    refine List.map_congr_left fun w _ => ?_
    rw [show s.deco.reading w.ds = s.frame.dc.reading w.ds from rfl, hreadS]
  · rw [hKt.outerReading, OState.outerReading_face hps', FacesKept.reading_eq hKt hSt' ds']
    rfl
  · intro ℓ
    rw [hKt.outerReading, hKt.outerMap ℓ]
    show s.ghostOuter Kt _ = _
    unfold OState.ghostOuter
    rw [hpcs']
    dsimp only
    rw [OState.outerReading_face hps']
    have hdr : s'.deco.reading ds' = (s.deco.reading ds').filter (ghostKeep s.ghostLegs) := by
      rw [OState.dropGhost₁_deco]; exact s.deco.dropSeg_reading (by rw [hgl]; exact hfrs ds')
    rw [hdr]
    unfold afterMark
    rw [itemLegs_rotate, rotMap_apply _ _ (legShift_le _ _) ℓ, List.rotate_zero, hgl, hY,
      show s.deco.reading ds' = s.frame.dc.reading ds' from rfl, hreadS ds', ← hread' ds']
  · intro ℓ
    have e0 := rotMap_apply s.outerMap (legShift (R.next.frame.dc.reading ds')
      ((R.next.frame.dc.reading ds').idxOf (Sum.inr markOne) + 1)) (Nat.zero_le _) ℓ
      (N := itemLegs (R.next.frame.dc.reading ds'))
    rw [List.rotate_zero] at e0
    rw [e0, ← itemLegs_rotate]
    have ho : R.next.frame.outerReading = afterMark (R.next.frame.dc.reading ds') markOne :=
      OState.outerReading_face hpc
    rw [show (R.next.frame.dc.reading ds').rotate ((R.next.frame.dc.reading ds').idxOf (Sum.inr markOne) + 1) =
      R.next.frame.outerReading by rw [ho]; rfl]
    exact hKs.outerMap ℓ
  · intro y hy hflag n hn hngl
    rw [hentry_legs] at hn
    rcases List.mem_append.mp hn with h | h
    · exact hfrfree _ n h hngl
    · have h' : n ∈ itemLegs (s.seg (R.next.S.right ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ y))) := by
        rw [hKs.seg]; exact h
      refine hother _ (hblackS y hy) (fun he => hflag ?_) n h' hngl
      rw [← hcorner] at he
      have := R.next.S.right.injective he
      have hyy : y = yra := (SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹.injective this
      rw [hyy, hyra]; rfl

end SymPlGH.Paper.Section14Record
