module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesMatchRuns
public import SymPlGH.Paper.Section14RecordMoveShadedCornersRun
public import SymPlGH.Paper.Section14RecordMoveShadedFacesReadingLetters
public import SymPlGH.Paper.Section14RecordMoveShadedFacesPreValue

/-!
# The legs, letters and value of the merged reading before the normal forms, by the corners (proof of Lemma 14.23)

Whichever face across the black bigon is the outer face, the parts of the two faces across it in the merged reading
before the normal forms read the legs of the state (`SbCorners.W_blocks`), the merged reading reads the legs of the
merged face of the state (`SbCorners.reading₀_legs`) and, item by item, the letters of its strings
(`SbCorners.reading₀_letters`), and the merged content before the closings is the product of the contents of the two
faces across the bigon and the joins of the fresh legs (`SbCorners.pre_value`). The inputs are the corners of the
bigon (`SbCorners`) and the legs of the two faces across it in the state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The legs of a reading after the lift -/

section Lift

variable {D : Type} [DecidableEq D]

theorem itemLegs_chain_withSeg_sb (dc : Deco D) (c : D) (X : List SymPlGH.Decision.Even.Open.Item) (hX : itemLegs X = itemLegs (dc.seg c)) :
    ∀ (prev : D) (L : List D), itemLegs ((dc.withSeg c X).chain prev L) = itemLegs (dc.chain prev L)
  | _, [] => rfl
  | prev, w :: ws => by
    simp only [Deco.chain, Decision.Even.Open.itemLegs_append, itemLegs_chain_withSeg_sb dc c X hX w ws]
    congr 1
    simp only [Deco.entry, Decision.Even.Open.itemLegs_append]
    congr 1
    show itemLegs (Function.update dc.seg c X (dc.right prev)) = itemLegs (dc.seg (dc.right prev))
    by_cases h : dc.right prev = c
    · rw [h, Function.update_self, hX]
    · rw [Function.update_of_ne h]

theorem itemLegs_reading_withSeg (dc : Deco D) (c : D) (X : List SymPlGH.Decision.Even.Open.Item) (hX : itemLegs X = itemLegs (dc.seg c))
    (L : List D) : itemLegs ((dc.withSeg c X).reading L) = itemLegs (dc.reading L) := by
  unfold Deco.reading
  cases L.getLast? with
  | none => rfl
  | some g => exact itemLegs_chain_withSeg_sb dc c X hX g L

variable [Fintype D]

/-- **The lift keeps the legs of every reading.** -/
theorem itemLegs_liftAt_reading (st : OState D) (c : D) (L : List D) :
    itemLegs ((st.liftAt c).deco.reading L) = itemLegs (st.deco.reading L) := by
  rw [OState.liftAt_deco]
  refine itemLegs_reading_withSeg _ _ _ ?_ L
  simp [itemLegs, List.filterMap_cons]
  rfl

/-- **The lift keeps the legs of every corner.** -/
theorem itemLegs_liftSeg_sb (st : OState D) (c x : D) : itemLegs ((st.liftAt c).seg x) = itemLegs (st.seg x) := by
  show itemLegs (st.liftSeg c x) = _
  unfold OState.liftSeg
  by_cases h : x = c
  · subst h; rw [Function.update_self]; simp [itemLegs, List.filterMap_cons]
  · rw [Function.update_of_ne h]

end Lift

/-! ## The parts of the faces across the bigon -/

section Blocks

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {c : D} {d : ℕ} {e₀ : D} {pl : BBPlan D}

/-- **The parts of the faces across the bigon in the merged reading**, by the corners: the rest of the entry of
`Q_y` after the stretch of `I`, the run of the first face and the entry of `w₁` read the legs `A₁` of the state; the
run of the second face and the entry of `w₂` read `A₂`; the rest of the entry of `P_x` after the stretch of `J` reads
the old corner of `x` in `W₂`. -/
theorem SbCorners.W_blocks (C : SbCorners K r nm e st c e₀ pl) (hd : DenotesE Kt K r nm e st)
    (hI : RunInv K r) (hs : StageInv K letters r) (he₀ : (e e₀).val = r.graph.sbE₁ d)
    (hr₁ : itemLegs (st.deco.reading (pl.w₁ :: pl.L₁ ++ [((st.liftAt c).bbNorm e₀).bbRe₁ pl])) =
      intervalLegs (((st.liftAt c).bbNorm e₀).bbI pl) ++ ((st.liftAt c).bbNorm e₀).bbA₁ pl)
    (hr₂ : itemLegs (st.deco.reading (pl.w₂ :: pl.L₂ ++ [((st.liftAt c).bbNorm e₀).bbRe₂ pl])) =
      intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) ++
        itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl)) ++
        ((st.liftAt c).bbNorm e₀).bbA₂ pl) :
    readingLegs r.program nm (((r.sbG₁ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).I).length) ++
        readingLegs r.program nm (((r.sbG₁ d).2.1.drop 1).dropLast.reverse.flatten) ++
        readingLegs r.program nm ((r.sbG₁ d).2.1.headD []) = ((st.liftAt c).bbNorm e₀).bbA₁ pl ∧
      readingLegs r.program nm (((r.sbG₂ d).2.1.drop 1).dropLast.reverse.flatten) ++
        readingLegs r.program nm ((r.sbG₂ d).2.1.headD []) = ((st.liftAt c).bbNorm e₀).bbA₂ pl ∧
      readingLegs r.program nm (((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length) =
        itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl)) := by
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  have he := C.he
  have hinv : ∀ x, st.S.right (st.S.right x) = x := st.C.pairInvolutive
  obtain ⟨W₁, ⟨j₁, hW₁⟩, ⟨f₁, hf₁, R₁, rd₁, hm₁⟩, -, -⟩ := C.face₁
  obtain ⟨W₂, ⟨j₂, hW₂⟩, ⟨f₂, hf₂, R₂, rd₂, hm₂⟩, -, hcyc₂⟩ := C.face₂
  have hx₁ : S₀.bbRe₁ pl = st.S.right e₀ := by show S₀.S.right pl.e₁ = _; rw [he]; rfl
  have hx₂ : S₀.bbRe₂ pl = st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀) := by
    show S₀.S.right (SymPlGH.Decision.Even.Open.facePerm S₀.S pl.e₁) = _; rw [he]; rfl
  have hRx : ∀ z, (e (st.S.right z)).val = r.graph.R (e z).val := fun z => hd.2.1.2.1 z
  have hFx : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z).val :=
    sb_enum_face hd.2.1.1 hd.2.1.2.1
  have hQ : (e (S₀.bbRe₁ pl)).val = r.graph.sbQ d := by rw [hx₁, hRx, he₀]; rfl
  have hP : (e (S₀.bbRe₂ pl)).val = r.graph.sbP d := by rw [hx₂, hRx, hFx, he₀]; rfl
  have hl₁ : (pl.w₁ :: pl.L₁ ++ [S₀.bbRe₁ pl]).getLast? = some (S₀.bbRe₁ pl) := by
    simpa using List.getLast?_concat (l := pl.w₁ :: pl.L₁) (a := S₀.bbRe₁ pl)
  have hl₂ : (pl.w₂ :: pl.L₂ ++ [S₀.bbRe₂ pl]).getLast? = some (S₀.bbRe₂ pl) := by
    simpa using List.getLast?_concat (l := pl.w₂ :: pl.L₂) (a := S₀.bbRe₂ pl)
  obtain ⟨hF₁, -⟩ := fm_endAt hd hI hf₁ hm₁ ⟨j₁, hW₁⟩ hl₁
  obtain ⟨hF₂, -⟩ := fm_endAt hd hI hf₂ hm₂ ⟨j₂, hW₂⟩ hl₂
  rw [hQ] at hF₁
  rw [hP] at hF₂
  have hG₁ : r.sbG₁ d = endAt r.program f₁ (e (S₀.bbRe₁ pl)).val := by
    rw [hQ]; show endAt r.program (r.sbF₁ d) _ = _; rw [show r.sbF₁ d = f₁ from hF₁]
  have hG₂ : r.sbG₂ d = endAt r.program f₂ (e (S₀.bbRe₂ pl)).val := by
    rw [hP]; show endAt r.program (r.sbF₂ d) _ = _; rw [show r.sbF₂ d = f₂ from hF₂]
  have hI' : r.stretchItems (e (st.S.right (S₀.bbRe₁ pl))).val = stretchItemsOf (r.sbParts d).I := by
    rw [hx₁, hinv, he₀]; rfl
  have hJ' : r.stretchItems (e (st.S.right (S₀.bbRe₂ pl))).val = stretchItemsOf (r.sbParts d).J := by
    rw [hx₂, hinv, hFx, he₀]; rfl
  have hfI : readingLegs r.program nm (stretchItemsOf (r.sbParts d).I) = intervalLegs (S₀.bbI pl) := by
    rw [← hI', ← fringe_legs hd hs, hx₁, hinv, ← he]; rfl
  have hfJ : readingLegs r.program nm (stretchItemsOf (r.sbParts d).J) = intervalLegs (S₀.bbJ pl) := by
    rw [← hJ', ← fringe_legs hd hs, hx₂, hinv, ← he]; rfl
  have b₁ := fm_block hd hI hf₁ hm₁ ⟨j₁, hW₁⟩ hl₁ (by simp)
  rw [hI', ← hG₁, hr₁, hfI, List.append_assoc, List.append_assoc] at b₁
  have b₂ := fm_block hd hI hf₂ hm₂ ⟨j₂, hW₂⟩ hl₂ (by simp)
  rw [hJ', ← hG₂, hr₂, hfJ, List.append_assoc, List.append_assoc] at b₂
  have hlast := fm_last hd hI hf₂ hm₂ (A := pl.w₂ :: pl.L₂) (x := S₀.bbRe₂ pl) ⟨j₂, hW₂⟩ (List.cons_ne_nil _ _)
    (by exact hcyc₂.run_last)
  rw [← hG₂] at hlast
  have hxw₂ : S₀.bbRe₂ pl ∈ W₂ := List.mem_rotate.mp (hW₂ ▸ List.mem_append_right _ (List.mem_singleton_self _))
  have hpre₂ : stretchItemsOf (r.sbParts d).J <+: (r.sbG₂ d).2.1.getLastD [] := by
    rw [← hJ', hG₂]
    exact fm_last_prefix hd hI hf₂ hm₂ hxw₂
  obtain ⟨rest₂, hrest₂⟩ := hpre₂
  have hc₂ : st.S.left⁻¹ (S₀.bbRe₂ pl) = S₀.bbH₂ pl := rfl
  have hseg : itemLegs (st.seg (S₀.bbH₂ pl)) = itemLegs (S₀.seg (S₀.bbH₂ pl)) :=
    (itemLegs_liftSeg_sb st c _).symm
  have hfr : st.deco.fringeLegs (st.S.right (S₀.bbRe₂ pl)) = intervalLegs (S₀.bbJ pl) := by
    rw [hx₂, hinv, ← he]; rfl
  rw [← hrest₂, readingLegs_append, hfJ, hc₂, hseg, hfr] at hlast
  have hrest : readingLegs r.program nm rest₂ = itemLegs (S₀.seg (S₀.bbH₂ pl)) := List.append_cancel_left hlast
  have hdrop : ((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length = rest₂ := by
    rw [← hrest₂, List.drop_left]
  refine ⟨by simpa [List.append_assoc] using List.append_cancel_left b₁, ?_, by rw [hdrop, hrest]⟩
  rw [hdrop, hrest, List.append_assoc] at b₂
  exact List.append_cancel_left (List.append_cancel_left b₂)

end Blocks

section Letters

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {c : D} {d : ℕ} {e₀ : D} {pl : BBPlan D}

/-- **The items of the merged reading before the normal forms read their strings**, by the corners. -/
theorem SbCorners.reading₀_letters (C : SbCorners K r nm e st c e₀ pl) (hd : DenotesE Kt K r nm e st)
    (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (hs : StageInv K letters r)
    (he₀ : (e e₀).val = r.graph.sbE₁ d)
    (hr₁ : itemLegs (st.deco.reading (pl.w₁ :: pl.L₁ ++ [((st.liftAt c).bbNorm e₀).bbRe₁ pl])) =
      intervalLegs (((st.liftAt c).bbNorm e₀).bbI pl) ++ ((st.liftAt c).bbNorm e₀).bbA₁ pl)
    (hr₂ : itemLegs (st.deco.reading (pl.w₂ :: pl.L₂ ++ [((st.liftAt c).bbNorm e₀).bbRe₂ pl])) =
      intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) ++
        itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl)) ++
        ((st.liftAt c).bbNorm e₀).bbA₂ pl)
    (hFr : ∀ x, ∀ F ∈ ((st.liftAt c).bbNorm e₀).fringes x, F.2.legs.map st.ltr = F.2.word (Kt.strand F.1))
    (fresh : BBFresh Kt ((st.liftAt c).bbNorm e₀) pl)
    (H : SBGraftIn Kt r d nm pl.zpx pl.zpy pl.zLx pl.zLy (((st.liftAt c).bbNorm e₀).bbJ pl)
      (((st.liftAt c).bbNorm e₀).bbI pl))
    (hnd : (((st.liftAt c).bbNorm e₀).bbA₂ pl ++ intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) ++ pl.zpy ++
      pl.zLy.reverse ++ ((st.liftAt c).bbNorm e₀).bbA₁ pl ++ intervalLegs (((st.liftAt c).bbNorm e₀).bbI pl) ++
      pl.zLx ++ pl.zpx.reverse ++ itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl))).Nodup)
    (hf₁ : r.sbF₁ d ∈ r.faces) (hf₂ : r.sbF₂ d ∈ r.faces) :
    ∀ it ∈ r.sbReading₀ d,
      (it.legs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy)).map st.ltr = r.sbV d it := by
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  -- the letters of the hanging trees
  have hFr : ∀ F ∈ S₀.bbJ pl ++ S₀.bbI pl, F.2.legs.map st.ltr = F.2.word (Kt.strand F.1) := by
    intro F hF
    rcases List.mem_append.mp hF with h | h
    · exact hFr _ F h
    · exact hFr _ F h
  have hTr := FrMatch.letters H.fr hFr
  have hpy : pl.zpy.map st.ltr = fringeWord ((S₀.bbI pl).map (toFringe Kt)) := fresh.letters_py
  have hpx : pl.zpx.map st.ltr = (fringeWord ((S₀.bbI pl).map (toFringe Kt))).map flipLetter := fresh.letters_px
  have hLx : pl.zLx.map st.ltr = lWord ((S₀.bbJ pl ++ S₀.bbI pl).map (toFringe Kt)) := fresh.letters_Lx
  have hLy : pl.zLy.map st.ltr = (lWord ((S₀.bbJ pl ++ S₀.bbI pl).map (toFringe Kt))).map flipLetter :=
    fresh.letters_Ly
  have hread : (intervalLegs (S₀.bbI pl)).map st.ltr = fringeWord ((S₀.bbI pl).map (toFringe Kt)) := by
    rw [fringeWord_map_toFringe]
    unfold intervalLegs
    rw [List.map_flatMap]
    exact List.flatMap_congr fun F hF => hFr F (List.mem_append_right _ hF)
  have hSI : (stretchLegs r.program nm (r.sbParts d).I).map st.ltr = pl.zpy.map st.ltr := by
    rw [hpy, ← H.frI.legs, hread]
  have hSL : (stretchLegs r.program nm (leftTrees ((r.sbParts d).J ++ (r.sbParts d).I))).map st.ltr =
      pl.zLx.map st.ltr := by
    rw [hLx, lWord_map_toFringe, ← H.fr.lLegs]
    unfold lLegs intervalLegs
    rw [List.map_flatMap]
    refine List.flatMap_congr fun F hF => ?_
    obtain ⟨hm, hsF⟩ := List.mem_filter.mp hF
    have h1 : F.1 = false := by simpa using hsF
    rw [hFr F hm, h1]
  have hσ := sbσ_letters r d nm pl.zpy pl.zLx st.ltr hSL hSI
  have hold := Denotes.rtrees_letters hd.denotes hu hI
  have hang : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ it ∈ f.2.ritems,
      (it.legs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy)).map st.ltr = r.sbV d it :=
    fun f hf it hit => sb_hang_letters hI d nm pl.zpx pl.zpy pl.zLx pl.zLy st.ltr hold hσ hf hit
  obtain ⟨more, hmore⟩ := Record.sb_program_grow_sLL hI d
  -- the graft at `P_x`
  have hxg : ∀ it ∈ (r.sbParts d).xg.ritems,
      (it.legs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy)).map st.ltr = r.sbV d it := by
    intro it hit
    rw [sbParts_xg] at hit
    rcases xgR_ritems_cases _ _ _ it hit with ⟨q, hq, hit'⟩ | ⟨f, hf, h⟩
    · have hIne : (r.sbParts d).I ≠ [] := fun h0 => by
        rw [(sbI_node r d H.backward H.hang).1 h0] at hq; cases hq
      obtain ⟨P, hP, hw⟩ := (sbI_node r d H.backward H.hang).2 hIne
      rw [hP] at hq
      have hPq := Option.some.inj hq
      subst hPq
      obtain ⟨-, -, hPb⟩ := Record.sb_sI_spec hI d
      obtain ⟨-, -, ⟨m₃, e₃⟩, -⟩ := Record.sb_sLL_spec hI d
      have hPl : P < (r.sbParts d).sLL.2.length := by
        rw [e₃, List.length_append]; have := hPb P hP; omega
      have hWI : fringeWord ((S₀.bbI pl).map (toFringe Kt)) =
          itemsString r.program (stretchContour (r.sbParts d).I) :=
        H.frI.fringeWord fun f hf => H.readout f (List.mem_append_right _ hf)
      have hlenI := length_fringeWord_wf Kt (S₀.bbI pl) fun f hf => H.wf f (List.mem_append_right _ hf)
      have hW : (r.sb d).program.word P = fringeWord ((S₀.bbI pl).map (toFringe Kt)) := by
        rw [hmore, WordProgram.word_append _ _ hPl, hw, hWI]
      have hN : sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy (2 * r.sbKeyBound) =
          sbNaming₀ r d nm pl.zpx pl.zpy pl.zLx pl.zLy (2 * r.sbKeyBound) :=
        Record.sbNaming_low hI d nm _ _ _ _ (by omega)
      have hinv := Record.sbInv_of_ge r (le_refl (2 * r.sbKeyBound))
      rcases hit' with rfl | rfl
      · show (names (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy) (2 * r.sbKeyBound) nearSide 0
            ((r.sb d).program.word P).length).map st.ltr =
          itemWordBy (r.sb d).program r.sbInv ⟨2 * r.sbKeyBound, some false, P⟩
        rw [names_key_congr hN, hW, names_of_getD _ _ _ _ _ hlenI.symm fun i => by
          rw [sbNaming₀_x_near, H.frI.legs], hread]
        simp only [itemWordBy, hinv, crossWord, if_true, hW, dualWord_dualWord_sb]
      · show (names (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy) (2 * r.sbKeyBound) farSide 0
            ((r.sb d).program.word P).length).map st.ltr =
          itemWordBy (r.sb d).program r.sbInv ⟨2 * r.sbKeyBound, some true, P⟩
        rw [names_key_congr hN, hW, names_of_getD _ _ _ _ _ (by rw [List.length_reverse, H.lzpx, hlenI])
          fun i => sbNaming₀_x_far r d nm _ _ _ _ i, List.map_reverse, hpx]
        simp only [itemWordBy, hinv, crossWord, if_true, hW, dualWord_eq_map_flip]
    · exact hang f hf it h
  -- the graft at `Q_y`
  have hyg : ∀ it ∈ (r.sbParts d).yg.ritems,
      (it.legs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy)).map st.ltr = r.sbV d it := by
    intro it hit
    obtain ⟨hk, hn⟩ := (Record.sb_yg_fine hI d).ritems it hit
    rw [sbParts_yg] at hit
    obtain ⟨more₀, e₀'⟩ := sbProgram_grow₀ r d H.backward H.hang
    have hT : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I,
        f.2.toCTree (r.sbParts d).sLL.2 nm = f.2.toCTree r.program nm := fun f hf => by
      rw [e₀']; exact sb_toCTree_grow r H.backward more₀ nm f.2 (H.hang.below f hf)
    have hSLc : ∀ fs : List (Bool × RTree), (∀ f ∈ fs, f ∈ (r.sbParts d).J ++ (r.sbParts d).I) →
        (fs.flatMap fun f => (f.2.toCTree (r.sbParts d).sLL.2 nm).legs) = stretchLegs r.program nm fs := by
      intro fs hfs
      unfold stretchLegs
      exact List.flatMap_congr fun f hf => by rw [hT f (hfs f hf)]
    obtain ⟨hlenL, -⟩ := sbLeft_nodes r d H.backward H.hang
    have hz : (stretchLegs r.program nm (r.sbParts d).J ++ pl.zpy).map st.ltr =
        (((r.sbParts d).J ++ (r.sbParts d).I).flatMap fun f => (f.2.toCTree (r.sbParts d).sLL.2 nm).legs).map
          st.ltr := by
      rw [hSLc _ fun f hf => hf, stretchLegs_append, List.map_append, List.map_append, hSI]
    have hL : pl.zLy.map st.ltr = (((((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).flatMap
        fun f => (f.2.toCTree (r.sbParts d).sLL.2 nm).legs).map st.ltr).map flipLetter := by
      rw [hLy, ← hLx, ← hSL, hSLc _ fun f hf => (List.mem_filter.mp hf).1]
      rfl
    have hlen : (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length ≤
        ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i).length := by
      rw [List.length_map, List.length_range, hlenL]
      exact le_refl _
    rcases ygR_new_letters Kt (r.sbParts d).sLL.2 nm (sbNaming₀ r d nm pl.zpx pl.zpy pl.zLx pl.zLy) st.ltr _ _ _ _ _
        H.ygOK hlen (fun f hf => by rw [hT f hf]; exact hTr f hf) hz hL it hit with ⟨f, hf, h⟩ | ⟨hkey, h⟩
    · exact hang f hf it h
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp hkey
      obtain ⟨-, -, -, ⟨m₄, e₄⟩⟩ := Record.sb_sLL_spec hI d
      have hnl : it.node < (r.sbParts d).sLL.2.length := by rw [e₄, List.length_append]; omega
      have hw : (r.sb d).program.word it.node = (r.sbParts d).sLL.2.word it.node := by
        rw [hmore]; exact WordProgram.word_append _ _ hnl
      rw [RItem.legs_congr (ws := (r.sbParts d).sLL.2) (nm := sbNaming₀ r d nm pl.zpx pl.zpy pl.zLx pl.zLy) it
        (Record.sbNaming_low hI d nm _ _ _ _ hk) hw, h]
      exact (itemWordBy_congr it hw (Record.sbInv_of_ge r (by omega))).symm
  -- the old items
  obtain ⟨b₁, b₂, b₃⟩ := C.W_blocks hd hI hs he₀ hr₁ hr₂
  have hJI : stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) =
      intervalLegs (S₀.bbJ pl) ++ intervalLegs (S₀.bbI pl) := by
    rw [stretchLegs_append, ← H.frJ.legs, ← H.frI.legs]
  have avoid : ∀ n, n ∈ S₀.bbA₂ pl ++ S₀.bbA₁ pl ++ itemLegs (S₀.seg (S₀.bbH₂ pl)) →
      n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) := by
    intro n hn hm
    rw [hJI] at hm
    have hc := List.nodup_iff_count_le_one.mp hnd n
    simp only [List.count_append] at hc
    simp only [List.mem_append] at hn hm
    have pos : ∀ {l : List ℕ}, n ∈ l → 0 < l.count n := fun h => List.count_pos_iff.mpr h
    rcases hn with (h | h) | h <;> rcases hm with h' | h' <;> have := pos h <;> have := pos h' <;> omega
  have hG₁ : ∀ it ∈ (r.sbG₁ d).2.1.flatten, it ∈ r.allItems := fun it h => mem_allItems_of_endAt hf₁ _ _ h
  have hG₂ : ∀ it ∈ (r.sbG₂ d).2.1.flatten, it ∈ r.allItems := fun it h => mem_allItems_of_endAt hf₂ _ _ h
  have old : ∀ l : List RItem, (∀ it ∈ l, it ∈ r.allItems) →
      (∀ n ∈ readingLegs r.program nm l, n ∈ S₀.bbA₂ pl ++ S₀.bbA₁ pl ++ itemLegs (S₀.seg (S₀.bbH₂ pl))) →
      ∀ it ∈ l, ((r.sbRR d it).legs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy)).map st.ltr =
        r.sbV d (r.sbRR d it) := by
    intro l hl hσ' it hit
    have h1 := sb_old_legs hI d nm pl.zpx pl.zpy pl.zLx pl.zLy [it] (by simpa using hl it hit) fun n hn => by
      refine avoid n (hσ' n ?_)
      simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hn
      exact List.mem_flatMap.mpr ⟨it, hit, hn⟩
    simp only [readingLegs, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at h1
    rw [h1, Denotes.allItems_letters hd.denotes hu hI it (hl it hit), sbV_rr hI d (hl it hit)]
  -- the items of the grafts are not re-keyed
  have hrrx : ∀ it ∈ (r.sbParts d).xg.ritems, r.sbRR d it = it := by
    intro it hit
    rcases xgR_items_key _ _ _ it hit with h | ⟨f, hf, hk⟩
    · exact Record.sbRR_of_ge hI d (by rw [h]; omega)
    · exact Record.sbRR_hang hI d hf hk
  have hrry : ∀ it ∈ (r.sbParts d).yg.ritems, r.sbRR d it = it := by
    intro it hit
    obtain ⟨hlenL, -⟩ := sbLeft_nodes r d H.backward H.hang
    have hlen : (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length ≤
        ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i).length := by
      rw [List.length_map, List.length_range, hlenL]
      exact le_refl _
    rcases ygR_items_key' _ _ _ hlen it hit with h | ⟨f, hf, hk⟩
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp h
      exact Record.sbRR_of_ge hI d (by omega)
    · exact Record.sbRR_hang hI d hf hk
  -- the reading by its parts
  have hR : r.sbReading₀ d = ((((r.sbG₂ d).2.1.drop 1).dropLast.reverse.flatten) ++ ((r.sbG₂ d).2.1.headD []) ++
      (r.sbParts d).yg.ritems ++ (((r.sbG₁ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).I).length) ++
      (((r.sbG₁ d).2.1.drop 1).dropLast.reverse.flatten) ++ ((r.sbG₁ d).2.1.headD []) ++
      (r.sbParts d).xg.ritems ++
      (((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length)).map (r.sbRR d) := by
    rw [sbReading₀_eq]
    simp only [Record.sbE₁', Record.sbE₂', List.map_append, List.map_flatten, List.map_reverse, List.append_assoc]
  intro it hit
  rw [hR] at hit
  obtain ⟨it₀, h0, rfl⟩ := List.mem_map.mp hit
  simp only [List.mem_append] at h0
  rcases h0 with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact old _ (fun it h => hG₂ it (mem_flatten_of_drop_dropLast h)) (fun n hn => by
      have : n ∈ S₀.bbA₂ pl := by rw [← b₂]; exact List.mem_append_left _ hn
      simp [this]) it₀ h
  · exact old _ (fun it h => hG₂ it (mem_flatten_of_headD h)) (fun n hn => by
      have : n ∈ S₀.bbA₂ pl := by rw [← b₂]; exact List.mem_append_right _ hn
      simp [this]) it₀ h
  · rw [hrry it₀ h]; exact hyg it₀ h
  · exact old _ (fun it h => hG₁ it (mem_flatten_of_getLastD (List.mem_of_mem_drop h))) (fun n hn => by
      have : n ∈ S₀.bbA₁ pl := by rw [← b₁]; exact List.mem_append_left _ (List.mem_append_left _ hn)
      simp [this]) it₀ h
  · exact old _ (fun it h => hG₁ it (mem_flatten_of_drop_dropLast h)) (fun n hn => by
      have : n ∈ S₀.bbA₁ pl := by rw [← b₁]; exact List.mem_append_left _ (List.mem_append_right _ hn)
      simp [this]) it₀ h
  · exact old _ (fun it h => hG₁ it (mem_flatten_of_headD h)) (fun n hn => by
      have : n ∈ S₀.bbA₁ pl := by rw [← b₁]; exact List.mem_append_right _ hn
      simp [this]) it₀ h
  · rw [hrrx it₀ h]; exact hxg it₀ h
  · exact old _ (fun it h => hG₂ it (mem_flatten_of_getLastD (List.mem_of_mem_drop h))) (fun n hn => by
      have : n ∈ itemLegs (S₀.seg (S₀.bbH₂ pl)) := by rw [← b₃]; exact hn
      simp [this]) it₀ h

/-- **The legs of the merged reading before the normal forms**, by the corners. -/
theorem SbCorners.reading₀_legs (C : SbCorners K r nm e st c e₀ pl) (hd : DenotesE Kt K r nm e st)
    (hI : RunInv K r) (hs : StageInv K letters r) (he₀ : (e e₀).val = r.graph.sbE₁ d)
    (hr₁ : itemLegs (st.deco.reading (pl.w₁ :: pl.L₁ ++ [((st.liftAt c).bbNorm e₀).bbRe₁ pl])) =
      intervalLegs (((st.liftAt c).bbNorm e₀).bbI pl) ++ ((st.liftAt c).bbNorm e₀).bbA₁ pl)
    (hr₂ : itemLegs (st.deco.reading (pl.w₂ :: pl.L₂ ++ [((st.liftAt c).bbNorm e₀).bbRe₂ pl])) =
      intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) ++
        itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl)) ++
        ((st.liftAt c).bbNorm e₀).bbA₂ pl)
    (fresh : BBFresh Kt ((st.liftAt c).bbNorm e₀) pl)
    (hyg : (((st.liftAt c).bbNorm e₀).bbYg pl Kt).legs =
      intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) ++ pl.zpy ++ pl.zLy.reverse)
    (H : SBGraftIn Kt r d nm pl.zpx pl.zpy pl.zLx pl.zLy (((st.liftAt c).bbNorm e₀).bbJ pl)
      (((st.liftAt c).bbNorm e₀).bbI pl))
    (hf₁ : r.sbF₁ d ∈ r.faces) (hf₂ : r.sbF₂ d ∈ r.faces)
    (hnd : (((st.liftAt c).bbNorm e₀).bbA₂ pl ++ intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) ++ pl.zpy ++
      pl.zLy.reverse ++ ((st.liftAt c).bbNorm e₀).bbA₁ pl ++ intervalLegs (((st.liftAt c).bbNorm e₀).bbI pl) ++
      pl.zLx ++ pl.zpx.reverse ++ itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl))).Nodup) :
    readingLegs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy) (r.sbReading₀ d) =
      ((st.liftAt c).bbNorm e₀).bbA₂ pl ++ intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) ++ pl.zpy ++
        pl.zLy.reverse ++ ((st.liftAt c).bbNorm e₀).bbA₁ pl ++ intervalLegs (((st.liftAt c).bbNorm e₀).bbI pl) ++
        pl.zLx ++ pl.zpx.reverse ++ itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl)) := by
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  obtain ⟨b₁, b₂, b₃⟩ := C.W_blocks hd hI hs he₀ hr₁ hr₂
  have hJI : stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) =
      intervalLegs (S₀.bbJ pl) ++ intervalLegs (S₀.bbI pl) := by
    rw [stretchLegs_append, ← H.frJ.legs, ← H.frI.legs]
  -- the old legs avoid the legs of the hanging trees
  have avoid : ∀ n, n ∈ S₀.bbA₂ pl ++ S₀.bbA₁ pl ++ itemLegs (S₀.seg (S₀.bbH₂ pl)) →
      n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) := by
    intro n hn hm
    rw [hJI] at hm
    have hc := List.nodup_iff_count_le_one.mp hnd n
    simp only [List.count_append] at hc
    simp only [List.mem_append] at hn hm
    have pos : ∀ {l : List ℕ}, n ∈ l → 0 < l.count n := fun h => List.count_pos_iff.mpr h
    rcases hn with (h | h) | h <;> rcases hm with h' | h' <;> have := pos h <;> have := pos h' <;> omega
  have hG₁ : ∀ it ∈ (r.sbG₁ d).2.1.flatten, it ∈ r.allItems := fun it h => mem_allItems_of_endAt hf₁ _ _ h
  have hG₂ : ∀ it ∈ (r.sbG₂ d).2.1.flatten, it ∈ r.allItems := fun it h => mem_allItems_of_endAt hf₂ _ _ h
  have old : ∀ l : List RItem, (∀ it ∈ l, it ∈ r.allItems) →
      (∀ n ∈ readingLegs r.program nm l, n ∈ S₀.bbA₂ pl ++ S₀.bbA₁ pl ++ itemLegs (S₀.seg (S₀.bbH₂ pl))) →
      readingLegs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy) (l.map (r.sbRR d)) =
        readingLegs r.program nm l := fun l hl hσ =>
    sb_old_legs hI d nm pl.zpx pl.zpy pl.zLx pl.zLy l hl fun n hn => avoid n (hσ n hn)
  rw [sbReading₀_legs_parts,
    old _ (fun it h => hG₂ it (mem_flatten_of_drop_dropLast h)) (fun n hn => by
      have : n ∈ S₀.bbA₂ pl := by rw [← b₂]; exact List.mem_append_left _ hn
      simp [this]),
    old _ (fun it h => hG₂ it (mem_flatten_of_headD h)) (fun n hn => by
      have : n ∈ S₀.bbA₂ pl := by rw [← b₂]; exact List.mem_append_right _ hn
      simp [this]),
    Record.sb_yg_legs hI d H,
    old _ (fun it h => hG₁ it (mem_flatten_of_getLastD (List.mem_of_mem_drop h))) (fun n hn => by
      have : n ∈ S₀.bbA₁ pl := by rw [← b₁]; exact List.mem_append_left _ (List.mem_append_left _ hn)
      simp [this]),
    old _ (fun it h => hG₁ it (mem_flatten_of_drop_dropLast h)) (fun n hn => by
      have : n ∈ S₀.bbA₁ pl := by rw [← b₁]; exact List.mem_append_left _ (List.mem_append_right _ hn)
      simp [this]),
    old _ (fun it h => hG₁ it (mem_flatten_of_headD h)) (fun n hn => by
      have : n ∈ S₀.bbA₁ pl := by rw [← b₁]; exact List.mem_append_right _ hn
      simp [this]),
    Record.sb_xg_legs hI d H,
    old _ (fun it h => hG₂ it (mem_flatten_of_getLastD (List.mem_of_mem_drop h))) (fun n hn => by
      have : n ∈ itemLegs (S₀.seg (S₀.bbH₂ pl)) := by rw [← b₃]; exact hn
      simp [this])]
  have hy : itemLegs (ygTree Kt (S₀.bbJ pl ++ S₀.bbI pl) (intervalLegs (S₀.bbJ pl) ++ pl.zpy) pl.zLy).items =
      intervalLegs (S₀.bbJ pl) ++ pl.zpy ++ pl.zLy.reverse := by
    have := hyg
    rw [CTree.legs_eq_items] at this
    exact this
  have hx : itemLegs (xgTree (fringeWord ((S₀.bbI pl).map (toFringe Kt))) (intervalLegs (S₀.bbI pl)) pl.zpx
      (S₀.bbJ pl ++ S₀.bbI pl) (renameTo (lLegs (S₀.bbJ pl ++ S₀.bbI pl)) pl.zLx)).items =
      intervalLegs (S₀.bbI pl) ++ (pl.zLx ++ pl.zpx.reverse) := by
    have := fresh.xg_legs
    rw [CTree.legs_eq_items] at this
    exact this
  rw [hy, hx, b₃]
  rw [← b₂, ← b₁]
  simp only [List.append_assoc]
  rfl

end Letters

section Value

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {c : D} {d : ℕ} {e₀ : D} {pl : BBPlan D}

/-- **The faces across the bigon listed to end at `Q_y` and `P_x`**, by the corners: the faces of the record that
hold `Q_y` and `P_x`, and the legs of their readings so listed are the stretch of `I` and `A₁`, and the stretch of
`J`, the old corner of `x` in `W₂` and `A₂`. -/
theorem SbCorners.faces_legs (C : SbCorners K r nm e st c e₀ pl) (hd : DenotesE Kt K r nm e st)
    (hI : RunInv K r) (hs : StageInv K letters r) (he₀ : (e e₀).val = r.graph.sbE₁ d)
    (hr₁ : itemLegs (st.deco.reading (pl.w₁ :: pl.L₁ ++ [((st.liftAt c).bbNorm e₀).bbRe₁ pl])) =
      intervalLegs (((st.liftAt c).bbNorm e₀).bbI pl) ++ ((st.liftAt c).bbNorm e₀).bbA₁ pl)
    (hr₂ : itemLegs (st.deco.reading (pl.w₂ :: pl.L₂ ++ [((st.liftAt c).bbNorm e₀).bbRe₂ pl])) =
      intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) ++
        itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl)) ++
        ((st.liftAt c).bbNorm e₀).bbA₂ pl) :
    r.sbF₁ d ∈ r.faces ∧ r.sbF₂ d ∈ r.faces ∧ r.graph.sbQ d ∈ (r.sbF₁ d).1 ∧ r.graph.sbP d ∈ (r.sbF₂ d).1 ∧
      stretchItemsOf (r.sbParts d).I <+: (r.sbG₁ d).2.1.getLastD [] ∧
      stretchItemsOf (r.sbParts d).J <+: (r.sbG₂ d).2.1.getLastD [] ∧
      readingLegs r.program nm (Record.faceReading ((r.sbG₁ d).1, (r.sbG₁ d).2.1, 0)) =
        readingLegs r.program nm (stretchItemsOf (r.sbParts d).I) ++ ((st.liftAt c).bbNorm e₀).bbA₁ pl ∧
      readingLegs r.program nm (Record.faceReading ((r.sbG₂ d).1, (r.sbG₂ d).2.1, 0)) =
        readingLegs r.program nm (stretchItemsOf (r.sbParts d).J) ++
          (itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl)) ++
            ((st.liftAt c).bbNorm e₀).bbA₂ pl) ∧
      readingLegs r.program nm (stretchItemsOf (r.sbParts d).I) = intervalLegs (((st.liftAt c).bbNorm e₀).bbI pl) ∧
      readingLegs r.program nm (stretchItemsOf (r.sbParts d).J) = intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) := by
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  have he := C.he
  have hinv : ∀ x, st.S.right (st.S.right x) = x := st.C.pairInvolutive
  obtain ⟨W₁, ⟨j₁, hW₁⟩, ⟨f₁, hf₁, R₁, rd₁, hm₁⟩, -, -⟩ := C.face₁
  obtain ⟨W₂, ⟨j₂, hW₂⟩, ⟨f₂, hf₂, R₂, rd₂, hm₂⟩, -, -⟩ := C.face₂
  have hx₁ : S₀.bbRe₁ pl = st.S.right e₀ := by show S₀.S.right pl.e₁ = _; rw [he]; rfl
  have hx₂ : S₀.bbRe₂ pl = st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀) := by
    show S₀.S.right (SymPlGH.Decision.Even.Open.facePerm S₀.S pl.e₁) = _; rw [he]; rfl
  have hRx : ∀ z, (e (st.S.right z)).val = r.graph.R (e z).val := fun z => hd.2.1.2.1 z
  have hFx : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z).val :=
    sb_enum_face hd.2.1.1 hd.2.1.2.1
  have hQ : (e (S₀.bbRe₁ pl)).val = r.graph.sbQ d := by rw [hx₁, hRx, he₀]; rfl
  have hP : (e (S₀.bbRe₂ pl)).val = r.graph.sbP d := by rw [hx₂, hRx, hFx, he₀]; rfl
  have hl₁ : (pl.w₁ :: pl.L₁ ++ [S₀.bbRe₁ pl]).getLast? = some (S₀.bbRe₁ pl) := by
    simpa using List.getLast?_concat (l := pl.w₁ :: pl.L₁) (a := S₀.bbRe₁ pl)
  have hl₂ : (pl.w₂ :: pl.L₂ ++ [S₀.bbRe₂ pl]).getLast? = some (S₀.bbRe₂ pl) := by
    simpa using List.getLast?_concat (l := pl.w₂ :: pl.L₂) (a := S₀.bbRe₂ pl)
  obtain ⟨hF₁, hlegs₁⟩ := fm_endAt hd hI hf₁ hm₁ ⟨j₁, hW₁⟩ hl₁
  obtain ⟨hF₂, hlegs₂⟩ := fm_endAt hd hI hf₂ hm₂ ⟨j₂, hW₂⟩ hl₂
  rw [hQ] at hF₁ hlegs₁
  rw [hP] at hF₂ hlegs₂
  have e₁ : r.sbF₁ d = f₁ := hF₁
  have e₂ : r.sbF₂ d = f₂ := hF₂
  have hxw₁ : S₀.bbRe₁ pl ∈ W₁ := List.mem_rotate.mp (hW₁ ▸ List.mem_append_right _ (List.mem_singleton_self _))
  have hxw₂ : S₀.bbRe₂ pl ∈ W₂ := List.mem_rotate.mp (hW₂ ▸ List.mem_append_right _ (List.mem_singleton_self _))
  have hi₁ : r.graph.sbQ d ∈ f₁.1 := by
    rw [← hQ]; obtain ⟨-, j', t, hds, -, -⟩ := hm₁; rw [hds, List.mem_rotate] at hxw₁; exact mem_face_of_dartsOf e hxw₁
  have hi₂ : r.graph.sbP d ∈ f₂.1 := by
    rw [← hP]; obtain ⟨-, j', t, hds, -, -⟩ := hm₂; rw [hds, List.mem_rotate] at hxw₂; exact mem_face_of_dartsOf e hxw₂
  have hI' : r.stretchItems (e (st.S.right (S₀.bbRe₁ pl))).val = stretchItemsOf (r.sbParts d).I := by
    rw [hx₁, hinv, he₀]; rfl
  have hJ' : r.stretchItems (e (st.S.right (S₀.bbRe₂ pl))).val = stretchItemsOf (r.sbParts d).J := by
    rw [hx₂, hinv, hFx, he₀]; rfl
  have hfI : readingLegs r.program nm (stretchItemsOf (r.sbParts d).I) = intervalLegs (S₀.bbI pl) := by
    rw [← hI', ← fringe_legs hd hs, hx₁, hinv, ← he]; rfl
  have hfJ : readingLegs r.program nm (stretchItemsOf (r.sbParts d).J) = intervalLegs (S₀.bbJ pl) := by
    rw [← hJ', ← fringe_legs hd hs, hx₂, hinv, ← he]; rfl
  have hpre₁ := fm_last_prefix hd hI hf₁ hm₁ hxw₁
  have hpre₂ := fm_last_prefix hd hI hf₂ hm₂ hxw₂
  rw [hI', hQ] at hpre₁
  rw [hJ', hP] at hpre₂
  have hG₁ : r.sbG₁ d = endAt r.program f₁ (r.graph.sbQ d) := by
    show endAt r.program (r.sbF₁ d) _ = _; rw [e₁]
  have hG₂ : r.sbG₂ d = endAt r.program f₂ (r.graph.sbP d) := by
    show endAt r.program (r.sbF₂ d) _ = _; rw [e₂]
  refine ⟨e₁ ▸ hf₁, e₂ ▸ hf₂, e₁ ▸ hi₁, e₂ ▸ hi₂, hG₁ ▸ hpre₁, hG₂ ▸ hpre₂, ?_, ?_, hfI, hfJ⟩
  · rw [hG₁, hlegs₁, hr₁, hfI]
  · rw [hG₂, hlegs₂, hr₂, hfJ, List.append_assoc]

/-- **The merged content before the closings**, by the corners: on the merged reading before the normal forms it is
the product of the contents of the two faces across the bigon at their readings and the joins of the fresh legs. -/
theorem SbCorners.pre_value (hK : K.DetachedLocal) (C : SbCorners K r nm e st c e₀ pl) (hd : DenotesE Kt K r nm e st)
    (hI : RunInv K r) (hs : StageInv K letters r) (he₀ : (e e₀).val = r.graph.sbE₁ d)
    (hr₁ : itemLegs (st.deco.reading (pl.w₁ :: pl.L₁ ++ [((st.liftAt c).bbNorm e₀).bbRe₁ pl])) =
      intervalLegs (((st.liftAt c).bbNorm e₀).bbI pl) ++ ((st.liftAt c).bbNorm e₀).bbA₁ pl)
    (hr₂ : itemLegs (st.deco.reading (pl.w₂ :: pl.L₂ ++ [((st.liftAt c).bbNorm e₀).bbRe₂ pl])) =
      intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) ++
        itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl)) ++
        ((st.liftAt c).bbNorm e₀).bbA₂ pl)
    (fresh : BBFresh Kt ((st.liftAt c).bbNorm e₀) pl)
    (hyg : (((st.liftAt c).bbNorm e₀).bbYg pl Kt).legs =
      intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) ++ pl.zpy ++ pl.zLy.reverse)
    (H : SBGraftIn Kt r d nm pl.zpx pl.zpy pl.zLx pl.zLy (((st.liftAt c).bbNorm e₀).bbJ pl)
      (((st.liftAt c).bbNorm e₀).bbI pl))
    (hnd : (((st.liftAt c).bbNorm e₀).bbA₂ pl ++ intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) ++ pl.zpy ++
      pl.zLy.reverse ++ ((st.liftAt c).bbNorm e₀).bbA₁ pl ++ intervalLegs (((st.liftAt c).bbNorm e₀).bbI pl) ++
      pl.zLx ++ pl.zpx.reverse ++ itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl))).Nodup)
    (ℓ : ℕ → ℕ) :
    contentMap K (r.sb d) (r.exprs.length + 7)
        ((readingLegs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy) (r.sbReading₀ d)).map ℓ) =
      contentMap K r (r.sbF₂ d).2.2 ((readingLegs r.program nm (Record.faceReading (r.sbF₂ d))).map ℓ) *
        contentMap K r (r.sbF₁ d).2.2 ((readingLegs r.program nm (Record.faceReading (r.sbF₁ d))).map ℓ) *
        (joinVal pl.zpx pl.zpy ℓ * joinVal pl.zLx pl.zLy ℓ) := by
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  obtain ⟨hf₁, hf₂, hi₁, hi₂, hpre₁, hpre₂, hX₁, hX₂, hfI, hfJ⟩ := C.faces_legs hd hI hs he₀ hr₁ hr₂
  obtain ⟨-, -, b₃⟩ := C.W_blocks hd hI hs he₀ hr₁ hr₂
  have hN₁ := sb_rotation r.program nm (r.sbF₁ d) (r.graph.sbQ d) (hI.facesNodup.2.2 _ hf₁) hi₁ _ _ hpre₁ hX₁
  have hN₂ := sb_rotation r.program nm (r.sbF₂ d) (r.graph.sbP d) (hI.facesNodup.2.2 _ hf₂) hi₂ _ _ hpre₂ hX₂
  rw [hfI] at hN₁
  rw [hfJ] at hN₂
  have hb₂ : (itemLegs (S₀.seg (S₀.bbH₂ pl))).length =
      sbItemsLen r.program (((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length) := by
    rw [← b₃, readingLegs_length]
  have hlI : (intervalLegs (S₀.bbI pl)).length = r.sbLI d := by
    rw [← hfI, readingLegs_length, sbItemsLen_stretchItemsOf]; rfl
  have hfit : ∀ f ∈ leftTrees ((r.sbParts d).J ++ (r.sbParts d).I), f.2.ReadoutsFit r.program := by
    intro f hf
    have hf' := (List.mem_filter.mp hf).1
    rcases List.mem_append.mp hf' with h | h
    · exact (Record.fine_stretch hI _ f h).2.2
    · exact (Record.fine_stretch hI _ f h).2.2
  have hlL : (lLegs (S₀.bbJ pl ++ S₀.bbI pl)).length = r.sbLL d := by
    rw [H.fr.lLegs, length_stretchLegs _ _ _ hfit]; rfl
  rw [C.reading₀_legs hd hI hs he₀ hr₁ hr₂ fresh hyg H hf₁ hf₂ hnd,
    Record.sb_merged_value hK hI d hf₁ hf₂ nm _ _ _ _ _ _ _ _ _ ℓ (by rw [H.lzpy, hlI]) (by rw [H.lzpx, hlI])
      (by rw [H.lzLy, hlL]) (by rw [H.lzLx, hlL]) hN₂ hN₁ hb₂]

/-- **The legs of the faces across the bigon are legs of the merged reading**, by the corners. -/
theorem SbCorners.old_legs (C : SbCorners K r nm e st c e₀ pl) (hd : DenotesE Kt K r nm e st)
    (hI : RunInv K r) (hs : StageInv K letters r) (he₀ : (e e₀).val = r.graph.sbE₁ d)
    (hr₁ : itemLegs (st.deco.reading (pl.w₁ :: pl.L₁ ++ [((st.liftAt c).bbNorm e₀).bbRe₁ pl])) =
      intervalLegs (((st.liftAt c).bbNorm e₀).bbI pl) ++ ((st.liftAt c).bbNorm e₀).bbA₁ pl)
    (hr₂ : itemLegs (st.deco.reading (pl.w₂ :: pl.L₂ ++ [((st.liftAt c).bbNorm e₀).bbRe₂ pl])) =
      intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) ++
        itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl)) ++
        ((st.liftAt c).bbNorm e₀).bbA₂ pl) :
    (∀ n ∈ readingLegs r.program nm (Record.faceReading (r.sbF₁ d)),
      n ∈ intervalLegs (((st.liftAt c).bbNorm e₀).bbI pl) ++ ((st.liftAt c).bbNorm e₀).bbA₁ pl) ∧
    (∀ n ∈ readingLegs r.program nm (Record.faceReading (r.sbF₂ d)),
      n ∈ intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) ++
        itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl)) ++
        ((st.liftAt c).bbNorm e₀).bbA₂ pl) := by
  obtain ⟨hf₁, hf₂, hi₁, hi₂, -, -, hX₁, hX₂, hfI, hfJ⟩ := C.faces_legs hd hI hs he₀ hr₁ hr₂
  obtain ⟨e₁, e₂, -⟩ := endAt_legs r.program nm (r.sbF₁ d) (r.graph.sbQ d) 0 (hI.facesNodup.2.2 _ hf₁) hi₁
  obtain ⟨e₃, e₄, -⟩ := endAt_legs r.program nm (r.sbF₂ d) (r.graph.sbP d) 0 (hI.facesNodup.2.2 _ hf₂) hi₂
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have h1 : n ∈ readingLegs r.program nm (Record.faceReading ((r.sbG₁ d).1, (r.sbG₁ d).2.1, 0)) := by
      show n ∈ readingLegs r.program nm (Record.faceReading ((endAt r.program (r.sbF₁ d) (r.graph.sbQ d)).1,
        (endAt r.program (r.sbF₁ d) (r.graph.sbQ d)).2.1, 0))
      rw [e₂]; rw [e₁] at hn
      simp only [List.mem_append] at hn ⊢; tauto
    rw [hX₁, hfI] at h1; exact h1
  · have h1 : n ∈ readingLegs r.program nm (Record.faceReading ((r.sbG₂ d).1, (r.sbG₂ d).2.1, 0)) := by
      show n ∈ readingLegs r.program nm (Record.faceReading ((endAt r.program (r.sbF₂ d) (r.graph.sbP d)).1,
        (endAt r.program (r.sbF₂ d) (r.graph.sbP d)).2.1, 0))
      rw [e₄]; rw [e₃] at hn
      simp only [List.mem_append] at hn ⊢; tauto
    rw [hX₂, hfJ] at h1; simpa [List.append_assoc] using h1

end Value

end SymPlGH.Paper.Section14Record
