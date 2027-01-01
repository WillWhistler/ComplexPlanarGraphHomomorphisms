module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesLetters
public import SymPlGH.Paper.Section14RecordMoveShadedStubWords
public import SymPlGH.Paper.Section14RecordMoveShadedPreWords

/-!
# The letters of the merged reading before the normal forms, item by item (proof of Lemma 14.23)

Both faces across the black bigon inner, every item of the merged reading before the normal forms reads with its legs
after the move the letters of its string (`sbReading₀_letters`). Hence the letters of the merged content before the
closings are those of the legs of the reading (`sb_pre_legDims`), and the removed crossings, standing in blocks of the
reading, close in turn (`sb_closeOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

theorem names_key_congr {nm nm' : Naming} {key : ℕ} (h : nm key = nm' key) (side a n : ℕ) :
    names nm key side a n = names nm' key side a n := by
  simp only [names, h]

section Reading

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c : D}

/-- **The items of the merged reading before the normal forms read their strings** (both opposite faces inner): with
its legs after the move, every item reads, by the letters of the state, its string on the program of the move. -/
theorem sbReading₀_letters (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ}
    {e₀ : D} {pl : BBPlan D} (dat : BBData ((st.liftAt c).bbNorm e₀) pl)
    (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (move₁ : BigonAt ((st.liftAt c).bbNorm e₀).S ((st.liftAt c).bbNorm e₀).OuterP pl.e₁)
    (fresh : BBFresh Kt ((st.liftAt c).bbNorm e₀) pl) (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d)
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
    · exact (inv₁.fringe_ok _ F h).2.2.1.symm
    · exact (inv₁.fringe_ok _ F h).2.2.1.symm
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
  obtain ⟨b₁, b₂, b₃⟩ := sb_W_blocks hd hu hp spot hI hs dat inv₁ move₁ fresh he he₀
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

end Reading

/-! ## The letters of the merged content and the closings -/

/-- **Letters item by item give the letters of the legs.** -/
theorem legDims_of_letters (dim : ℕ → ℕ) (ltr : ℕ → Letter) (ws : WordProgram) (nm : Naming) (V : RItem → Word)
    (its : List RItem) (h : ∀ it ∈ its, (it.legs ws nm).map ltr = V it) :
    legDims dim ltr (readingLegs ws nm its) = its.flatMap fun it => (V it).map fun a => dim a.1 := by
  unfold legDims readingLegs
  rw [List.map_flatMap]
  exact List.flatMap_congr fun it hit => by rw [← h it hit, List.map_map]; rfl

/-- **The closings of the removed crossings fit the letters**, when the items of the reading read their strings and
the sides of the removed crossings stand in blocks of it. -/
theorem sb_closeOK_of_letters {K : RecordKit} {r : Record} (hI : RunInv K r) {d : ℕ} (hS : SBShape r d)
    (nm : Naming) (ltr : ℕ → Letter)
    (hL : ∀ it ∈ r.sbReading₀ d, (it.legs (r.sb d).program nm).map ltr = r.sbV d it)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d)) :
    CloseOK (r.sb d).program nm ltr (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d) := by
  refine closeOK_of_blocks _ _ _ _ _ (Record.sb_stub_keys_nodup hI d hS) (fun x hx => ?_) hblk
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨A, B, C, hABC, -, -⟩ := hblk i hi
  have hnear : nearI (NormStep.stubs (r.sbParts d).steps)[i] ∈ r.sbReading₀ d := by rw [hABC]; simp
  have hfar : farI (NormStep.stubs (r.sbParts d).steps)[i] ∈ r.sbReading₀ d := by rw [hABC]; simp
  obtain ⟨hv₁, hv₂⟩ := r.sbV_sides d _ (Record.sb_stub_inv hI d _ hx)
  show ((farI _).legs (r.sb d).program nm).map ltr = WordNode.dualWord (((nearI _).legs (r.sb d).program nm).map ltr)
  rw [hL _ hnear, hL _ hfar, hv₁, hv₂]

/-- **The letters of the merged content before the closings are the letters of the legs of the merged reading**, when
the items of the reading read their strings. -/
theorem sb_pre_legDims {K : RecordKit} {r : Record} {d : ℕ} (hK : K.DetachedLocal) (hI : RunInv K r)
    (hFS : SBFaceShape r d) (hR₁ : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d)
    (hR₂ : r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) (nm : Naming) (ltr : ℕ → Letter)
    (hL : ∀ it ∈ r.sbReading₀ d, (it.legs (r.sb d).program nm).map ltr = r.sbV d it) :
    (nodeValue K (r.sb d) (r.exprs.length + 7)).tgt.map (fun a => K.A.dim a.1) =
      legDims K.A.dim ltr (readingLegs (r.sb d).program nm (r.sbReading₀ d)) := by
  rw [Record.sb_pre_dims hK hI hFS hR₁ hR₂, legDims_of_letters _ _ _ _ _ _ hL]

end SymPlGH.Paper.Section14Record
