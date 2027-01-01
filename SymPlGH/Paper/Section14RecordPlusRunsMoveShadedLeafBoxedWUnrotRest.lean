module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedWUnrot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedDTrack
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedOtherCover

/-!
# The runs of the shaded doubled leaf: the unrotated face `W` after the box away from the final digon (proof of
Lemma 14.23)

When `W` is not rotated (no items after `L d` and an empty stretch `A`), its content is its old content, and the face
`W` after the box is covered through the face `W` after the rotations (`slRotStage_holds`), which reads the same
content: `S_u B S_h ρ`, re-keyed. The tree of the leaf is not re-rooted, so `S_u B` is not re-keyed and splits into
blocks, one for each entry of `V`: the items of the tree of the leaf alone, at the entries of its contour; for the leaf
at `y` the items of `J` by the entries of the graft at `Q_y` (`jBlocks_slotsTo`); for the leaf at `x` all the items of
`I` together, at the entry of the string of `I` (`slotsTo_stretch`). The far sides of the fresh crossings read the
entries of `V` (`Record.slBoxRec_far_sideOcc`), and the items of `S_h` and `ρ` are old items of trees kept by the box
(`Record.slBox_sideAgree`). So the face `W` after the box is covered (`slBoxRec_W_unrot_cover_nonfinal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Slots

variable {Pd : PlusData} {Cat : PlusCatalogue Pd}

/-- **Items standing at the entries of a written string, item by item, are taken in by the entry of the string**,
read forwards, in a program extending the string, when the old nodes come before the string. -/
theorem slotsTo_string_gen (hF : Cat.FlatCat) {s : Record} (hBs : Backward s.program)
    (hnd : (s.rtrees.flatMap RTree.keys).Nodup) {Z : List (RItem × (ℕ × Bool))} {B : List RItem}
    {c : List (ℕ × Bool)} (hZ1 : Z.map Prod.fst = B) (hZ2 : Z.map Prod.snd = c)
    (hZnode : ∀ z ∈ Z, z.1.node = z.2.1) (hZsd : ∀ z ∈ Z, Record.sideDual s z.1.key z.1.sideCode = z.2.2)
    (hZtree : ∀ z ∈ Z, (z.1.key, z.1.node) ∈ Record.crossingItems s ∨
      ∃ e, (z.1.key, z.1.node, e) ∈ Record.readoutItems s) {ws₀ : WordProgram}
    (hB₀ : Backward ws₀) (hlb : ∀ x ∈ c, x.1 < ws₀.length) {n₀ : ℕ} (hn₀ : n₀ ≤ ws₀.length)
    (hext : ∃ more, s.program = (pushAll ws₀ c).2 ++ more) {Y : ℕ} (hY : (pushAll ws₀ c).1 = some Y) :
    SlotsTo Cat s n₀ B (Y, false) := by
  obtain ⟨C, off, I⟩ := pushAll_strInv (Cat := Cat) hF hBs hB₀ c hlb hext Y hY
  obtain ⟨hpl, hspec⟩ := pushAllPieces_spec hB₀ c hlb
  obtain ⟨⟨mw, hmw⟩, -, -, -, -⟩ := pushAll_spec hB₀ c hlb
  obtain ⟨more, hmore⟩ := hext
  set Dn := pushAllPieces ws₀ c with hDn
  have hlenR : B.length = c.length := by rw [← hZ1, ← hZ2, List.length_map, List.length_map]
  have hwsl : ws₀.length ≤ s.program.length := by rw [hmore, hmw]; simp
  -- the pieces against the entries
  have hpiece : ∀ k (hk : k < c.length), PieceOf s.program (Dn.getD k 0) (c.getD k (0, false)).1
      (c.getD k (0, false)).2 ∧ (c.getD k (0, false)).1 < ws₀.length ∧ Dn.getD k 0 < (pushAll ws₀ c).2.length ∧
      ((c.getD k (0, false)).2 = true → ws₀.length ≤ Dn.getD k 0) := by
    intro k hk
    obtain ⟨hfalse, htrue, hlt, -⟩ := hspec k hk
    have hx : (c.getD k (0, false)).1 < ws₀.length := hlb _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _)
    refine ⟨?_, hx, hlt, fun hb => (htrue hb).1⟩
    cases hb : (c.getD k (0, false)).2
    · exact .inl ⟨hfalse hb, rfl⟩
    · obtain ⟨hge, hlt', hd⟩ := htrue hb
      refine .inr ⟨by omega, by rw [hmore, List.length_append]; omega, ?_, rfl⟩
      rw [hmore, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt', ← List.getD_eq_getElem?_getD]
      exact hd
  have hzk : ∀ k (hk : k < Z.length), (Z[k]).2 = c.getD k (0, false) ∧
      (Z[k]).1 = B.getD k ⟨0, none, 0⟩ := by
    intro k hk
    constructor
    · rw [← hZ2, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
    · rw [← hZ1, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
  have hzl : Z.length = c.length := by rw [← hZ2, List.length_map]
  -- the letters of the pieces
  have hplen : ∀ k (hk : k < c.length), Cat.plen s.program (Cat.flatAddr s.program (Dn.getD k 0), false) =
      Record.itemLen Cat s (B.getD k ⟨0, none, 0⟩).node := by
    intro k hk
    obtain ⟨hpx, hx, -, h4⟩ := hpiece k hk
    have hxs : (c.getD k (0, false)).1 < s.program.length := by omega
    have := (piece_port (Cat := Cat) hF hBs hpx hxs hxs (fun hb => by have := h4 hb; omega)).2
    rw [this, ← itemLen_eq_qLen (Cat := Cat) (r := s) hxs]
    have hk' : k < Z.length := by omega
    have hnode := hZnode _ (List.getElem_mem hk')
    rw [(hzk k hk').1, (hzk k hk').2] at hnode
    rw [hnode]
  have hsum : ∀ i, i ≤ c.length → Cat.pLen s.program (piecePorts Cat s.program (Dn.take i)) =
      blockOff (Record.itemLen Cat s) B i := by
    intro i hi
    unfold PlusCatalogue.pLen piecePorts blockOff
    rw [List.map_map]
    congr 1
    refine List.ext_getElem (by simp [hpl, hlenR]) fun k h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_take, Function.comp_apply]
    have hk : k < c.length := by simp at h₁; omega
    have := hplen k hk
    rw [List.getD_eq_getElem _ _ (by rw [hpl]; exact hk), List.getD_eq_getElem _ _ (by omega)] at this
    exact this
  refine ⟨fun i hi q sd hq hs => ?_, ?_⟩
  · have hi' : i < Z.length := by omega
    have hic : i < c.length := by omega
    set z := Z[i] with hz
    have hzm : z ∈ Z := List.getElem_mem hi'
    have hz1 : B[i] = z.1 := by
      rw [(hzk i hi').2, List.getD_eq_getElem _ _ hi]
    have hnode := hZnode z hzm
    have hsd := hZsd z hzm
    have htree := hZtree z hzm
    rw [hz1] at hs
    obtain ⟨-, p', h2, hk⟩ := hs
    have hp' : p' = z.1.node := key_node_unique_trees hnd h2 htree
    rw [hp', hsd, hnode] at hk
    obtain ⟨hpx, hx, -, h4⟩ := hpiece i hic
    have hzc := (hzk i hi').1
    rw [hzc] at hk
    have hqs : q < s.program.length := by omega
    have hpp := (piece_port (Cat := Cat) hF hBs hpx (by omega) hqs (fun hb => by have := h4 hb; omega)).1
    rw [← hpp] at hk
    have hW : piecePorts Cat s.program Dn = piecePorts Cat s.program (Dn.take i) ++
        (Cat.flatAddr s.program (Dn.getD i 0), false) :: piecePorts Cat s.program (Dn.drop (i + 1)) := by
      have hiD : i < Dn.length := by rw [hpl]; exact hic
      unfold piecePorts
      rw [List.getD_eq_getElem _ _ hiD]
      have e : Dn = Dn.take i ++ Dn[i] :: Dn.drop (i + 1) := by
        rw [← List.drop_eq_getElem_cons hiD, List.take_append_drop]
      conv_lhs => rw [e]
      rw [List.map_append, List.map_cons]
    have := I.occ_Y hqs hW hk
    rw [hsum i (by omega)] at this
    exact this
  · -- the letters of the block
    have hY' : (Cat.flatW (crossWord s.program Y false)).length = Cat.plen s.program (Cat.flatAddr s.program Y, false) := by
      have hYl : Y < s.program.length := lt_of_lt_of_le I.acc (by rw [hmore]; simp)
      simp only [crossWord, Bool.false_eq_true, ↓reduceIte]
      rw [plen_eq]; exact itemLen_eq_qLen (Cat := Cat) (r := s) hYl
    rw [hY', I.plen, ← List.take_length (l := Dn), hsum _ (by rw [hpl])]
    unfold blockOff
    rw [hpl, ← hlenR, List.take_length]


/-- **The items of the trees of a stretch of a record with distinct keys are taken in by the entry of the written
string of its contour.** -/
theorem slotsTo_stretch (hF : Cat.FlatCat) {s : Record} (hBs : Backward s.program)
    (hnd : (s.rtrees.flatMap RTree.keys).Nodup) {fs : List (Bool × RTree)} (hfs : ∀ f ∈ fs, f.2 ∈ s.rtrees)
    {ws₀ : WordProgram} (hB₀ : Backward ws₀) (hlb : ∀ x ∈ stretchContour fs, x.1 < ws₀.length) {n₀ : ℕ}
    (hn₀ : n₀ ≤ ws₀.length) (hext : ∃ more, s.program = (pushAll ws₀ (stretchContour fs)).2 ++ more) {Y : ℕ}
    (hY : (pushAll ws₀ (stretchContour fs)).1 = some Y) :
    SlotsTo Cat s n₀ (stretchItemsOf fs) (Y, false) := by
  have hmem : ∀ z ∈ stretchZ fs, ∃ f ∈ fs, z ∈ f.2.zitems := fun z hz => List.mem_flatMap.mp hz
  refine slotsTo_string_gen hF hBs hnd (stretchZ_fst fs) (stretchZ_snd fs) ?_ ?_ ?_ hB₀ hlb hn₀ hext hY
  · intro z hz
    obtain ⟨f, hf, hzf⟩ := hmem z hz
    exact (RTree.zitems_inv f.2 ((List.nodup_flatMap.mp hnd).1 _ (hfs f hf)) z hzf).1
  · intro z hz
    obtain ⟨f, hf, hzf⟩ := hmem z hz
    exact Record.sideDual_zitems hnd (hfs f hf) hzf
  · intro z hz
    obtain ⟨f, hf, hzf⟩ := hmem z hz
    have hzr : z.1 ∈ f.2.ritems := by rw [← RTree.zitems_fst]; exact List.mem_map_of_mem hzf
    obtain ⟨k₁, k₂⟩ := RTree.ritems_kn f.2 z.1 hzr
    cases hsz : z.1.side with
    | none => obtain ⟨e, he⟩ := k₂ hsz; exact .inr ⟨e, List.mem_flatMap.mpr ⟨f.2, hfs f hf, he⟩⟩
    | some b => exact .inl (List.mem_flatMap.mpr ⟨f.2, hfs f hf, k₁ b hsz⟩)

end Slots

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **The white corner of the leaf in `W` reads the items of the tree of the leaf**, at every valid case. -/
theorem slSegU_items_of (h : SlAt Kt K letters decs PM r d nm e st ds c y k) :
    (if r.graph.slSide d then (r.slParts d).vy else (r.slParts d).vx).1.2 ∈ r.rtrees ∧
      r.slSegU d = (if r.graph.slSide d then (r.slParts d).vy else (r.slParts d).vx).1.2.ritems := by
  have hs := h.stageInv
  have ha : Applies r .shadedLeaf (e y).val := by rw [h.dart]; exact h.applies
  rw [← h.dart]
  have hv := h.valid
  cases hv with
  | lx pl he fresh move₁ dat =>
    obtain ⟨-, hK, -, -, -, -, hmem, -⟩ :=
      sl_W_parts h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid dat.whites
    exact sl_segU_items h.den h.uinv h.run hs h.move h.black ha h.valid hK (fun it hit => hmem it (by simp [hit]))
  | lxo pl he fresh move₁ dat w L hWo =>
    obtain ⟨-, hK, -, -, -, hmem, -, -⟩ :=
      sl_W_core_outer h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid hWo
    exact sl_segU_items h.den h.uinv h.run hs h.move h.black ha h.valid hK (fun it hit => hmem it (by simp [hit]))
  | ly pl he fresh move₁ dat =>
    obtain ⟨-, hK, -, -, -, -, hmem, -⟩ :=
      sl_W_parts h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid dat.whites
    exact sl_segU_items h.den h.uinv h.run hs h.move h.black ha h.valid hK (fun it hit => hmem it (by simp [hit]))
  | lyo pl he fresh move₁ dat w L hWo =>
    obtain ⟨-, hK, -, -, -, hmem, -, -⟩ :=
      sl_W_core_outer h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid hWo
    exact sl_segU_items h.den h.uinv h.run hs h.move h.black ha h.valid hK (fun it hit => hmem it (by simp [hit]))
  | lyd pl he fresh move₁ dat =>
    obtain ⟨-, hK, -, -, -, -, -, hmem, -⟩ :=
      sl_W_core_digon h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid dat.toBL dat.piece
    exact sl_segU_items h.den h.uinv h.run hs h.move h.black ha h.valid hK (fun it hit => hmem it (by simp [hit]))

end SlAt

theorem stretch_tree_mem_lookup {r : Record} {E : ℕ} {f : Bool × RTree} (hf : f ∈ (r.stretches.lookup E).getD []) :
    f.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
  cases hl : r.stretches.lookup E with
  | none => rw [hl] at hf; cases hf
  | some l =>
    rw [hl] at hf
    exact List.mem_flatMap.mpr ⟨(E, l), mem_of_lookup' hl, List.mem_map_of_mem hf⟩

section Holds

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **Away from the final digon the unrotated face `W` after the box is covered** (see the head of the file). -/
theorem slBoxRec_W_unrot_cover_nonfinal (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hPG : PlusInv Cat K (r.slGrow d)) (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hfin : r.graph.slFinal d = false)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hY0 : r.slY₀ d = []) (hA0 : r.slA d = []) :
    FaceCoverAt (Cat := Cat) (K := K) (r.slBoxRec ops scale r' d N) (Section14Record.faceOf r (r.graph.L d)) := by
  set SB := r.slBoxRec ops scale r' d N with hSB
  set rl := relabel r.sbKeyBound (r.sbRrKeys d) with hrl
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm₀, Dt₀, _, _, st₀, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e₀, hde⟩ := hden.exists_e
  have hSh : SLShape r d := slShape_of_denotes hde hu hI hA
  have hWE := slWEnds_of_denotes hde hu hI hA
  have hFS := slFaceShape_of_denotes hde hu hI hA hfin
  have hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length := hWE.W_lt
  obtain ⟨hRR, hFc⟩ := sb_RR_of_denotes (K := K) hde
  have hdc : d < r.graph.count := hA.1
  have hRLd : r.graph.R (r.graph.L d) = r.graph.F d := by rw [← hWE.RF, (hRR _ (hFc d hdc)).2]
  have hFF : r.graph.F (r.graph.F d) = d := by
    show r.graph.L (r.graph.R (r.graph.F d)) = d
    rw [hWE.RF]; exact hA.2.1
  obtain ⟨hsF, hsT⟩ := Record.sl_stretch_sides (r := r) (d := d) hRLd hFF
  obtain ⟨s₂, F₂, hsh₂, hfl₂, hrd₂, hcon₂, -, hno₂⟩ := slRotStage_holds D Cat K Kt letters decs PM ops test scale hCat
    hNew hK htr hF hWL hOW x r r' d hH hA hPG hFCG hop hH' hcov'
  have hs₂p : s₂.program = r'.program := by rw [hsh₂]; rfl
  have hs₂e : s₂.exprs = r'.exprs := by rw [hsh₂]; rfl
  have hs₂t : s₂.rtrees = (r.slRr r' d).rtrees := by rw [hsh₂]; rfl
  have hs₂tr : s₂.trees = (r.slRr r' d).trees := hs₂t
  have hP : ((r.slPreBox ops r' d).rtrees.flatMap RTree.keys).Nodup := Record.slPreBox_keys_nodup ops r' hI hSh
  have hnd₂ : (s₂.rtrees.flatMap RTree.keys).Nodup := by rw [hs₂t]; exact Record.slRr_keys_nodup ops hP
  have hndB := Record.slBoxRec_keys_nodup ops scale r r' d N hP
  have hBs₂ : Backward s₂.program := by rw [hs₂p]; exact hI'.backward
  have hRL := sl_prog_sL D K Kt letters decs PM ops test scale x r r' d hH hop
  obtain ⟨hBI, hokJ, hBJ, hokI, hsL, hJe, hLe⟩ := Record.sl_strings_facts hI hSh
  obtain ⟨⟨mI, hmI⟩, -, -⟩ := Record.sb_sI_spec hI d
  have hs₂sI : ∃ more, s₂.program = (r.sbParts d).sI.2 ++ more := by
    obtain ⟨m, hm⟩ := hRL; obtain ⟨m', hm'⟩ := hLe; obtain ⟨m'', hm''⟩ := hJe
    exact ⟨m'' ++ m' ++ m, by rw [hs₂p, hm, hm', hm'']; simp only [List.append_assoc]⟩
  -- the state
  obtain ⟨nm, Dt, _, _, e, st, ds, c, y, k, h, -⟩ := slAt_of_holds D hH hA (.inl hfin)
  obtain ⟨-, hsegU⟩ := SlAt.slSegU_items_of h
  -- the stretches of the bigon
  have hrtrees₂ : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.2 ∈ s₂.rtrees := by
    intro f hf
    rw [hs₂t]
    refine List.mem_append_right _ ?_
    rcases List.mem_append.mp hf with h1 | h1
    · exact stretch_tree_mem_lookup h1
    · exact stretch_tree_mem_lookup h1
  have hcontI : (r.graph.slSide d = true → stretchContour (r.sbParts d).I = []) ∧
      (r.graph.slSide d = false → stretchContour (r.sbParts d).J = []) := by
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · have := length_stretchItemsOf (r.sbParts d).I
      rw [← (hsT hs).2, hA0] at this
      exact List.length_eq_zero_iff.mp this.symm
    · have := length_stretchItemsOf (r.sbParts d).J
      rw [← (hsF hs).2, hA0] at this
      exact List.length_eq_zero_iff.mp this.symm
  -- the leaf is not re-rooted, and `S_u B` is not re-keyed
  have hrlUB : ∀ it ∈ r.slSegU d ++ r.slBs d, rl it = it := by
    intro it hit
    rcases List.mem_append.mp hit with hit | hit
    · rw [hsegU] at hit
      have hk := RTree.ritems_key_mem _ it hit
      refine Record.slRl_off fun hp => ?_
      cases hs : r.graph.slSide d
      · rw [hs] at hk
        simp only [Bool.false_eq_true, ↓reduceIte] at hk
        have hcx : r.graph.slClosedX d = true := by unfold DartCode.slClosedX; rw [hs]; rfl
        have hvx : (r.sbParts d).vx = (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil), []) := by
          rw [Record.sbParts_vx]; unfold sbRerootAt; rw [if_pos (hSh.closedX hcx).1]
        have hk' : it.key ∈ (r.sbX d).keys := by
          have e₁ : (r.slParts d).vx = (r.sbParts d).vx := rfl
          rw [e₁, hvx] at hk; exact hk
        rcases List.mem_append.mp hp with hp | hp
        · rw [hvx] at hp; cases hp
        · exact sl_X_off_vy hI hSh _ hk' hp
      · rw [hs] at hk
        simp only [↓reduceIte] at hk
        have hcy : r.graph.slClosedY d = true := by unfold DartCode.slClosedY; rw [hs]; rfl
        have hvy : (r.sbParts d).vy = (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil), []) := by
          rw [Record.sbParts_vy]; unfold sbRerootAt; rw [if_pos (hSh.closedY hcy).1]
        have hk' : it.key ∈ (r.sbY d).keys := by
          have e₁ : (r.slParts d).vy = (r.sbParts d).vy := rfl
          rw [e₁, hvy] at hk; exact hk
        rcases List.mem_append.mp hp with hp | hp
        · exact sl_Y_off_vx hI hSh _ hk' hp
        · rw [hvy] at hp; cases hp
    · cases hs : r.graph.slSide d
      · rw [(hsF hs).1] at hit
        obtain ⟨f, hf, hitf⟩ := List.mem_flatMap.mp hit
        exact Record.slStretch_tree_off hI hSh (List.mem_append_right _ hf) hitf
      · rw [(hsT hs).1] at hit
        obtain ⟨f, hf, hitf⟩ := List.mem_flatMap.mp hit
        exact Record.slStretch_tree_off hI hSh (List.mem_append_left _ hf) hitf
  -- the blocks of `S_u B`
  set n₀ := r.program.length with hn₀
  have hblocks : ∃ Bl : List (List RItem), List.Forall₂ (SlotsTo Cat s₂ n₀) Bl (r.slV d) ∧
      Bl.flatten = r.slSegU d ++ r.slBs d := by
    cases hs : r.graph.slSide d
    · -- the leaf at `x`: the tree of the leaf, then `I` at the string of `I`
      set Tx := (r.slParts d).vx.1.2 with hTx
      have hTx₂ : Tx ∈ s₂.rtrees := by
        rw [hs₂t]
        refine List.mem_append_left _ (List.mem_map.mpr ⟨(r.sbParts d).vx.1, ?_, rfl⟩)
        rw [← slRrTrees_getD_x hSh, List.getD_eq_getElem _ _ (by rw [slRrTrees_length]; exact hSh.ix_lt)]
        exact List.getElem_mem _
      have hseg : r.slSegU d ++ r.slBs d = Tx.ritems ++ stretchItemsOf (r.sbParts d).I := by
        rw [hsegU, (hsF hs).1, hs]; rfl
      rw [hseg]
      have hxg : (r.slParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) :=
        rfl
      have hVx : r.slV d = Tx.contour ++ ((r.slParts d).xg.contour.take
          (if (r.sbParts d).sI.1.isSome then 1 else 0)) := by
        unfold Record.slV Record.slCntU Record.slTu₀
        rw [hs]
        simp only [Bool.false_eq_true, ↓reduceIte, closedWith, RTree.contour, RForest.contour, List.append_nil]
        rw [List.take_length_add_append]; rfl
      cases hsI : (r.sbParts d).sI.1 with
      | none =>
        have hc : stretchContour (r.sbParts d).I = [] := pushAll_none_iff r.program _ hsI
        have hI0 : stretchItemsOf (r.sbParts d).I = [] := by
          have := length_stretchItemsOf (r.sbParts d).I
          rw [hc] at this; exact List.length_eq_zero_iff.mp this
        refine ⟨Tx.ritems.map fun it => [it], ?_, ?_⟩
        · rw [hVx, hsI]
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.take_zero, List.append_nil]
          exact slotsTo_tree hnd₂ hTx₂ n₀
        · rw [hI0, List.append_nil]
          induction Tx.ritems with
          | nil => rfl
          | cons a l ih => simp [ih]
      | some p =>
        refine ⟨(Tx.ritems.map fun it => [it]) ++ [stretchItemsOf (r.sbParts d).I], ?_, ?_⟩
        · rw [hVx, hsI, hxg, hsI]
          simp only [Option.isSome_some, ↓reduceIte, xgR, RTree.contour, Bool.not_true]
          refine List.rel_append (slotsTo_tree hnd₂ hTx₂ n₀) (List.Forall₂.cons ?_ List.Forall₂.nil)
          have hlbI : ∀ x ∈ stretchContour (r.sbParts d).I, x.1 < r.program.length := by
            intro x hx
            obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
            exact RTree.contour_below f.2 (Record.fine_stretch hI _ f hf).1 x hx
          exact slotsTo_stretch hF hBs₂ hnd₂ (fun f hf => hrtrees₂ f (List.mem_append_right _ hf)) hI.backward
            hlbI le_rfl hs₂sI hsI
        · rw [List.flatten_append]
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
          congr 1
          induction Tx.ritems with
          | nil => rfl
          | cons a l ih => simp [ih]
    · -- the leaf at `y`: the tree of the leaf, then the blocks of `J`
      set Ty := (r.slParts d).vy.1.2 with hTy
      set nodes := (r.sbParts d).sL.1 with hnodes
      set J := (r.sbParts d).J with hJ
      have hTy₂ : Ty ∈ s₂.rtrees := by
        rw [hs₂t]
        refine List.mem_append_left _ (List.mem_map.mpr ⟨(r.sbParts d).vy.1, ?_, rfl⟩)
        rw [← slRrTrees_getD_y hSh, List.getD_eq_getElem _ _ (by rw [slRrTrees_length]; exact hSh.iy_lt)]
        exact List.getElem_mem _
      have hseg : r.slSegU d ++ r.slBs d = Ty.ritems ++ stretchItemsOf J := by
        rw [hsegU, (hsT hs).1, hs]; rfl
      rw [hseg]
      have hfs : ∀ f ∈ J, f.2 ∈ s₂.rtrees ∧ ∀ z ∈ f.2.contour, z.1 < (r.sbParts d).sI.2.length := by
        intro f hf
        refine ⟨hrtrees₂ f (List.mem_append_left _ hf), fun z hz => ?_⟩
        have := RTree.contour_below f.2 (Record.fine_stretch hI _ f hf).1 z hz
        rw [hmI, List.length_append]; omega
      have hRsL : ∃ more, s₂.program = (leftNodes (r.sbParts d).sI.2 (J ++ (r.sbParts d).I)).2 ++ more := by
        rw [hs₂p]; exact hRL
      obtain ⟨hJ₁, hJ₂⟩ := jBlocks_slotsTo (Cat := Cat) (n₀ := n₀) hF hBs₂ hnd₂ (r.sbParts d).I J _ hBI
        (by rw [hmI, List.length_append]; omega) hfs hRsL
      have hJ₁' : List.Forall₂ (SlotsTo Cat s₂ n₀) (jBlocksL J nodes) (ygNearL J nodes) := hJ₁
      have hJ₂' : (jBlocksL J nodes).flatten = stretchItemsOf J := hJ₂
      have hV : r.slV d = Ty.contour ++ ygNearL J nodes := by
        unfold Record.slV Record.slCntU Record.slTu₀
        rw [hs]
        simp only [↓reduceIte, closedWith, RTree.contour, RForest.contour, List.append_nil]
        rw [List.take_length_add_append]
        exact congrArg (Ty.contour ++ ·) (ygR_contour_take J (r.sbParts d).I _ nodes)
      refine ⟨(Ty.ritems.map fun it => [it]) ++ jBlocksL J nodes, ?_, ?_⟩
      · rw [hV]; exact List.rel_append (slotsTo_tree hnd₂ hTy₂ n₀) hJ₁'
      · rw [List.flatten_append, hJ₂']
        congr 1
        induction Ty.ritems with
        | nil => rfl
        | cons a l ih => simp [ih]
  obtain ⟨Bl, hF2, hflat⟩ := hblocks
  -- the readings
  set C := (r.slSegR d ++ r.slRho d).map rl with hC
  have hrd₂' : Record.faceReading (s₂.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)) =
      Bl.flatten ++ C := by
    have e₀ : r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d ++ [] =
        (r.slSegU d ++ r.slBs d) ++ (r.slSegR d ++ r.slRho d) := by simp
    have e₁ : (r.slSegU d ++ r.slBs d).map (relabel r.sbKeyBound (r.sbRrKeys d)) = r.slSegU d ++ r.slBs d :=
      Record.map_slRl_id hrlUB
    rw [hrd₂, hA0, e₀, List.map_append, e₁, hflat, hC]
  have hX2 : (if r.graph.slSide d then r.sbSide2b d false else r.slNearJ d) = [] := by
    cases hs : r.graph.slSide d
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hlen : (leftNodes (r.sbParts d).sI.2 (r.sbParts d).J).1.length =
          ((r.sbParts d).J.filter fun f => !f.1).length := (leftNodes_length _ _).2
      unfold Record.slNearJ
      rw [hsL, sbStretchNear_nodes_append _ _ _ _ hlen]
      exact sbStretchNear_nil_of_contour _ _ _ (hcontI.2 hs)
    · simp only [↓reduceIte]
      have hsI : (r.sbParts d).sI.1 = none := by
        show (stringNode r.program (stretchContour (r.sbParts d).I)).1 = none
        rw [hcontI.1 hs]; rfl
      unfold Record.sbSide2b; rw [hsI]
  have hrdB : Record.faceReading (SB.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)) =
      slFarIts (r.slBoxPs ops scale r' d N) ++ C := by
    rw [Record.slBoxRec_reading_W ops scale r r' d N hW, hC]
    unfold Record.slBoxSg Record.slBoxM
    rw [hX2]
    simp only [List.map_append, List.append_nil]
    rfl
  -- the items of `W`
  obtain ⟨Ms, hread, hMs⟩ := Record.slW_split hI hWE
  have hmemW : ∀ it ∈ Record.faceReading (r.slW d), it ∈ r.allItems := fun it hit =>
    List.mem_flatMap.mpr ⟨r.slW d, hWE.W_mem, (faceReading_mem_iff _ _).mp hit⟩
  have hMsMem : ∀ it, it ∈ r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d → it ∈ r.allItems := by
    intro it hit
    apply hmemW
    rw [hread]
    have : it ∈ Ms ++ r.slY₀ d := by rw [hMs]; exact hit
    simp only [List.mem_append] at this ⊢; tauto
  have hsplit := Record.sl_W_split hI hFS hRR hdc
  have hSR_S : ∀ it ∈ r.slSegR d ++ r.slRho d, it ∈ r.slS d := by
    intro it hit
    rcases List.mem_append.mp hit with hit | hit
    · exact Record.mem_slS_W (r := r) (d := d) hW List.mem_cons_self (List.mem_append_right _ hit)
    · unfold Record.slRho at hit
      rw [hsplit, take_two_less_sl] at hit
      obtain ⟨en, hen, hi⟩ := List.mem_flatten.mp hit
      rcases List.mem_cons.mp (List.mem_reverse.mp hen) with rfl | hen'
      · exact Record.mem_slS_W (r := r) (d := d) hW List.mem_cons_self
          (List.mem_append_left _ (List.mem_append_left _ hi))
      · exact Record.mem_slS_W (r := r) (d := d) hW (List.mem_cons_of_mem _ hen') hi
  -- the record after the box
  set PS := r.slBoxPs ops scale r' d N with hPS
  have hNV := Record.slNV_prog ops scale test hop hN
  have hPSl : PS.length = (r.slV d).length := by
    have := congrArg List.length (Record.slBoxPs_snd ops scale r r' d N)
    rw [List.length_map] at this
    rw [this]; exact slRegroupNodes_len_rn _ _
  have hF2' := List.forall₂_iff_get.mp hF2
  have hNVl : (r.slNV ops scale d N).1.length = (r.slV d).length := slRegroupNodes_len_rn _ _
  have hlB : Bl.length = (slFarIts PS).length := by rw [hF2'.1, slFarIts, List.length_map, hPSl]
  have hpSB : SB.program = s₂.program := by rw [hs₂p]; rfl
  have heSB : SB.exprs = s₂.exprs := by rw [hs₂e]; rfl
  have hcB : Record.faceContent SB (Section14Record.faceOf r (r.graph.L d)) =
      Record.faceContent s₂ (Section14Record.faceOf r (r.graph.L d)) := by
    rw [Record.slBoxRec_content_W ops scale r r' d N hW, hcon₂]
  have hiW₂ : Section14Record.faceOf r (r.graph.L d) < s₂.faces.length := by rw [hfl₂]; exact hW
  -- the keys and sides of the reading after the rotations
  have hnd : ((Bl.flatten ++ C).map fun it => (it.key, it.sideCode)).Nodup := by
    have h0 := faceReading_nodup_of_keyed F₂.keyed hiW₂
    rw [hrd₂'] at h0
    set g : ℕ × Option Bool → ℕ × ℕ := fun x => (x.1, match x.2 with
      | some false => nearSide
      | some true => farSide
      | none => readSide) with hg
    have hginj : Function.Injective g := by
      rintro ⟨a, sa⟩ ⟨b, sb⟩ hab
      simp only [hg, Prod.mk.injEq] at hab
      obtain ⟨rfl, h2⟩ := hab
      rcases sa with _ | _ | _ <;> rcases sb with _ | _ | _ <;> first | rfl | (simp [nearSide, farSide, readSide] at h2)
    have e : (Bl.flatten ++ C).map (fun it => (it.key, it.sideCode)) =
        ((Bl.flatten ++ C).map RItem.vacPair).map g := by
      rw [List.map_map]
      refine List.map_congr_left fun it _ => ?_
      rcases it with ⟨k', _ | _ | _, p'⟩ <;> rfl
    rw [e]; exact h0.map hginj
  refine faceCoverAt_blocks hpSB (f := Section14Record.faceOf r (r.graph.L d))
    (by rw [Record.slBoxRec_faces_length]; omega) hiW₂
    (by rw [hcB]; exact congrFun (nodeTagged_congr (Cat := Cat) (K := K) hpSB heSB) _)
    (by rw [hcB, exprLegs_congr_wlp hpSB heSB]) (Bl := Bl) (A := slFarIts PS) (C := C)
    hrd₂' hrdB hlB ?_ hnd (n₀ := n₀) ?_ ?_ ?_ (F₂.cover _ hiW₂)
  · -- the letters of the blocks
    intro j hj hj'
    have hS := (hF2'.2 j hj (by rw [← hF2'.1]; exact hj)).2
    simp only [List.get_eq_getElem] at hS
    rw [hS, hs₂p]
    have hjV : j < (r.slV d).length := by rw [← hF2'.1]; exact hj
    have hjP : j < PS.length := by rw [hPSl]; exact hjV
    have hnode : (slFarIts PS)[j].node = (r.slNV ops scale d N).1[j]'(by
        rw [hNVl]; exact hjV) := by
      simp only [slFarIts, List.getElem_map]
      have := congrArg (fun l => l[j]?) (Record.slBoxPs_snd ops scale r r' d N)
      have hjN : j < (r.slNV ops scale d N).1.length := by rw [hNVl]; exact hjV
      rw [List.getElem?_map, List.getElem?_eq_getElem hjP, Option.map_some, List.getElem?_eq_getElem hjN] at this
      exact Option.some.inj this
    have hVB : ∀ z ∈ r.slV d, z.1 < (r.slBoxR ops scale d N).1.program.length := fun z hz => by
      obtain ⟨-, hc₀, -, -, -⟩ := h.tu₀_facts
      have := hc₀ z (List.mem_of_mem_take hz)
      have := Record.slBoxR_prog_ge ops scale r d N
      omega
    have hw := Record.slNV_words ops scale r r' d N hVB hNV
    have hwj := congrArg (fun l => l[j]?) hw
    simp only [List.getElem?_map] at hwj
    rw [List.getElem?_eq_getElem (by rw [hNVl]; exact hjV), List.getElem?_eq_getElem hjV] at hwj
    have hwj' := Option.some.inj hwj
    show (Cat.flatW (s₂.program.word _)).length = _
    rw [hs₂p, hnode, hwj', flatW_dual_length_sl]
  · -- the new nodes
    intro q hq hq' hpos B hB
    exact hno₂ q hq (by rw [← hs₂p]; exact hq') hpos B hB
  · -- the blocks
    intro j hj hj' i hi q sd hq hs
    have hk := (hF2'.2 j hj (by rw [← hF2'.1]; exact hj)).1 i (by simpa using hi) q sd hq (by simpa using hs)
    simp only [List.get_eq_getElem] at hk
    rw [hs₂p] at hk
    have hjV : j < (r.slV d).length := by rw [← hF2'.1]; exact hj
    have hjP : j < PS.length := by rw [hPSl]; exact hjV
    have hqB : q < (r.slBoxR ops scale d N).1.program.length := by
      have := Record.slBoxR_prog_ge ops scale r d N
      obtain ⟨m, hm⟩ := Record.slProgram_extends hI d
      have : r.program.length ≤ (r.slProgram d).length := by rw [hm, List.length_append]; omega
      omega
    have := Record.slBoxRec_far_sideOcc (Cat := Cat) ops scale r r' d N hF hI'.backward hndB hNV hjP hjV hqB hk
    simpa [slFarIts, RItem.sideCode, farSide] using this
  · -- the white corner of the hub and the rest: old items of trees kept by the box
    intro it hit q sd _ hs
    rw [hC] at hit
    obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
    have hall : it₀ ∈ r.allItems := by
      refine hMsMem it₀ ?_
      rcases List.mem_append.mp hit₀ with h1 | h1
      · exact List.mem_append_left _ (List.mem_append_right _ h1)
      · exact List.mem_append_right _ h1
    have hag := (Record.slBox_sideAgree ops scale hde hu hI hA hfin r' N hs₂tr hs₂p hP (hSR_S it₀ hit₀) hall).1
    exact (Record.SideAgree.sideOcc (Cat := Cat) hag q ((relabel r.sbKeyBound (r.sbRrKeys d) it₀).sideCode) sd).mpr hs

end Holds

end SymPlGH.Paper.Section14Record
