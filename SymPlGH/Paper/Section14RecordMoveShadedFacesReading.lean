module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesInnerW
public import SymPlGH.Paper.Section14RecordMoveShadedTreesYg
public import SymPlGH.Paper.Section14RecordMoveShadedTreesXg

/-!
# The reading of the merged face before the normal forms (proof of Lemma 14.23)

The reading of the merged face before the normal forms (`Record.sbReading₀`) is, dart by dart against the walk: the
entries of the run of the second face, the entry of `w₂` with the graft at `Q_y` and the corner of `y` from the first
face, the entries of the run of the first face, the entry of `w₁` with the graft at `P_x` and the corner of `x` from
the second face (`sbReading₀_eq`). Its legs are those of the reading of the merged face of the state
(`sbReading₀_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The entries of a face read against the walk**: the last entry, the middle ones read backwards, the first. -/
theorem reverse_flatten_ends {α : Type} (en : List (List α)) (h : 2 ≤ en.length) :
    en.reverse.flatten = en.getLastD [] ++ ((en.drop 1).dropLast).reverse.flatten ++ en.headD [] := by
  obtain ⟨a, rest, rfl⟩ : ∃ a rest, en = a :: rest := by
    cases en with
    | nil => simp at h
    | cons a rest => exact ⟨a, rest, rfl⟩
  have hne : rest ≠ [] := by rintro rfl; simp at h
  obtain ⟨m, z, hz⟩ := List.eq_nil_or_concat rest |>.resolve_left hne
  subst hz
  simp [List.getLastD, List.getLast?_append]

/-- The reading of the merged face before the normal forms, dart by dart. -/
theorem sbReading₀_eq (r : Record) (d : ℕ) :
    r.sbReading₀ d =
      (((r.sbG₂ d).2.1.drop 1).dropLast.reverse.map fun e => e.map (r.sbRR d)).flatten ++ (r.sbE₂' d).map (r.sbRR d) ++
        ((((r.sbG₁ d).2.1.drop 1).dropLast.reverse.map fun e => e.map (r.sbRR d)).flatten ++
          (r.sbE₁' d).map (r.sbRR d)) := by
  simp [Record.sbReading₀, Record.faceReading, List.map_reverse, List.reverse_append, List.flatten_append]

theorem getLastD_rotate_idx {α : Type} (L : List α) (i : ℕ) (hi : i < L.length) (dflt : α) :
    (L.rotate (i + 1)).getLastD dflt = L[i] := by
  have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [List.getLastD_eq_getLast?, getLast?_rotate L hne,
    show (L.length - 1 + (i + 1)) % L.length = i by
      rw [show L.length - 1 + (i + 1) = i + L.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi],
    List.getElem?_eq_getElem hi]
  rfl

section White

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **The reading of a white face listed to end at a dart, by its parts**: the items of the stretch on the edge of the
dart, the rest of its entry, the entries of the run read backwards, the entry of the first dart. -/
theorem white_block (hd : DenotesE Kt K r nm e st) (hI : RunInv K r) {w : WRec Dt} (hw : w ∈ st.whites)
    {Wds : List Dt} (hW : ∃ j, Wds = w.ds.rotate j) {x : Dt} (hx : Wds.getLast? = some x) (h2 : 2 ≤ Wds.length) :
    readingLegs r.program nm (r.stretchItems (e (st.S.right x)).val) ++
      readingLegs r.program nm (((endAt r.program (r.faces.getD (faceOf r (e x).val) ([], [], 0)) (e x).val).2.1.getLastD
        []).drop (r.stretchItems (e (st.S.right x)).val).length) ++
      readingLegs r.program nm ((((endAt r.program (r.faces.getD (faceOf r (e x).val) ([], [], 0)) (e x).val).2.1.drop
        1).dropLast).reverse.flatten) ++
      readingLegs r.program nm ((endAt r.program (r.faces.getD (faceOf r (e x).val) ([], [], 0)) (e x).val).2.1.headD [])
        = itemLegs (st.deco.reading Wds) := by
  obtain ⟨hf, hlegs, -⟩ := white_endAt hd hI hw hW hx
  set f := r.faces.getD (faceOf r (e x).val) ([], [], 0) with hfdef
  set g := endAt r.program f (e x).val
  obtain ⟨f', hf', hm⟩ := face_of_white hd hw
  have hxw : x ∈ w.ds := by
    obtain ⟨j, rfl⟩ := hW
    exact List.mem_rotate.mp (List.mem_of_getLast? hx)
  have hxi : (e x).val ∈ f'.1 := by
    obtain ⟨-, j', t, hds, -, -⟩ := hm
    rw [hds, List.mem_rotate] at hxw
    exact mem_face_of_dartsOf e hxw
  have hff : f = f' := (faceOf_getD hI.facesNodup.1 hf' hxi).1
  rw [← hff] at hxi hm
  have hlen : f.2.1.length = f.1.length := hI.facesNodup.2.2 f hf
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hndf : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
  obtain ⟨hD, -⟩ := dartsOf_endAt hm hlt hndf hlen r.program (by obtain ⟨j, rfl⟩ := hW; exact ⟨j, rfl⟩) hx
  have hgl : g.2.1.length = Wds.length := by
    have := congrArg List.length hD
    have hl2 : (dartsOf e (endAt r.program f (e x).val).1).length = f.1.length := by
      show (dartsOf e (f.1.rotate _)).length = _
      rw [length_dartsOf e _ (fun i hi => hlt i (List.mem_rotate.mp hi)), List.length_rotate]
    show (f.2.1.rotate _).length = _
    rw [List.length_rotate, hlen, ← hl2, this]
  have hidx : f.1.idxOf (e x).val < f.1.length := List.idxOf_lt_length_of_mem hxi
  -- the stretch at the front of the last entry
  have hlast : g.2.1.getLastD [] = f.2.1[f.1.idxOf (e x).val]'(by omega) :=
    getLastD_rotate_idx f.2.1 _ (by omega) []
  have hpre := hI.entriesStart f hf (f.1[f.1.idxOf (e x).val], f.2.1[f.1.idxOf (e x).val]'(by omega)) (by
    rw [List.mem_iff_getElem]
    exact ⟨f.1.idxOf (e x).val, by simp; omega, by simp⟩)
  simp only [List.getElem_idxOf] at hpre
  have hR : r.graph.right.getD (e x).val 0 = (e (st.S.right x)).val := (hd.2.1.2.1 x).symm
  rw [hR] at hpre
  obtain ⟨rest, hrest⟩ := hpre
  have hsplit : g.2.1.getLastD [] = r.stretchItems (e (st.S.right x)).val ++
      (g.2.1.getLastD []).drop (r.stretchItems (e (st.S.right x)).val).length := by
    rw [hlast, ← hrest, List.drop_left]
  rw [← hlegs]
  simp only [Record.faceReading]
  rw [reverse_flatten_ends g.2.1 (by omega)]
  conv_rhs => rw [hsplit]
  simp only [readingLegs_append, List.append_assoc]

/-- **The last entry of a white face listed to end at a dart starts with the stretch of the edge of the dart.** -/
theorem white_last_prefix (hd : DenotesE Kt K r nm e st) (hI : RunInv K r) {w : WRec Dt} (hw : w ∈ st.whites)
    {x : Dt} (hxw : x ∈ w.ds) :
    r.stretchItems (e (st.S.right x)).val <+:
      (endAt r.program (r.faces.getD (faceOf r (e x).val) ([], [], 0)) (e x).val).2.1.getLastD [] := by
  obtain ⟨f', hf', hm⟩ := face_of_white hd hw
  have hxi : (e x).val ∈ f'.1 := by
    obtain ⟨-, j', t, hds, -, -⟩ := hm
    rw [hds, List.mem_rotate] at hxw
    exact mem_face_of_dartsOf e hxw
  obtain ⟨hff, -⟩ := faceOf_getD hI.facesNodup.1 hf' hxi
  rw [hff]
  have hlen : f'.2.1.length = f'.1.length := hI.facesNodup.2.2 f' hf'
  have hidx : f'.1.idxOf (e x).val < f'.1.length := List.idxOf_lt_length_of_mem hxi
  have hlast : (endAt r.program f' (e x).val).2.1.getLastD [] = f'.2.1[f'.1.idxOf (e x).val]'(by omega) :=
    getLastD_rotate_idx f'.2.1 _ (by omega) []
  have hpre := hI.entriesStart f' hf' (f'.1[f'.1.idxOf (e x).val], f'.2.1[f'.1.idxOf (e x).val]'(by omega)) (by
    rw [List.mem_iff_getElem]
    exact ⟨f'.1.idxOf (e x).val, by simp; omega, by simp⟩)
  simp only [List.getElem_idxOf] at hpre
  rw [hlast, show (e (st.S.right x)).val = r.graph.right.getD (e x).val 0 from hd.2.1.2.1 x]
  exact hpre

end White

/-! ## The legs of the grafts -/

theorem itemLegs_flatMap_cexp (ws : WordProgram) (nm : Naming) : ∀ L : List (RItem ⊕ ℕ),
    itemLegs (L.flatMap (cexp ws nm)) = readingLegs ws nm (L.filterMap Sum.getLeft?)
  | [] => rfl
  | .inl it :: L => by
    rw [List.flatMap_cons, Decision.Even.Open.itemLegs_append, cexp_inl, itemLegs_map_inl, itemLegs_flatMap_cexp ws nm L]
    simp [readingLegs]
  | .inr c :: L => by
    rw [List.flatMap_cons, Decision.Even.Open.itemLegs_append, itemLegs_flatMap_cexp ws nm L]
    simp [cexp, itemLegs, List.filterMap_cons]

/-- **The items of a tree of the record read the legs of its tree of the diagram.** -/
theorem readingLegs_ritems (ws : WordProgram) (nm : Naming) (t : RTree) (h : t.ReadoutsFit ws) :
    readingLegs ws nm t.ritems = itemLegs (t.toCTree ws nm).items := by
  rw [RTree.items_toCTree ws nm t h, itemLegs_flatMap_cexp, RTree.ritems_eq]

/-- A tree with the structure of a tree that cleans like another has the items of the other. -/
theorem items_of_merged_clean {t S T : CTree} (h : CTree.Merged t S) (hS : S.clean = T.clean) :
    t.items = T.items := by
  have := (h.agrees ⟨0, fun _ => 0, fun _ _ _ _ _ _ => 0, fun _ _ => [], fun _ _ _ _ => 0, 0⟩ false).1
  rw [← this, ← CTree.items_clean S, hS, CTree.items_clean]

/-! ## The last entry of a face listed to end at a dart -/

theorem forall₂_getLast {α β : Type} {R : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
    ∀ (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), R (l₁.getLast h₁) (l₂.getLast h₂)
  | [], _, .nil, h₁, _ => absurd rfl h₁
  | [a], [b], .cons hab .nil, _, _ => hab
  | a :: a' :: l₁, b :: b' :: l₂, .cons _ h, _, _ => by
    simpa using forall₂_getLast h (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
  | [_], _ :: _ :: _, .cons _ h, _, _ => by cases h
  | _ :: _ :: _, [_], .cons _ h, _, _ => by cases h

section Last

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **The last entry of a white face listed to end at a dart** reads the fringe of the edge of that dart and the
white corner before it. -/
theorem white_last (hd : DenotesE Kt K r nm e st) (hI : RunInv K r) {w : WRec Dt} (hw : w ∈ st.whites)
    {A : List Dt} {x : Dt} (hW : ∃ j, A ++ [x] = w.ds.rotate j) (hA : A ≠ [])
    (hcyc : facePerm st.S (A.getLast hA) = x) :
    readingLegs r.program nm ((endAt r.program (r.faces.getD (faceOf r (e x).val) ([], [], 0)) (e x).val).2.1.getLastD
      []) = st.deco.fringeLegs (st.S.right x) ++ itemLegs (st.seg (st.S.left⁻¹ x)) := by
  obtain ⟨f', hf', hm⟩ := face_of_white hd hw
  have hxw : x ∈ w.ds := by
    obtain ⟨j, hj⟩ := hW
    exact List.mem_rotate.mp (hj ▸ List.mem_append_right _ (List.mem_singleton_self x))
  have hxi : (e x).val ∈ f'.1 := by
    obtain ⟨-, j', t, hds, -, -⟩ := hm
    rw [hds, List.mem_rotate] at hxw
    exact mem_face_of_dartsOf e hxw
  obtain ⟨hff, -⟩ := faceOf_getD hI.facesNodup.1 hf' hxi
  rw [hff]
  have hlen : f'.2.1.length = f'.1.length := hI.facesNodup.2.2 f' hf'
  have hlt : ∀ i ∈ f'.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f' hf' i hi
  have hndf : f'.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f' hf'
  obtain ⟨-, hent⟩ := dartsOf_endAt hm hlt hndf hlen r.program (Wds := A ++ [x]) (x := x)
    (by obtain ⟨j, hj⟩ := hW; exact ⟨j, hj⟩) (by simp)
  have hne₂ : (endAt r.program f' (e x).val).2.1 ≠ [] := by
    intro h0
    have := hent.length_eq
    rw [h0] at this
    simp at this
  have hz : (A ++ [x]).zip ((A ++ [x]).rotate ((A ++ [x]).length - 1)) ≠ [] := by
    intro h0; have := congrArg List.length h0; simp at this
  have hl := forall₂_getLast hent hz hne₂
  have hr := rotate_length_sub_one (A ++ [x]) x (by simp)
  rw [List.dropLast_concat] at hr
  have hzl : ((A ++ [x]).zip ((A ++ [x]).rotate ((A ++ [x]).length - 1))).getLast hz = (x, A.getLast hA) := by
    rw [List.getLast_eq_getElem]
    simp only [List.getElem_zip]
    congr 1
    · simp
    · simp only [hr, List.length_zip, List.length_rotate, min_self, List.length_append, List.length_singleton]
      rw [List.getLast_eq_getElem]
      cases A with
      | nil => exact absurd rfl hA
      | cons a A' => simp
  rw [hzl] at hl
  simp only at hl
  have hgl : (endAt r.program f' (e x).val).2.1.getLastD [] = (endAt r.program f' (e x).val).2.1.getLast hne₂ := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast hne₂]; rfl
  rw [hgl]
  have e₁ : st.frame.dc.entry x (A.getLast hA) = (st.deco.fringeLegs (st.S.right x)).map Sum.inl ++
      st.seg (st.S.left⁻¹ x) := by
    show (st.deco.fringeLegs (st.deco.right x)).map Sum.inl ++ st.deco.seg (st.deco.right (A.getLast hA)) = _
    have hr : st.S.right (A.getLast hA) = st.S.left⁻¹ x := by
      rw [← hcyc]; show _ = st.S.left⁻¹ (st.S.left (st.S.right _)); simp
    show _ ++ st.seg (st.S.right (A.getLast hA)) = _
    rw [hr]
    rfl
  rw [e₁] at hl
  have := congrArg itemLegs hl
  rw [Decision.Even.Open.itemLegs_append, itemLegs_map_inl, itemLegs_map_inl] at this
  exact this.symm

end Last

/-! ## The legs of the reading before the normal forms -/

/-- The parts of the reading of the merged face before the normal forms, as legs. -/
theorem sbReading₀_legs_parts (r : Record) (d : ℕ) (ws : WordProgram) (nm : Naming) :
    readingLegs ws nm (r.sbReading₀ d) =
      readingLegs ws nm ((((r.sbG₂ d).2.1.drop 1).dropLast.reverse.flatten).map (r.sbRR d)) ++
      readingLegs ws nm (((r.sbG₂ d).2.1.headD []).map (r.sbRR d)) ++
      readingLegs ws nm ((r.sbParts d).yg.ritems.map (r.sbRR d)) ++
      readingLegs ws nm ((((r.sbG₁ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).I).length).map (r.sbRR d)) ++
      readingLegs ws nm ((((r.sbG₁ d).2.1.drop 1).dropLast.reverse.flatten).map (r.sbRR d)) ++
      readingLegs ws nm (((r.sbG₁ d).2.1.headD []).map (r.sbRR d)) ++
      readingLegs ws nm ((r.sbParts d).xg.ritems.map (r.sbRR d)) ++
      readingLegs ws nm ((((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length).map (r.sbRR d)) := by
  rw [sbReading₀_eq]
  simp only [Record.sbE₁', Record.sbE₂', List.map_append, readingLegs_append, List.map_flatten, List.map_reverse,
    List.append_assoc]

/-! ## The opposite faces, by their parts -/

section Blocks

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c : D}

/-- **The parts of the opposite faces in the merged reading**, both opposite faces inner: the rest of the entry of
`Q_y` after the stretch of `I`, the run of the first face and the entry of `w₁` read the legs `A₁` of the state; the run
of the second face and the entry of `w₂` read `A₂`; the rest of the entry of `P_x` after the stretch of `J` reads the
old corner of `x` in `W₂`. -/
theorem sb_W_blocks (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (move₁ : BigonAt ((st.liftAt c).bbNorm e₀).S ((st.liftAt c).bbNorm e₀).OuterP pl.e₁)
    (fresh : BBFresh Kt ((st.liftAt c).bbNorm e₀) pl) (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) :
    readingLegs r.program nm (((r.sbG₁ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).I).length) ++
        readingLegs r.program nm (((r.sbG₁ d).2.1.drop 1).dropLast.reverse.flatten) ++
        readingLegs r.program nm ((r.sbG₁ d).2.1.headD []) = ((st.liftAt c).bbNorm e₀).bbA₁ pl ∧
      readingLegs r.program nm (((r.sbG₂ d).2.1.drop 1).dropLast.reverse.flatten) ++
        readingLegs r.program nm ((r.sbG₂ d).2.1.headD []) = ((st.liftAt c).bbNorm e₀).bbA₂ pl ∧
      readingLegs r.program nm (((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length) =
        itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl)) := by
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  have hSS : S₀.S = st.S := rfl
  have hinv : ∀ x, st.S.right (st.S.right x) = x := st.C.pairInvolutive
  obtain ⟨⟨w₁, hw₁, j₁, hW₁, -⟩, ⟨w₂, hw₂, j₂, hW₂, -⟩⟩ := bbW_link hu hp spot e₀ dat
  obtain ⟨hr₁, hr₂, -⟩ := dat.readings inv₁ move₁ fresh
  -- the darts at the ends
  have hx₁ : S₀.bbRe₁ pl = st.S.right e₀ := by show S₀.S.right pl.e₁ = _; rw [he]; rfl
  have hx₂ : S₀.bbRe₂ pl = st.S.right (facePerm st.S e₀) := by
    show S₀.S.right (facePerm S₀.S pl.e₁) = _; rw [he]; rfl
  have hRx : ∀ z, (e (st.S.right z)).val = r.graph.R (e z).val := fun z => hd.2.1.2.1 z
  have hFx : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z).val := sb_enum_face hd.2.1.1 hd.2.1.2.1
  have hQ : (e (S₀.bbRe₁ pl)).val = r.graph.sbQ d := by rw [hx₁, hRx, he₀]; rfl
  have hP : (e (S₀.bbRe₂ pl)).val = r.graph.sbP d := by rw [hx₂, hRx, hFx, he₀]; rfl
  have hG₁ : r.sbG₁ d = endAt r.program (r.faces.getD (faceOf r (e (S₀.bbRe₁ pl)).val) ([], [], 0))
      (e (S₀.bbRe₁ pl)).val := by rw [hQ]; rfl
  have hG₂ : r.sbG₂ d = endAt r.program (r.faces.getD (faceOf r (e (S₀.bbRe₂ pl)).val) ([], [], 0))
      (e (S₀.bbRe₂ pl)).val := by rw [hP]; rfl
  -- the lift does not change the readings of inner faces
  have hlift : ∀ {w : WRec D}, w ∈ st.whites → ∀ {L : List D}, (∃ j, L = w.ds.rotate j) →
      S₀.deco.reading L = st.deco.reading L := by
    intro w hw L hL
    show (st.liftAt c).deco.reading L = _
    rw [OState.liftAt_deco]
    obtain ⟨j, rfl⟩ := hL
    exact st.deco.reading_withSeg_of_not c _ fun w' hw' => spot.inner_not hu hp hw w' (List.mem_rotate.mp hw')
  -- the stretches
  have hI' : r.stretchItems (e (st.S.right (S₀.bbRe₁ pl))).val = stretchItemsOf (r.sbParts d).I := by
    rw [hx₁, hinv, he₀]; rfl
  have hJ' : r.stretchItems (e (st.S.right (S₀.bbRe₂ pl))).val = stretchItemsOf (r.sbParts d).J := by
    rw [hx₂, hinv, hFx, he₀]; rfl
  have hfI : readingLegs r.program nm (stretchItemsOf (r.sbParts d).I) = intervalLegs (S₀.bbI pl) := by
    rw [← hI', ← fringe_legs hd hs, hx₁, hinv, ← he]; rfl
  have hfJ : readingLegs r.program nm (stretchItemsOf (r.sbParts d).J) = intervalLegs (S₀.bbJ pl) := by
    rw [← hJ', ← fringe_legs hd hs, hx₂, hinv, ← he]; rfl
  -- the first face
  have b₁ := white_block hd hI hw₁ ⟨j₁, hW₁⟩ (x := S₀.bbRe₁ pl)
    (by simpa using List.getLast?_concat (l := pl.w₁ :: pl.L₁) (a := S₀.bbRe₁ pl)) (by simp)
  rw [hI', ← hlift hw₁ ⟨j₁, hW₁⟩, ← hG₁, hr₁, hfI, List.append_assoc, List.append_assoc] at b₁
  -- the second face
  have b₂ := white_block hd hI hw₂ ⟨j₂, hW₂⟩ (x := S₀.bbRe₂ pl)
    (by simpa using List.getLast?_concat (l := pl.w₂ :: pl.L₂) (a := S₀.bbRe₂ pl)) (by simp)
  rw [hJ', ← hlift hw₂ ⟨j₂, hW₂⟩, ← hG₂, hr₂, hfJ, List.append_assoc, List.append_assoc] at b₂
  have hcyc₂ := (inv₁.records.whiteCycle _ dat.memW₂).1
  have hlast := white_last hd hI hw₂ (A := pl.w₂ :: pl.L₂) (x := S₀.bbRe₂ pl) ⟨j₂, hW₂⟩ (List.cons_ne_nil _ _)
    (by exact hcyc₂.run_last)
  rw [← hG₂] at hlast
  -- the stretch at the front of the last entry of the second face
  obtain ⟨f₂, hf₂, -⟩ := face_of_white hd hw₂
  have hpre₂ : stretchItemsOf (r.sbParts d).J <+: (r.sbG₂ d).2.1.getLastD [] := by
    rw [← hJ', hG₂]
    exact white_last_prefix hd hI hw₂ (List.mem_rotate.mp (hW₂ ▸ List.mem_append_right _ (List.mem_singleton_self _)))
  obtain ⟨rest₂, hrest₂⟩ := hpre₂
  have hc₂ : st.S.left⁻¹ (S₀.bbRe₂ pl) = S₀.bbH₂ pl := rfl
  have hseg : st.seg (S₀.bbH₂ pl) = S₀.seg (S₀.bbH₂ pl) := by
    have hprev : (pl.w₂ :: pl.L₂).getLast (List.cons_ne_nil _ _) ∈ w₂.ds := by
      refine List.mem_rotate.mp (hW₂ ▸ List.mem_append_left _ (List.getLast_mem _))
    have hr : st.S.right ((pl.w₂ :: pl.L₂).getLast (List.cons_ne_nil _ _)) = S₀.bbH₂ pl := by
      have := hcyc₂.run_last
      show _ = st.S.left⁻¹ (S₀.bbRe₂ pl)
      rw [← this]
      show _ = st.S.left⁻¹ (st.S.left (st.S.right _))
      simp
    have hne : S₀.bbH₂ pl ≠ c := by
      rw [← hr]; exact spot.inner_not hu hp hw₂ _ hprev
    show st.seg _ = (st.liftSeg c) _
    unfold OState.liftSeg
    rw [Function.update_of_ne hne]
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

/-! ## Old items after the move -/

theorem sbσ_fix_of (r : Record) (d : ℕ) (nm : Naming) (zpy zLx : List ℕ) {n : ℕ}
    (hn : n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) : sbσ r d nm zpy zLx n = n := by
  have h₁ : n ∉ stretchLegs r.program nm (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1) := by
    intro hm
    obtain ⟨f, hf, hm⟩ := List.mem_flatMap.mp hm
    exact hn (List.mem_flatMap.mpr ⟨f, (List.mem_filter.mp hf).1, hm⟩)
  have h₂ : n ∉ stretchLegs r.program nm (r.sbParts d).I := by
    intro hm
    obtain ⟨f, hf, hm⟩ := List.mem_flatMap.mp hm
    exact hn (List.mem_flatMap.mpr ⟨f, List.mem_append_right _ hf, hm⟩)
  simp only [sbσ, sbRename, h₁, if_false]
  exact renameTo_not_mem_sb h₂

theorem key_lt_of_allItems {r : Record} {it : RItem} (h : it ∈ r.allItems) : it.key < r.sbKeyBound := by
  have := le_foldr_max_sh ((r.trees.flatMap RTree.keys) ++ (r.allItems.map RItem.key)) it.key
    (List.mem_append_right _ (List.mem_map_of_mem h))
  unfold Record.sbKeyBound
  omega

theorem sb_node_lt_of_allItems {K : RecordKit} {r : Record} (hI : RunInv K r) {it : RItem} (h : it ∈ r.allItems) :
    it.node < r.program.length := by
  obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it h)
  rw [RTree.ritems_eq] at hit
  obtain ⟨y, hy, hy'⟩ := List.mem_filterMap.mp hit
  rcases y with it' | c
  · simp only [Sum.getLeft?_inl, Option.some.injEq] at hy'
    subst hy'
    exact (RTree.citems_facts t (hI.treesBelow t ht) _ hy).2
  · simp at hy'

/-- **Old items re-keyed after the move read their old legs**, when their legs are not legs of the hanging trees of the
bigon. -/
theorem sb_old_legs {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ) (nm : Naming) (zpx zpy zLx zLy : List ℕ)
    (l : List RItem) (hl : ∀ it ∈ l, it ∈ r.allItems)
    (hσ : ∀ n ∈ readingLegs r.program nm l, n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) :
    readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) (l.map (r.sbRR d)) = readingLegs r.program nm l :=
  Record.sb_rr_legs hI d nm zpx zpy zLx zLy l (fun it h => key_lt_of_allItems (hl it h))
    (fun it h => sb_node_lt_of_allItems hI (hl it h)) (fun n hn => sbσ_fix_of r d nm zpy zLx (hσ n hn))

/-! ## The items of the grafts -/

theorem RForest.ritems_ofListS : ∀ ts : List RTree, (RForest.ofListS ts).ritems = ts.flatMap RTree.ritems
  | [] => rfl
  | t :: ts => by simp [RForest.ofListS, RForest.ritems, RForest.ritems_ofListS ts]

theorem RTree.ritems_key (t : RTree) (it : RItem) (h : it ∈ t.ritems) : it.key ∈ t.keys := by
  rw [RTree.ritems_eq] at h
  obtain ⟨y, hy, hy'⟩ := List.mem_filterMap.mp h
  rcases y with it' | c
  · simp only [Sum.getLeft?_inl, Option.some.injEq] at hy'
    subst hy'
    exact RTree.citems_key t _ hy
  · simp at hy'

/-- The items of the graft at `Q_y`: of its crossings, or of the trees of the stretches. -/
theorem ygR_items_key : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    ∀ it ∈ (ygR fs keys nodes).ritems, it.key ∈ keys ∨ it.key = 0 ∨ ∃ f ∈ fs, it.key ∈ f.2.keys
  | [], _, _, it, h => by simp [ygR, RTree.ritems, RForest.ritems] at h
  | f :: fs, keys, nodes, it, h => by
    by_cases h1 : f.1 = true
    · simp only [ygR, h1, ite_true, RTree.ritems, RForest.ritems, List.append_nil, List.mem_append] at h
      rcases h with h | h
      · exact .inr (.inr ⟨f, List.mem_cons_self, RTree.ritems_key f.2 it h⟩)
      · rcases ygR_items_key fs keys nodes it h with h | h | ⟨g, hg, hk⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨g, List.mem_cons_of_mem _ hg, hk⟩)
    · have h1' : f.1 = false := by simpa using h1
      simp only [ygR, h1', Bool.false_eq_true, ite_false] at h
      have tl : ∀ it ∈ (ygR fs keys.tail nodes.tail).ritems, it.key ∈ keys ∨ it.key = 0 ∨
          ∃ g ∈ f :: fs, it.key ∈ g.2.keys := by
        intro it h
        rcases ygR_items_key fs keys.tail nodes.tail it h with h | h | ⟨g, hg, hk⟩
        · exact .inl (List.mem_of_mem_tail h)
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨g, List.mem_cons_of_mem _ hg, hk⟩)
      split at h
      · simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
        rcases h with h | h | h
        · rw [h]
          cases keys with
          | nil => exact .inr (.inl rfl)
          | cons k ks => exact .inl List.mem_cons_self
        · exact tl it h
        · rw [h]
          cases keys with
          | nil => exact .inr (.inl rfl)
          | cons k ks => exact .inl List.mem_cons_self
      · exact tl it h

/-- The items of the graft at `P_x`: of its crossing, or of the trees of the stretches. -/
theorem xgR_items_key (key : ℕ) (p : Option ℕ) (fs : List (Bool × RTree)) :
    ∀ it ∈ (xgR key p fs).ritems, it.key = key ∨ ∃ f ∈ fs, it.key ∈ f.2.keys := by
  have hl : ∀ it ∈ (RTree.equality (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd))).ritems,
      ∃ f ∈ fs, it.key ∈ f.2.keys := by
    intro it h
    simp only [RTree.ritems, RForest.ritems_ofListS, List.mem_flatMap, List.mem_map, List.mem_filter] at h
    obtain ⟨t, ⟨f, ⟨hf, -⟩, rfl⟩, hit⟩ := h
    exact ⟨f, hf, RTree.ritems_key f.2 it hit⟩
  cases p with
  | none => exact fun it h => .inr (hl it h)
  | some P =>
    intro it h
    simp only [xgR, RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · rw [h]; exact .inl rfl
    · exact .inr (hl it h)
    · rw [h]; exact .inl rfl

/-- The items of the graft at `Q_y` with enough keys: of its crossings, or of the trees of the stretches. -/
theorem ygR_items_key' : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    (fs.filter fun f => !f.1).length ≤ keys.length →
    ∀ it ∈ (ygR fs keys nodes).ritems, it.key ∈ keys ∨ ∃ f ∈ fs, it.key ∈ f.2.keys
  | [], _, _, _, it, h => by simp [ygR, RTree.ritems, RForest.ritems] at h
  | f :: fs, keys, nodes, hk, it, h => by
    by_cases h1 : f.1 = true
    · simp only [ygR, h1, ite_true, RTree.ritems, RForest.ritems, List.append_nil, List.mem_append] at h
      have hk' : (fs.filter fun f => !f.1).length ≤ keys.length := by
        simpa [List.filter_cons, h1] using hk
      rcases h with h | h
      · exact .inr ⟨f, List.mem_cons_self, RTree.ritems_key f.2 it h⟩
      · rcases ygR_items_key' fs keys nodes hk' it h with h | ⟨g, hg, hk⟩
        · exact .inl h
        · exact .inr ⟨g, List.mem_cons_of_mem _ hg, hk⟩
    · have h1' : f.1 = false := by simpa using h1
      have hk' : (fs.filter fun f => !f.1).length + 1 ≤ keys.length := by
        simpa [List.filter_cons, h1'] using hk
      obtain ⟨k, ks, rfl⟩ : ∃ k ks, keys = k :: ks := by
        cases keys with
        | nil => simp at hk'
        | cons k ks => exact ⟨k, ks, rfl⟩
      simp only [ygR, h1', Bool.false_eq_true, ite_false, List.headD_cons, List.tail_cons] at h
      have tl : ∀ it ∈ (ygR fs ks nodes.tail).ritems, it.key ∈ k :: ks ∨ ∃ g ∈ f :: fs, it.key ∈ g.2.keys := by
        intro it h
        rcases ygR_items_key' fs ks nodes.tail (by simp at hk'; omega) it h with h | ⟨g, hg, hk⟩
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr ⟨g, List.mem_cons_of_mem _ hg, hk⟩
      split at h
      · simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
        rcases h with h | h | h
        · rw [h]; exact .inl List.mem_cons_self
        · exact tl it h
        · rw [h]; exact .inl List.mem_cons_self
      · exact tl it h

/-- Items read the same legs under two namings and programs that agree at their keys and nodes. -/
theorem readingLegs_congr {ws ws' : WordProgram} {nm nm' : Naming} (l : List RItem)
    (h : ∀ it ∈ l, nm' it.key = nm it.key ∧ ws'.word it.node = ws.word it.node) :
    readingLegs ws' nm' l = readingLegs ws nm l := by
  simp only [readingLegs]
  exact List.flatMap_congr fun it hit => RItem.legs_congr it (h it hit).1 (h it hit).2

/-- The keys of a hanging tree are not keys of a vertex tree. -/
theorem hang_vertex_keys {K : RecordKit} {r : Record} (hI : RunInv K r) {t u : RTree}
    (ht : t ∈ r.vertexTrees.map Prod.snd) (hu : u ∈ r.stretches.flatMap fun s => s.2.map Prod.snd) :
    ∀ κ ∈ u.keys, κ ∉ t.keys := by
  intro κ hκu hκt
  have hnd := hI.keysNodup
  simp only [Record.rtrees, List.flatMap_append, List.nodup_append] at hnd
  exact hnd.2.2 κ (List.mem_flatMap.mpr ⟨t, ht, hκt⟩) κ (List.mem_flatMap.mpr ⟨u, hu, hκu⟩) rfl

theorem RTree.Fine.ritems {ws : WordProgram} {B : ℕ} {t : RTree} (h : t.Fine ws B) :
    ∀ it ∈ t.ritems, it.key < B ∧ it.node < ws.length := by
  intro it hit
  refine ⟨h.2.1 _ (RTree.ritems_key t it hit), ?_⟩
  rw [RTree.ritems_eq] at hit
  obtain ⟨y, hy, hy'⟩ := List.mem_filterMap.mp hit
  rcases y with it' | c
  · simp only [Sum.getLeft?_inl, Option.some.injEq] at hy'
    subst hy'
    exact (RTree.citems_facts t h.1 _ hy).2
  · simp at hy'

theorem Record.mem_stretchTrees_lookup (r : Record) (e : ℕ) :
    ∀ f ∈ (r.stretches.lookup e).getD [], f.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
  intro f hf
  cases h : r.stretches.lookup e with
  | none => simp [h] at hf
  | some l =>
    rw [h] at hf
    exact List.mem_flatMap.mpr ⟨(e, l), mem_of_lookup' h, List.mem_map.mpr ⟨f, hf, rfl⟩⟩

theorem sbRerootAt_keys (c : DartCode) (b : ℕ) (v : ℕ × RTree) (r' : ℕ) :
    ∀ κ ∈ (sbRerootAt c b v r').2, κ ∈ v.2.keys := by
  intro κ hκ
  unfold sbRerootAt at hκ
  split at hκ
  · simp at hκ
  · exact RTree.sbPathKeys_sub _ v.2 κ hκ

theorem vertex_getD_mem (r : Record) (i : ℕ) :
    (r.vertexTrees.getD i (0, .equality .nil)).2 ∈ r.vertexTrees.map Prod.snd ∨
      (r.vertexTrees.getD i (0, .equality .nil)).2 = .equality .nil := by
  by_cases h : i < r.vertexTrees.length
  · rw [List.getD_eq_getElem _ _ h]; exact .inl (List.mem_map_of_mem (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ (by omega)]; exact .inr rfl

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- **An item whose key is no key of a vertex tree is not re-keyed.** -/
theorem sbRR_of_not_vertex {it : RItem} (h : ∀ t ∈ r.vertexTrees.map Prod.snd, it.key ∉ t.keys) :
    r.sbRR d it = it := by
  have hx : it.key ∉ (r.sbParts d).vx.2 := fun hm => by
    have : it.key ∈ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.keys := sbRerootAt_keys _ _ _ _ _ hm
    rcases vertex_getD_mem r (r.sbParts d).ix with ht | ht
    · exact h _ ht this
    · rw [ht] at this; simp [RTree.keys, RForest.keys] at this
  have hy : it.key ∉ (r.sbParts d).vy.2 := fun hm => by
    have : it.key ∈ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.keys := sbRerootAt_keys _ _ _ _ _ hm
    rcases vertex_getD_mem r (r.sbParts d).iy with ht | ht
    · exact h _ ht this
    · rw [ht] at this; simp [RTree.keys, RForest.keys] at this
  unfold sbRR
  rw [RItem.reroot_of_not_mem hy, RItem.reroot_of_not_mem hx]

/-- An item with a key at least the key bound is not re-keyed. -/
theorem sbRR_of_ge {it : RItem} (h : r.sbKeyBound ≤ it.key) : r.sbRR d it = it := by
  obtain ⟨hx, hy⟩ := sb_pathKeys_lt hI d
  unfold sbRR
  rw [RItem.reroot_of_not_mem (keys := (r.sbParts d).vy.2) fun hm => by have := hy _ hm; omega,
    RItem.reroot_of_not_mem (keys := (r.sbParts d).vx.2) fun hm => by have := hx _ hm; omega]

/-- The graft at `Q_y` is fine on the program of the strings of the left trees. -/
theorem sb_yg_fine : (r.sbParts d).yg.Fine (r.sbParts d).sL.2 (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) := by
  obtain ⟨⟨m₁, e₁⟩, -, -⟩ := Record.sb_sI_spec hI d
  obtain ⟨⟨m₂, e₂⟩, -, hLn⟩ := Record.sb_sL_spec hI d
  refine ygR_fine (by omega) _ _ _ ?_ hLn fun f hf => ?_
  · intro κ hκ
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hκ
    have : i < (r.sbParts d).sL.1.length := List.mem_range.mp hi
    omega
  · exact (Record.sb_JI_fine hI d f hf).mono' hI.backward ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩
      (by omega)

/-- The graft at `P_x` is fine on the program of the string of `I`. -/
theorem sb_xg_fine : (r.sbParts d).xg.Fine (r.sbParts d).sI.2 (2 * r.sbKeyBound + 1) := by
  obtain ⟨⟨m₁, e₁⟩, -, hP⟩ := Record.sb_sI_spec hI d
  refine xgR_fine (2 * r.sbKeyBound) (r.sbParts d).sI.1 _ (by omega) hP fun f hf => ?_
  rw [e₁]
  exact (Record.sb_JI_fine hI d f hf).mono hI.backward (by omega)

end Record

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- The items of the hanging trees of the bigon are not re-keyed. -/
theorem sbRR_hang {it : RItem} {f : Bool × RTree} (hf : f ∈ (r.sbParts d).J ++ (r.sbParts d).I)
    (hk : it.key ∈ f.2.keys) : r.sbRR d it = it := by
  refine sbRR_of_not_vertex hI d fun t ht hkt => hang_vertex_keys hI ht ?_ it.key hk hkt
  rcases List.mem_append.mp hf with h | h
  · exact r.mem_stretchTrees_lookup _ f h
  · exact r.mem_stretchTrees_lookup _ f h

/-- **The graft at `Q_y` reads the legs of the graft of the state.** -/
theorem sb_yg_legs {Kt : OpenKit} {nm : Naming} {zpx zpy zLx zLy : List ℕ} {FJ FI : List (Bool × CTree)}
    (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) :
    readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) ((r.sbParts d).yg.ritems.map (r.sbRR d)) =
      itemLegs (ygTree Kt (FJ ++ FI) (intervalLegs FJ ++ zpy) zLy).items := by
  have hfine := sb_yg_fine hI d
  have hfit := hfine.ritems
  have hrr : (r.sbParts d).yg.ritems.map (r.sbRR d) = (r.sbParts d).yg.ritems := by
    conv_rhs => rw [← List.map_id (r.sbParts d).yg.ritems]
    refine List.map_congr_left fun it hit => ?_
    have hlen : (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length ≤
        ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i).length := by
      have h := (leftNodes_length (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I)).2
      have h' : (r.sbParts d).sL.1.length = (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length := h
      rw [List.length_map, List.length_range, h']
    rcases ygR_items_key' _ _ _ hlen it hit with h | ⟨f, hf, hk⟩
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp h
      exact sbRR_of_ge hI d (by omega)
    · exact sbRR_hang hI d hf hk
  rw [hrr]
  obtain ⟨more, hmore⟩ := sb_program_grow_sLL hI d
  obtain ⟨-, -, -, ⟨m₃, e₃⟩⟩ := Record.sb_sLL_spec hI d
  rw [readingLegs_congr (ws := (r.sbParts d).sLL.2) (nm := sbNaming₀ r d nm zpx zpy zLx zLy) _ fun it hit => by
    obtain ⟨hk, hn⟩ := hfit it hit
    refine ⟨sbNaming_low hI d nm zpx zpy zLx zLy hk, ?_⟩
    rw [hmore]
    exact WordProgram.word_append _ _ (by rw [e₃, List.length_append]; omega)]
  have hfit' : (r.sbParts d).yg.ReadoutsFit (r.sbParts d).sLL.2 := by
    rw [e₃]; exact RTree.readoutsFit_of_append _ _ (Record.sb_sL_spec hI d).2.1 _ hfine.1 hfine.2.2
  rw [readingLegs_ritems _ _ _ hfit']
  obtain ⟨Sy, hm, hc, -⟩ := H.yg_merged
  rw [items_of_merged_clean hm hc]

/-- **The graft at `P_x` reads the legs of the graft of the state.** -/
theorem sb_xg_legs {Kt : OpenKit} {nm : Naming} {zpx zpy zLx zLy : List ℕ} {FJ FI : List (Bool × CTree)}
    (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) :
    readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) ((r.sbParts d).xg.ritems.map (r.sbRR d)) =
      itemLegs (xgTree (fringeWord (FI.map (toFringe Kt))) (intervalLegs FI) zpx (FJ ++ FI)
        (renameTo (lLegs (FJ ++ FI)) zLx)).items := by
  have hfine := sb_xg_fine hI d
  have hfit := hfine.ritems
  have hrr : (r.sbParts d).xg.ritems.map (r.sbRR d) = (r.sbParts d).xg.ritems := by
    conv_rhs => rw [← List.map_id (r.sbParts d).xg.ritems]
    refine List.map_congr_left fun it hit => ?_
    rcases xgR_items_key _ _ _ it hit with h | ⟨f, hf, hk⟩
    · exact sbRR_of_ge hI d (by rw [h]; omega)
    · exact sbRR_hang hI d hf hk
  rw [hrr]
  obtain ⟨more, hmore⟩ := sb_program_grow_sLL hI d
  obtain ⟨-, -, ⟨m₃, e₃⟩, -⟩ := Record.sb_sLL_spec hI d
  rw [readingLegs_congr (ws := (r.sbParts d).sLL.2) (nm := sbNaming₀ r d nm zpx zpy zLx zLy) _ fun it hit => by
    obtain ⟨hk, hn⟩ := hfit it hit
    refine ⟨sbNaming_low hI d nm zpx zpy zLx zLy (by omega), ?_⟩
    rw [hmore]
    exact WordProgram.word_append _ _ (by rw [e₃, List.length_append]; omega)]
  have hfit' : (r.sbParts d).xg.ReadoutsFit (r.sbParts d).sLL.2 := by
    rw [e₃]; exact RTree.readoutsFit_of_append _ _ (Record.sb_sI_spec hI d).2.1 _ hfine.1 hfine.2.2
  rw [readingLegs_ritems _ _ _ hfit']
  obtain ⟨Sx, hm, hc, -⟩ := H.xg_merged
  rw [items_of_merged_clean hm hc]

end Record

/-! ## The legs of the merged reading before the normal forms -/

theorem mem_allItems_of_endAt {r : Record} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (ws : WordProgram)
    (i : ℕ) {it : RItem} (h : it ∈ (endAt ws f i).2.1.flatten) : it ∈ r.allItems := by
  obtain ⟨e, he, hit⟩ := List.mem_flatten.mp h
  have : e ∈ f.2.1 := List.mem_rotate.mp he
  exact List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨e, this, hit⟩⟩

theorem mem_flatten_of_drop_dropLast {α : Type} {L : List (List α)} {x : α}
    (h : x ∈ ((L.drop 1).dropLast).reverse.flatten) : x ∈ L.flatten := by
  obtain ⟨e, he, hx⟩ := List.mem_flatten.mp h
  exact List.mem_flatten.mpr ⟨e, List.mem_of_mem_drop (List.dropLast_subset _ (List.mem_reverse.mp he)), hx⟩

theorem mem_flatten_of_headD {α : Type} {L : List (List α)} {x : α} (h : x ∈ L.headD []) : x ∈ L.flatten := by
  cases L with
  | nil => simp at h
  | cons e L => exact List.mem_flatten.mpr ⟨e, List.mem_cons_self, h⟩

theorem mem_flatten_of_getLastD {α : Type} {L : List (List α)} {x : α} (h : x ∈ L.getLastD []) : x ∈ L.flatten := by
  rcases List.eq_nil_or_concat L with rfl | ⟨L₀, e, rfl⟩
  · simp at h
  · simp only [List.concat_eq_append, List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, Option.getD_some] at h
    exact List.mem_flatten.mpr ⟨e, by simp, h⟩

section Legs

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c : D}

/-- **The legs of the merged reading before the normal forms are the legs of the merged reading of the state**, both
opposite faces inner. -/
theorem sbReading₀_legs (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (move₁ : BigonAt ((st.liftAt c).bbNorm e₀).S ((st.liftAt c).bbNorm e₀).OuterP pl.e₁)
    (fresh : BBFresh Kt ((st.liftAt c).bbNorm e₀) pl) (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d)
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
  obtain ⟨b₁, b₂, b₃⟩ := sb_W_blocks hd hu hp spot hI hs dat inv₁ move₁ fresh he he₀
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
    have := fresh.yg_legs inv₁ dat.toBBCore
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

end Legs

end SymPlGH.Paper.Section14Record
