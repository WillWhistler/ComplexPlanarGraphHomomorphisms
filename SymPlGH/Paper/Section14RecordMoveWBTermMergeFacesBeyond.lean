module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeFacesUntouched
public import SymPlGH.Paper.Section14RecordMoveWLPBeyond
public import SymPlGH.Paper.Section14RecordMoveWBTermMergePre
public import SymPlGH.Paper.Section14RecordMoveWLPBeyondFace
public import SymPlGH.Paper.Section14RecordMoveWLPBeyondOuter

/-!
# The unshaded bigon on records: the face beyond the stem of the deleted `P` (Theorem 14.10)

The white corner beyond the stem of the deleted `P` reads, after the merge, the first side `a` of the root strip of
the visit where it read the second sides `Σ` of the stack; cleaned, the entry of the dart of `P` reads the same legs
with `Σ` replaced by `a` (`merge_canon_entry_kz`), and the entries of the face beyond after the merge are matched by
the entries of the record with the entry of `P` changed accordingly (`merge_beyond_entries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- Legs off a list of names are kept by the filters of the cleaning. -/
theorem keep_filters_inl {G a : List ℕ} (h : ∀ n ∈ a, n ∉ G) :
    ((a.map (Sum.inl : ℕ → SymPlGH.Decision.Even.Open.Item)).filter notMark).filter (ghostKeep G) = a.map Sum.inl := by
  rw [filter_notMark_inl, ghostKeep_map_inl h]

/-- A list of legs is the image of its legs. -/
theorem map_inl_itemLegs : ∀ {l : List SymPlGH.Decision.Even.Open.Item}, (∀ x ∈ l, ∃ n, x = Sum.inl n) →
    (itemLegs l).map Sum.inl = l
  | [], _ => rfl
  | x :: l, h => by
      obtain ⟨n, rfl⟩ := h x List.mem_cons_self
      have ih := map_inl_itemLegs (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [itemLegs, List.filterMap_cons, Sum.getLeft?_inl, List.map_cons] at ih ⊢
      rw [ih]

/-- The ghosts reading two lists of names agree when the lists have the same ghost legs. -/
theorem readers_congr_mem' (G : List CTree) {N N' : List ℕ} (h : ∀ g ∈ G, ∀ n ∈ g.legs, (n ∈ N ↔ n ∈ N')) :
    readers G N = readers G N' := by
  unfold readers
  refine List.filter_congr fun g hg => ?_
  simp only [List.any_eq, decide_eq_decide]
  exact exists_congr fun n => and_congr_right fun hn => by simp only [decide_eq_true_eq]; exact h g hg n hn

/-- **A reading with the contents of one white corner changed** in its first part: when two decorations differ only in
the contents of the corner `b`, which start with `A` and `A'` and go on alike, a face listed without repetition and
holding `right b` reads `P A Q` and `P A' Q`. -/
theorem reading_split_seg (dc dc' : Deco D) (hr : dc'.right = dc.right) (hf : dc'.fringes = dc.fringes) (b : D)
    (hs : ∀ x, x ≠ b → dc'.seg x = dc.seg x) {A A' T : List SymPlGH.Decision.Even.Open.Item}
    (hb : dc.seg b = A ++ T) (hb' : dc'.seg b = A' ++ T) (hrb : ∀ x, dc.right x = b ↔ x = dc.right b)
    {L : List D} (hnd : L.Nodup) (hmem : dc.right b ∈ L) :
    ∃ P Q, dc.reading L = P ++ A ++ Q ∧ dc'.reading L = P ++ A' ++ Q := by
  set Y := L.zip (L.rotate (L.length - 1)) with hY
  have hsnd : Y.map Prod.snd = L.rotate (L.length - 1) := by
    rw [hY, List.map_snd_zip]; simp
  have hnd₂ : (Y.map Prod.snd).Nodup := by rw [hsnd]; exact List.nodup_rotate.mpr hnd
  have hm₂ : dc.right b ∈ Y.map Prod.snd := by rw [hsnd, List.mem_rotate]; exact hmem
  obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hm₂
  have hk' : k < Y.length := by simpa using hk
  have hkv' : (Y[k]).2 = dc.right b := by simpa using hkv
  have hent : ∀ q : D × D, dc'.entry q.1 q.2 = if q.2 = dc.right b then
      (dc.fringeLegs (dc.right q.1)).map Sum.inl ++ dc'.seg b else dc.entry q.1 q.2 := by
    intro q
    simp only [Deco.entry, Deco.fringeLegs, hr, hf]
    split
    · next h => rw [h, (hrb _).mpr rfl]
    · next h => rw [hs _ fun h' => h ((hrb _).mp h')]
  obtain ⟨Pre, Suf, -, hO, hN⟩ := flatten_reverse_split (fun q : D × D => dc.entry q.1 q.2)
    (fun q : D × D => dc'.entry q.1 q.2) Y Y k hk' rfl
    (fun k₁ h₁ _ hne => by
      rw [hent, if_neg]
      intro h
      apply hne
      have e₁ : (Y.map Prod.snd)[k₁]'(by simpa using h₁) = (Y.map Prod.snd)[k]'(by simpa using hk') := by
        simp [h, hkv']
      exact (List.Nodup.getElem_inj_iff hnd₂).mp e₁)
    ((dc.fringeLegs (dc.right (Y[k]).1)).map Sum.inl) A T A'
    (by simp only [Deco.entry, hkv', (hrb _).mpr rfl, hb, List.append_assoc])
    (by rw [hent, if_pos hkv', hb', List.append_assoc])
  refine ⟨Pre, Suf, ?_, ?_⟩
  · rw [Deco.reading_entries, ← hY, ← List.map_reverse]; exact hO
  · rw [Deco.reading_entries, ← hY, ← List.map_reverse]; exact hN

/-- The outer reading of a frame with one face piece. -/
theorem outerReading_face' {E : Type} (dc : Deco E) {ds : List E} {ps : List (Piece E)} (hp : ps = [.face ds])
    (fr : Frame E) (h₁ : fr.dc = dc) (h₂ : fr.pieces = ps) : fr.outerReading = afterMark (dc.reading ds) markOne := by
  unfold Frame.outerReading
  rw [h₂, hp, h₁]
  rfl

section Beyond

variable {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv dat in
/-- **The cleaned entry of the dart of the deleted `P`** reads, after the merge, the legs it read before with the second
sides of the stack replaced by the first side of the root strip, when neither is a leg of a ghost. -/
theorem merge_canon_entry_kz (hSg : ∀ n ∈ stackSecond pl.ps, n ∉ st.strip.ghostLegsAll)
    (ha : ∀ n ∈ pl.a, n ∉ st.strip.ghostLegsAll) (y y' : (move.cut st.C).Dart)
    (hy' : st.S.right ((move.cut st.C).flag y') = st.mgBeyond pl) :
    ∃ Rest : List ℕ,
      st.strip.canonBase.deco.entry ((move.cut st.C).flag y) ((move.cut st.C).flag y') =
        (st.strip.canonBase.deco.fringeLegs (st.S.right ((move.cut st.C).flag y)) ++ stackSecond pl.ps ++ Rest).map
          Sum.inl ∧
      (st.mgNext Kt move).strip.canonBase.deco.entry y y' =
        (st.strip.canonBase.deco.fringeLegs (st.S.right ((move.cut st.C).flag y)) ++ pl.a ++ Rest).map Sum.inl := by
  obtain ⟨S, hS⟩ := dat.seg_beyond inv
  have hSl : ∀ x ∈ ((S.filter notMark).filter (ghostKeep st.strip.ghostLegsAll)), ∃ n, x = Sum.inl n := by
    intro x hx
    have hx' : x ∈ S := List.mem_of_mem_filter (List.mem_of_mem_filter hx)
    have hseg : x ∈ st.seg (st.mgBeyond pl) := by rw [hS]; exact List.mem_append_right _ hx'
    rcases inv.seg_items _ (dat.white_beyond inv) x hseg with h | h | h
    · exact h
    · exfalso; have := (List.mem_filter.mp (List.mem_of_mem_filter hx)).2; rw [h] at this; simp [notMark] at this
    · exfalso; have := (List.mem_filter.mp (List.mem_of_mem_filter hx)).2; rw [h] at this; simp [notMark] at this
  refine ⟨itemLegs ((S.filter notMark).filter (ghostKeep st.strip.ghostLegsAll)), ?_, ?_⟩
  · rw [canonBase_deco_eq]
    simp only [Deco.entry, Deco.fringeLegs]
    rw [hy', hS, List.filter_append, List.filter_append, keep_filters_inl hSg]
    simp only [List.map_append, List.append_assoc, map_inl_itemLegs hSl]
  · rw [merge_canon_deco inv dat move, Deco.comap_entry _ _ (fun e => (move.cut st.C).mate e)]
    show (mgCanonDeco st pl st.strip.ghostLegsAll).entry _ _ = _
    simp only [Deco.entry, Deco.fringeLegs, mgCanonDeco]
    rw [hy']
    simp only [OState.mgSeg, Function.update_self]
    rw [hS, List.drop_left' (by simp), List.filter_append, List.filter_append, keep_filters_inl ha]
    simp only [List.map_append, List.append_assoc, map_inl_itemLegs hSl, canonBase_deco_eq]

include inv dat in
/-- **The entries of the face beyond after the merge.** Let the face of the record have the darts `F` (all surviving,
the dart of the deleted `P` among them), listed in the state by `dartsOf e F` along the face walk, with the entries
`X` matching the cleaned entries of the state. Let the entries after the merge be the old ones mapped by `f` and
the entry of `P` changed by `g`, so that every other entry keeps its legs and the entry of `P` reads, after the
cleaned fringe legs of its edge, the first side of the root strip where it read the second sides of the stack. Then
the entries after the merge match the cleaned entries of the state after the merge, on the darts numbered by rank. -/
theorem merge_beyond_entries (hSg : ∀ n ∈ stackSecond pl.ps, n ∉ st.strip.ghostLegsAll)
    (ha : ∀ n ∈ pl.a, n ∉ st.strip.ghostLegsAll) {m m' : ℕ} (e : D ≃ Fin m) (e' : (move.cut st.C).Dart ≃ Fin m')
    (F : List ℕ) (hF : ∀ i ∈ F, i < m) (rank : ℕ → ℕ)
    (hDL : (dartsOf e' (F.map rank)).map (move.cut st.C).flag = dartsOf e F)
    (hcyc : IsCycleList (facePerm st.S) (dartsOf e F)) (hki : (e (st.mgKz pl)).val ∈ F)
    (X : List (List RItem)) (ws ws' : WordProgram) (nm nm' : Naming)
    (hold : List.Forall₂ (fun (ww : D × D) (its : List RItem) =>
      st.strip.canonBase.deco.entry ww.1 ww.2 = (readingLegs ws nm its).map Sum.inl)
      ((dartsOf e F).zip ((dartsOf e F).rotate ((dartsOf e F).length - 1))) X)
    (f g : List RItem → List RItem)
    (hoff : ∀ (k : ℕ) (hk : k < X.length), k ≠ F.idxOf (e (st.mgKz pl)).val →
      readingLegs ws' nm' (f X[k]) = readingLegs ws nm X[k])
    (hon : ∀ (hk : F.idxOf (e (st.mgKz pl)).val < X.length), ∃ Rest,
      readingLegs ws nm X[F.idxOf (e (st.mgKz pl)).val] =
        st.strip.canonBase.deco.fringeLegs (st.S.right (st.mgKz pl)) ++ stackSecond pl.ps ++ Rest ∧
      readingLegs ws' nm' (g (f X[F.idxOf (e (st.mgKz pl)).val])) =
        st.strip.canonBase.deco.fringeLegs (st.S.right (st.mgKz pl)) ++ pl.a ++ Rest) :
    List.Forall₂ (fun (ww : (move.cut st.C).Dart × (move.cut st.C).Dart) (its : List RItem) =>
      (st.mgNext Kt move).strip.canonBase.deco.entry ww.1 ww.2 = (readingLegs ws' nm' its).map Sum.inl)
      ((dartsOf e' (F.map rank)).zip ((dartsOf e' (F.map rank)).rotate ((dartsOf e' (F.map rank)).length - 1)))
      ((X.map f).modify (F.idxOf (e (st.mgKz pl)).val) g) := by
  set DL := dartsOf e F with hDLdef
  set DL' := dartsOf e' (F.map rank) with hDL'def
  set fl := (move.cut st.C).flag
  set i := F.idxOf (e (st.mgKz pl)).val with hi
  have hP : (DL'.zip (DL'.rotate (DL'.length - 1))).map (Prod.map fl fl) = DL.zip (DL.rotate (DL.length - 1)) := by
    rw [← hDL, ← List.map_rotate, List.length_map, List.zip_map]
  rw [← hP, List.forall₂_map_left_iff] at hold
  have hval := dartsOf_val e F hF
  have hlen : DL.length = F.length := by rw [← hval, List.length_map]
  have hiF : i < F.length := List.idxOf_lt_length_iff.mpr hki
  have hDLi : DL[i]'(by omega) = st.mgKz pl := by
    apply e.injective
    apply Fin.ext
    have h₁ : (DL.map fun x => (e x).val)[i]'(by simp; omega) = F[i] := List.getElem_of_eq hval _
    rw [List.getElem_map] at h₁
    rw [h₁]
    exact List.getElem_idxOf hiF
  refine forall₂_map_modify f g i hold fun k h₁ h₂ hR => ?_
  set ww := (DL'.zip (DL'.rotate (DL'.length - 1)))[k] with hww
  have hmem : (fl ww.1, fl ww.2) ∈ DL.zip (DL.rotate (DL.length - 1)) := by
    rw [← hP]
    exact List.mem_map.mpr ⟨ww, List.getElem_mem h₁, rfl⟩
  have hstep : facePerm st.S (fl ww.2) = fl ww.1 := IsCycleList.zip_pred hcyc _ hmem
  have hkDL' : k < DL'.length := by simp only [List.length_zip, List.length_rotate, Nat.min_self] at h₁; exact h₁
  have hk₁ : fl ww.1 = DL[k]'(by rw [← hDL, List.length_map]; omega) := by
    have e₁ : ww.1 = DL'[k] := by simp only [hww, List.getElem_zip]
    rw [e₁]
    have := List.getElem_of_eq hDL (show k < (DL'.map fl).length by simpa using hkDL')
    rw [List.getElem_map] at this
    exact this
  have hRold : st.strip.canonBase.deco.entry (fl ww.1) (fl ww.2) = (readingLegs ws nm X[k]).map Sum.inl := hR
  have hDLnd : DL.Nodup := hcyc.nodup
  -- the corner beyond is read at the dart of `P` only
  have hbey : ∀ x, st.S.right x = st.mgBeyond pl ↔ facePerm st.S x = st.mgKz pl := fun x => by
    show st.S.right x = st.S.left⁻¹ (st.mgKz pl) ↔ st.S.left (st.S.right x) = st.mgKz pl
    constructor
    · intro h; rw [h]; simp
    · intro h; rw [← h]; simp
  by_cases hk : k = i
  · rw [if_pos hk]
    subst hk
    have hw : fl ww.1 = st.mgKz pl := by rw [hk₁]; exact hDLi
    obtain ⟨Rest, hS₁, hS₂⟩ := merge_canon_entry_kz inv dat move hSg ha ww.1 ww.2
      ((hbey _).mpr (by rw [hstep, hw]))
    obtain ⟨Rest', hX₁, hX₂⟩ := hon h₂
    rw [hw] at hS₁ hS₂ hRold
    rw [hS₁, hX₁] at hRold
    rw [hS₂, hX₂]
    simp only [List.map_append, List.append_assoc] at hRold ⊢
    have hR' := List.append_cancel_left (List.append_cancel_left hRold)
    rw [List.map_inj_left.mpr fun _ _ => rfl] at hR'
    have : Rest = Rest' := List.map_injective_iff.mpr Sum.inl_injective hR'
    rw [this]
  · rw [if_neg hk]
    have hw : fl ww.1 ≠ st.mgKz pl := by
      rw [hk₁, ← hDLi]
      intro h
      exact hk ((List.Nodup.getElem_inj_iff hDLnd).mp h)
    have hy' : st.S.right (fl ww.2) ≠ st.mgBeyond pl := fun h => hw (by rw [← hstep]; exact (hbey _).mp h)
    rw [merge_canon_entry inv dat move ww.1 ww.2 hy', hRold, hoff k h₂ hk]

include inv dat in
/-- **The inner face beyond the stem after the merge.** For the inner white face `w` of the state holding the dart of
the deleted `P`, matched in the cleaned state by the face `(F, X, node)` of the record, the face of the record after
the merge (darts numbered by rank, entries changed as in `merge_beyond_entries`, content `node'`) matches the cleaned
face of the state after the merge, when the content `node'` on the new legs is the sum over the second sides of the
stack of the old map of the disk times the old content on the old legs. -/
theorem merge_beyond_face (hSg : ∀ n ∈ stackSecond pl.ps, n ∉ st.strip.ghostLegsAll)
    (ha : ∀ n ∈ pl.a, n ∉ st.strip.ghostLegsAll) (hGnd : st.strip.ghostLegsAll.Nodup) {K : RecordKit}
    {r r' : Record} {nm nm' : Naming} {m m' : ℕ}
    (e : D ≃ Fin m) (e' : (move.cut st.C).Dart ≃ Fin m') (hdim : K.A.dim = Kt.dim)
    (w : WRec D) (F : List ℕ) (X : List (List RItem)) (node node' : ℕ)
    (hf : FaceMatch K r nm e st.strip.canonBase.deco.entry st.ltr (F, X, node) w.ds
      (ghostCapMap (fun n => Kt.dim (st.ltr n).1) st.strip.ghostList (itemLegs (st.strip.deco.reading w.ds))
        (itemLegs (st.strip.canonBase.deco.reading w.ds)) w.R) (st.strip.canonBase.deco.reading w.ds))
    (hF : ∀ i ∈ F, i < m) (rank : ℕ → ℕ)
    (hDL : (dartsOf e' (F.map rank)).map (move.cut st.C).flag = dartsOf e F)
    (hcyc : IsCycleList (facePerm st.S) (dartsOf e F)) (hki : (e (st.mgKz pl)).val ∈ F)
    (f g : List RItem → List RItem)
    (hoff : ∀ (k : ℕ) (hk : k < X.length), k ≠ F.idxOf (e (st.mgKz pl)).val →
      readingLegs r'.program nm' (f X[k]) = readingLegs r.program nm X[k])
    (hon : ∀ (hk : F.idxOf (e (st.mgKz pl)).val < X.length), ∃ Rest,
      readingLegs r.program nm X[F.idxOf (e (st.mgKz pl)).val] =
        st.strip.canonBase.deco.fringeLegs (st.S.right (st.mgKz pl)) ++ stackSecond pl.ps ++ Rest ∧
      readingLegs r'.program nm' (g (f X[F.idxOf (e (st.mgKz pl)).val])) =
        st.strip.canonBase.deco.fringeLegs (st.S.right (st.mgKz pl)) ++ pl.a ++ Rest)
    -- the legs of the readings
    (hLold : (readingLegs r.program nm (Record.faceReading (F, X, node))).Nodup)
    (hLnew : (readingLegs r'.program nm'
      (Record.faceReading (F.map rank, (X.map f).modify (F.idxOf (e (st.mgKz pl)).val) g, node'))).Nodup)
    (hnew : (itemLegs ((st.mgDeco pl).reading w.ds)).Nodup)
    (hold_sub : ∀ n ∈ itemLegs (st.deco.reading w.ds),
      n ∈ itemLegs ((st.mgDeco pl).reading w.ds) ∨ n ∈ stackSecond pl.ps)
    (hnew_sub : ∀ n ∈ itemLegs ((st.mgDeco pl).reading w.ds), n ∈ itemLegs (st.deco.reading w.ds) ∨ n ∈ pl.a)
    (ha_new : ∀ n ∈ pl.a, n ∈ itemLegs ((st.mgDeco pl).reading w.ds) ∨ n ∈ stackSecond pl.ps)
    (hSg_old : ∀ n ∈ readingLegs r.program nm (Record.faceReading (F, X, node)),
      n ∈ readingLegs r'.program nm'
        (Record.faceReading (F.map rank, (X.map f).modify (F.idxOf (e (st.mgKz pl)).val) g, node')) ∨
        n ∈ stackSecond pl.ps)
    (hcont : ∀ ℓ : ℕ → ℕ, (∀ n ∈ readingLegs r'.program nm'
        (Record.faceReading (F.map rank, (X.map f).modify (F.idxOf (e (st.mgKz pl)).val) g, node')),
          ℓ n < K.A.dim (st.ltr n).1) →
      contentMap K r' node' ((readingLegs r'.program nm'
        (Record.faceReading (F.map rank, (X.map f).modify (F.idxOf (e (st.mgKz pl)).val) g, node'))).map ℓ) =
        sumVars (fun n => Kt.dim (st.ltr n).1) (stackSecond pl.ps) (fun ℓ₁ =>
          pl.O ((stackSecond pl.ps).map ℓ₁).reverse (pl.a.map ℓ₁).reverse *
            contentMap K r node ((readingLegs r.program nm (Record.faceReading (F, X, node))).map ℓ₁)) ℓ) :
    FaceMatch K r' nm' e' (st.mgNext Kt move).strip.canonBase.deco.entry (st.mgNext Kt move).ltr
      (F.map rank, (X.map f).modify (F.idxOf (e (st.mgKz pl)).val) g, node') (pullList (move.cut st.C).flag w.ds)
      (ghostCapMap (fun n => Kt.dim ((st.mgNext Kt move).ltr n).1) (st.mgNext Kt move).strip.ghostList
        (itemLegs ((st.mgNext Kt move).strip.deco.reading (pullList (move.cut st.C).flag w.ds)))
        (itemLegs ((st.mgNext Kt move).strip.canonBase.deco.reading (pullList (move.cut st.C).flag w.ds)))
        (st.mgCompose pl Kt (itemLegs (st.deco.reading w.ds)) (itemLegs ((st.mgDeco pl).reading w.ds)) w.R))
      ((st.mgNext Kt move).strip.canonBase.deco.reading (pullList (move.cut st.C).flag w.ds)) := by
  set fl := (move.cut st.C).flag
  set i := F.idxOf (e (st.mgKz pl)).val
  set X' := (X.map f).modify i g
  set Lold := readingLegs r.program nm (Record.faceReading (F, X, node))
  set Lnew := readingLegs r'.program nm' (Record.faceReading (F.map rank, X', node'))
  set ldim : ℕ → ℕ := fun n => Kt.dim (st.ltr n).1
  set G := st.strip.ghostList
  have hG : (st.mgNext Kt move).strip.ghostList = G := merge_ghostList inv dat move
  have hltr : (st.mgNext Kt move).ltr = st.ltr := rfl
  obtain ⟨j, t, hds, hrd, hval⟩ := hf.names
  -- the entries and the reading after the merge
  have hent := merge_beyond_entries inv dat move hSg ha e e' F hF rank hDL hcyc hki X r.program r'.program nm nm'
    hf.1 f g hoff hon
  have hds' : pullList fl w.ds = (dartsOf e' (F.map rank)).rotate j := by
    rw [hds, ← hDL, ← List.map_rotate, pullList_map]
  obtain ⟨t', ht'⟩ := reading_rotate_of_match (r := r') (nm := nm') (f := (F.map rank, X', node')) hent j
  have hrd' : (st.mgNext Kt move).strip.canonBase.deco.reading (pullList fl w.ds) = (Lnew.map Sum.inl).rotate t' := by
    rw [hds']; exact ht'
  refine FaceMatch.of_names hent hds' hrd' hLnew fun ℓ hℓ => ?_
  -- the legs of the readings
  have hN'X : itemLegs ((st.mgNext Kt move).strip.canonBase.deco.reading (pullList fl w.ds)) = Lnew.rotate t' := by
    rw [hrd', ← List.map_rotate, itemLegs_map_inl]
  have hN'st : itemLegs (st.strip.canonBase.deco.reading w.ds) = Lold.rotate t := by
    rw [hrd, ← List.map_rotate, itemLegs_map_inl]
  have hsurv : ∀ x ∈ w.ds, ∃ y, fl y = x := fun x hx => by
    rw [hds, List.mem_rotate, ← hDL] at hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨y, rfl⟩
  have hNX : itemLegs ((st.mgNext Kt move).strip.deco.reading (pullList fl w.ds)) =
      itemLegs ((st.mgDeco pl).reading w.ds) := by
    rw [merge_strip_reading move, pullList_map_of_surv _ hsurv, itemLegs_filter_notMark]
  have hNst : itemLegs (st.strip.deco.reading w.ds) = itemLegs (st.deco.reading w.ds) := by
    rw [OState.strip_deco, Deco.stripSeg_reading, itemLegs_filter_notMark]
  -- the map after the merge on the names
  rw [← hN'X, ghostCapMap_names _ _ (by rw [hN'X]; exact List.nodup_rotate.mpr hLnew)
    (canonBase_names_sub _ _) _ ℓ, hG, hNX, hltr]
  rw [ghostCapV_congr_F _ _ _ fun ℓ' => mgCompose_names st pl Kt hnew hold_sub ha_new w.R ℓ']
  -- the readers of the old and the new legs agree
  have hrdr : readers G (itemLegs ((st.mgDeco pl).reading w.ds)) = readers G (itemLegs (st.deco.reading w.ds)) := by
    refine readers_congr_mem' G fun g hg n hn => ?_
    have hng : n ∈ st.strip.ghostLegsAll := List.mem_flatMap.mpr ⟨g, hg, hn⟩
    constructor
    · intro h; rcases hnew_sub n h with h' | h'
      · exact h'
      · exact absurd hng (ha n h')
    · intro h; rcases hold_sub n h with h' | h'
      · exact h'
      · exact absurd hng (hSg n h')
  have hRL : ∀ n ∈ (readers G (itemLegs (st.deco.reading w.ds))).flatMap CTree.legs, n ∈ st.strip.ghostLegsAll :=
    fun n hn => by
      obtain ⟨g, hg, hng⟩ := List.mem_flatMap.mp hn
      exact List.mem_flatMap.mpr ⟨g, List.mem_of_mem_filter hg, hng⟩
  have hndR : ((readers G (itemLegs (st.deco.reading w.ds))).flatMap CTree.legs ++ stackSecond pl.ps).Nodup := by
    refine List.nodup_append.mpr ⟨hGnd.sublist ((List.filter_sublist (l := G)).flatMap _), ?_, ?_⟩
    · exact (List.nodup_append.mp (List.nodup_append.mp (dat.acd_ok inv).1).2.1).2.1
    · intro n hn n' hn' e₀
      subst e₀
      exact hSg n hn' (hRL n hn)
  rw [ghostCapV_sum_comm ldim G (stackSecond pl.ps) hrdr hndR _ _ (fun ℓ₁ ℓ₂ h => by
    have hm : ∀ l : List ℕ, (∀ n ∈ l, n ∉ st.strip.ghostLegsAll) → l.map ℓ₁ = l.map ℓ₂ := fun l hl =>
      List.map_congr_left fun n hn => h n fun h' => hl n hn (hRL n h')
    simp only [hm _ hSg, hm _ ha])]
  have hℓ' : ∀ n ∈ Lnew, ℓ n < K.A.dim (st.ltr n).1 := hℓ
  rw [hcont ℓ hℓ']
  refine sumVars_congr_on ldim (stackSecond pl.ps) _ _ ℓ fun ℓ₁ hv => ?_
  congr 1
  have hv₁ : ∀ n ∈ Lold, ℓ₁ n < K.A.dim (st.ltr n).1 := fun n hn => by
    by_cases hs : n ∈ stackSecond pl.ps
    · rw [hdim]; exact hv.1 n hs
    · rw [hv.2 n hs]
      rcases hSg_old n hn with h' | h'
      · exact hℓ' n h'
      · exact absurd h' hs
  rw [← hval ℓ₁ hv₁, ← hN'st, ghostCapMap_names _ _ (by rw [hN'st]; exact List.nodup_rotate.mpr hLold)
    (canonBase_names_sub _ _) _ ℓ₁, hNst]

/-- A dart of a listed cycle has its predecessor in the list. -/
theorem cycleList_pred_mem {p : Equiv.Perm D} {l : List D} (h : IsCycleList p l) {x : D} (hx : x ∈ l) :
    p.symm x ∈ l := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hn : 0 < l.length := List.length_pos_of_mem hx
  set j := (i + l.length - 1) % l.length
  have hj : j < l.length := Nat.mod_lt _ hn
  have hstep := h.2.2 j hj
  have hji : (j + 1) % l.length = i := by
    simp only [j]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + l.length - 1 + 1 = i + l.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have : p.symm l[i] = l[j] := by
    rw [Equiv.symm_apply_eq, hstep]
    congr 1
    exact hji.symm
  rw [this]
  exact List.getElem_mem hj

include inv dat in
/-- **The reading of the face beyond, before and after the merge**: the second sides of the stack in the one, the first
side of the root strip in the other, at the same place. -/
theorem merge_reading_split {w : WRec D} (hw : w ∈ pl.restW) (hkw : st.mgKz pl ∈ w.ds) :
    ∃ P Q, st.deco.reading w.ds = P ++ (stackSecond pl.ps).map Sum.inl ++ Q ∧
      (st.mgDeco pl).reading w.ds = P ++ pl.a.map Sum.inl ++ Q := by
  obtain ⟨S, hS⟩ := dat.seg_beyond inv
  have hwL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := by
    refine List.mem_append_left _ (List.mem_map.mpr ⟨w, ?_, rfl⟩)
    rw [dat.whites]; exact List.mem_cons_of_mem _ hw
  obtain ⟨cyc, -⟩ := inv.white_face hwL
  have hinv : Function.Involutive st.S.right := st.C.pairInvolutive
  have hpred : (facePerm st.S).symm (st.mgKz pl) = st.S.right (st.mgBeyond pl) := by
    rw [Equiv.symm_apply_eq]
    show st.mgKz pl = st.S.left (st.S.right (st.S.right (st.S.left⁻¹ (st.mgKz pl))))
    rw [hinv]; simp
  refine reading_split_seg st.deco (st.mgDeco pl) rfl rfl (st.mgBeyond pl) (fun x hx => ?_) hS ?_ (fun x => ?_)
    cyc.2.1 (show st.S.right (st.mgBeyond pl) ∈ w.ds from hpred ▸ cycleList_pred_mem cyc hkw)
  · show st.mgSeg pl x = st.seg x
    simp only [OState.mgSeg, Function.update_of_ne hx]
  · show st.mgSeg pl (st.mgBeyond pl) = _
    simp only [OState.mgSeg, Function.update_self, hS, List.drop_left' (List.length_map _)]
  · show st.S.right x = _ ↔ x = st.S.right _
    constructor
    · intro h; rw [← h, hinv]
    · intro h; rw [h, hinv]

/-- The pieces after the merge: the outer face on the surviving darts. -/
theorem merge_pieces {ds₀ : List D} (hp : st.pieces = [.face ds₀]) :
    (st.mgNext Kt move).pieces = [.face (pullList (move.cut st.C).flag ds₀)] := by
  show st.pieces.map (Piece.pullTo (move.cut st.C).flag) = _
  rw [hp]; rfl

/-- The outer reading of a state with one face piece, cleaned. -/
theorem canonU_outerReading_face {E : Type} [Fintype E] [DecidableEq E] (t : OState E) {ds : List E}
    (hp : t.pieces = [.face ds]) :
    (t.canonU Kt).frame.outerReading = afterMark (t.canonBase.deco.reading ds) markOne :=
  outerReading_face t.canonBase hp

/-- The legs of a rotated reading are the legs of the reading. -/
theorem mem_legs_afterMark {rd : List SymPlGH.Decision.Even.Open.Item} {m n : ℕ} :
    n ∈ itemLegs (afterMark rd m) ↔ n ∈ itemLegs rd := by
  unfold afterMark; rw [itemLegs_rotate, List.mem_rotate]

include inv dat in
/-- **The outer face beyond the stem after the merge**: as `merge_beyond_face`, for the outer face `ds₀` of the state
holding the dart of the deleted `P`. -/
theorem merge_beyond_outer (hSg : ∀ n ∈ stackSecond pl.ps, n ∉ st.strip.ghostLegsAll)
    (ha : ∀ n ∈ pl.a, n ∉ st.strip.ghostLegsAll) (hGnd : st.strip.ghostLegsAll.Nodup) {K : RecordKit}
    {r r' : Record} {nm nm' : Naming} {m m' : ℕ}
    (e : D ≃ Fin m) (e' : (move.cut st.C).Dart ≃ Fin m') (hdim : K.A.dim = Kt.dim)
    {ds₀ : List D} (hp : st.pieces = [.face ds₀]) (hkw : st.mgKz pl ∈ ds₀)
    (F : List ℕ) (X : List (List RItem)) (node node' : ℕ)
    (hf : FaceMatch K r nm e st.strip.canonBase.deco.entry st.ltr (F, X, node) ds₀ (st.strip.canonU Kt).outerMap
      (st.strip.canonU Kt).frame.outerReading)
    (hF : ∀ i ∈ F, i < m) (rank : ℕ → ℕ)
    (hDL : (dartsOf e' (F.map rank)).map (move.cut st.C).flag = dartsOf e F)
    (hcyc : IsCycleList (facePerm st.S) (dartsOf e F)) (hki : (e (st.mgKz pl)).val ∈ F)
    (f g : List RItem → List RItem)
    (hoff : ∀ (k : ℕ) (hk : k < X.length), k ≠ F.idxOf (e (st.mgKz pl)).val →
      readingLegs r'.program nm' (f X[k]) = readingLegs r.program nm X[k])
    (hon : ∀ (hk : F.idxOf (e (st.mgKz pl)).val < X.length), ∃ Rest,
      readingLegs r.program nm X[F.idxOf (e (st.mgKz pl)).val] =
        st.strip.canonBase.deco.fringeLegs (st.S.right (st.mgKz pl)) ++ stackSecond pl.ps ++ Rest ∧
      readingLegs r'.program nm' (g (f X[F.idxOf (e (st.mgKz pl)).val])) =
        st.strip.canonBase.deco.fringeLegs (st.S.right (st.mgKz pl)) ++ pl.a ++ Rest)
    (hLold : (readingLegs r.program nm (Record.faceReading (F, X, node))).Nodup)
    (hLnew : (readingLegs r'.program nm'
      (Record.faceReading (F.map rank, (X.map f).modify (F.idxOf (e (st.mgKz pl)).val) g, node'))).Nodup)
    (hnew : (itemLegs ((st.mgDeco pl).reading ds₀)).Nodup)
    (hold_sub : ∀ n ∈ itemLegs (st.deco.reading ds₀),
      n ∈ itemLegs ((st.mgDeco pl).reading ds₀) ∨ n ∈ stackSecond pl.ps)
    (hnew_sub : ∀ n ∈ itemLegs ((st.mgDeco pl).reading ds₀), n ∈ itemLegs (st.deco.reading ds₀) ∨ n ∈ pl.a)
    (ha_new : ∀ n ∈ pl.a, n ∈ itemLegs ((st.mgDeco pl).reading ds₀) ∨ n ∈ stackSecond pl.ps)
    (hSg_old : ∀ n ∈ readingLegs r.program nm (Record.faceReading (F, X, node)),
      n ∈ readingLegs r'.program nm'
        (Record.faceReading (F.map rank, (X.map f).modify (F.idxOf (e (st.mgKz pl)).val) g, node')) ∨
        n ∈ stackSecond pl.ps)
    (hcont : ∀ ℓ : ℕ → ℕ, (∀ n ∈ readingLegs r'.program nm'
        (Record.faceReading (F.map rank, (X.map f).modify (F.idxOf (e (st.mgKz pl)).val) g, node')),
          ℓ n < K.A.dim (st.ltr n).1) →
      contentMap K r' node' ((readingLegs r'.program nm'
        (Record.faceReading (F.map rank, (X.map f).modify (F.idxOf (e (st.mgKz pl)).val) g, node'))).map ℓ) =
        sumVars (fun n => Kt.dim (st.ltr n).1) (stackSecond pl.ps) (fun ℓ₁ =>
          pl.O ((stackSecond pl.ps).map ℓ₁).reverse (pl.a.map ℓ₁).reverse *
            contentMap K r node ((readingLegs r.program nm (Record.faceReading (F, X, node))).map ℓ₁)) ℓ) :
    FaceMatch K r' nm' e' (st.mgNext Kt move).strip.canonBase.deco.entry (st.mgNext Kt move).ltr
      (F.map rank, (X.map f).modify (F.idxOf (e (st.mgKz pl)).val) g, node') (pullList (move.cut st.C).flag ds₀)
      ((st.mgNext Kt move).strip.canonU Kt).outerMap ((st.mgNext Kt move).strip.canonU Kt).frame.outerReading := by
  set fl := (move.cut st.C).flag
  set i := F.idxOf (e (st.mgKz pl)).val
  set X' := (X.map f).modify i g
  set Lold := readingLegs r.program nm (Record.faceReading (F, X, node))
  set Lnew := readingLegs r'.program nm' (Record.faceReading (F.map rank, X', node'))
  set ldim : ℕ → ℕ := fun n => Kt.dim (st.ltr n).1
  set G := st.strip.ghostList
  have hG : (st.mgNext Kt move).strip.ghostList = G := merge_ghostList inv dat move
  have hltr : (st.mgNext Kt move).ltr = st.ltr := rfl
  have hpX : (st.mgNext Kt move).strip.pieces = [.face (pullList fl ds₀)] := merge_pieces (Kt := Kt) move hp
  have hps : st.strip.pieces = [.face ds₀] := hp
  obtain ⟨j, t, hds, hrd, hval⟩ := hf.names
  have hent := merge_beyond_entries inv dat move hSg ha e e' F hF rank hDL hcyc hki X r.program r'.program nm nm'
    hf.1 f g hoff hon
  have hds' : pullList fl ds₀ = (dartsOf e' (F.map rank)).rotate j := by
    rw [hds, ← hDL, ← List.map_rotate, pullList_map]
  obtain ⟨t', ht'⟩ := reading_rotate_of_match (r := r') (nm := nm') (f := (F.map rank, X', node')) hent j
  obtain ⟨T, hrd'⟩ : ∃ T, ((st.mgNext Kt move).strip.canonU Kt).frame.outerReading = (Lnew.map Sum.inl).rotate T := by
    rw [canonU_outerReading_face _ hpX]
    unfold afterMark
    rw [hds', ht', List.rotate_rotate]
    exact ⟨_, rfl⟩
  refine FaceMatch.of_names hent hds' hrd' hLnew fun ℓ hℓ => ?_
  -- membership of the legs of the outer readings
  have hpX0 : (st.mgNext Kt move).pieces = [.face (pullList fl ds₀)] := merge_pieces (Kt := Kt) move hp
  have hsurv : ∀ x ∈ ds₀, ∃ y, fl y = x := fun x hx => by
    rw [hds, List.mem_rotate, ← hDL] at hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨y, rfl⟩
  have hXread : (st.mgNext Kt move).deco.reading (pullList fl ds₀) = (st.mgDeco pl).reading ds₀ := by
    have := st.onCut_reading (move.cut st.C) (st.mgData Kt move) rfl (pullList fl ds₀)
    rw [pullList_map_of_surv _ hsurv] at this
    exact this
  have hmXo : ∀ n, n ∈ itemLegs (st.mgNext Kt move).strip.frame.outerReading ↔
      n ∈ itemLegs ((st.mgDeco pl).reading ds₀) := fun n => by
    rw [strip_outerReading _ hpX0, mem_legs_afterMark, itemLegs_filter_notMark, hXread]
  have hmXc : ∀ n, n ∈ itemLegs (st.mgNext Kt move).strip.canonBase.frame.outerReading ↔
      n ∈ itemLegs ((st.mgNext Kt move).strip.canonBase.deco.reading (pullList fl ds₀)) := fun n => by
    rw [outerReading_face (st.mgNext Kt move).strip.canonBase hpX, mem_legs_afterMark]
  have hmXs : ∀ n, n ∈ itemLegs ((st.mgNext Kt move).strip.deco.reading (pullList fl ds₀)) ↔
      n ∈ itemLegs ((st.mgDeco pl).reading ds₀) := fun n => by
    rw [merge_strip_reading move, pullList_map_of_surv _ hsurv, itemLegs_filter_notMark]
  have hmSo : ∀ n, n ∈ itemLegs st.strip.frame.outerReading ↔ n ∈ itemLegs (st.deco.reading ds₀) := fun n => by
    rw [strip_outerReading _ hp, mem_legs_afterMark, itemLegs_filter_notMark]
  have hmSr : ∀ n, n ∈ itemLegs st.frame.outerReading ↔ n ∈ itemLegs (st.deco.reading ds₀) := fun n => by
    rw [outerReading_face _ hp, mem_legs_afterMark]
  -- the outer reading after the merge, raw
  have hXo : itemLegs (st.mgNext Kt move).frame.outerReading = itemLegs (st.mgOuterReading pl) := by
    rw [outerReading_face _ hpX0, hXread]
    unfold OState.mgOuterReading
    rw [outerReading_face' (st.mgDeco pl) hp _ rfl rfl]
  have hNc : itemLegs (st.mgNext Kt move).strip.canonBase.frame.outerReading = Lnew.rotate T := by
    show itemLegs ((st.mgNext Kt move).strip.canonU Kt).frame.outerReading = _
    rw [hrd', ← List.map_rotate, itemLegs_map_inl]
  have hNcs : itemLegs st.strip.canonBase.frame.outerReading = Lold.rotate t := by
    show itemLegs (st.strip.canonU Kt).frame.outerReading = _
    rw [hrd, ← List.map_rotate, itemLegs_map_inl]
  have hnewO : (itemLegs (st.mgOuterReading pl)).Nodup := by
    unfold OState.mgOuterReading
    rw [outerReading_face' (st.mgDeco pl) hp _ rfl rfl]
    unfold afterMark; rw [itemLegs_rotate]; exact List.nodup_rotate.mpr hnew
  have hmNO : ∀ n, n ∈ itemLegs (st.mgOuterReading pl) ↔ n ∈ itemLegs ((st.mgDeco pl).reading ds₀) := fun n => by
    unfold OState.mgOuterReading
    rw [outerReading_face' (st.mgDeco pl) hp _ rfl rfl, mem_legs_afterMark]
  -- the map after the merge on the names
  rw [← hNc]
  show ghostCapMap (fun n => Kt.dim ((st.mgNext Kt move).ltr n).1) (st.mgNext Kt move).strip.ghostList
    (itemLegs (st.mgNext Kt move).strip.frame.outerReading)
    (itemLegs (st.mgNext Kt move).strip.canonBase.frame.outerReading) (st.mgNext Kt move).strip.outerMap _ = _
  have hsubX : ∀ n ∈ itemLegs (st.mgNext Kt move).strip.frame.outerReading,
      n ∈ itemLegs (st.mgNext Kt move).strip.canonBase.frame.outerReading ∨
        n ∈ (readers (st.mgNext Kt move).strip.ghostList
          (itemLegs (st.mgNext Kt move).strip.frame.outerReading)).flatMap CTree.legs := by
    intro n hn
    rcases canonBase_names_sub (st.mgNext Kt move).strip (pullList fl ds₀) n
      ((hmXs n).mpr ((hmXo n).mp hn)) with h' | h'
    · exact .inl ((hmXc n).mpr h')
    · refine .inr ?_
      rwa [readers_congr_mem' _ fun g _ m _ => (hmXs m).trans (hmXo m).symm] at h'
  rw [ghostCapMap_names _ _ (by rw [hNc]; exact List.nodup_rotate.mpr hLnew) hsubX _ ℓ, hG, hltr]
  rw [ghostCapV_congr_F _ _ _ fun ℓ' => strip_outer_names _ hpX0 ℓ']
  have hmo : (st.mgNext Kt move).outerMap = st.mgCompose pl Kt (itemLegs st.frame.outerReading)
      (itemLegs (st.mgOuterReading pl)) st.outerMap := by
    show st.mgOuterMap pl Kt = _
    unfold OState.mgOuterMap
    rw [if_pos (by rw [hp]; simpa [facePieces] using hkw)]
  rw [hmo, hXo]
  rw [ghostCapV_congr_F _ _ _ fun ℓ' => mgCompose_names st pl Kt hnewO
    (fun n hn => (hold_sub n ((hmSr n).mp hn)).imp_left (hmNO n).mpr)
    (fun n hn => (ha_new n hn).imp_left (hmNO n).mpr) st.outerMap ℓ']
  have hrdr : readers G (itemLegs (st.mgNext Kt move).strip.frame.outerReading) =
      readers G (itemLegs st.frame.outerReading) := by
    refine readers_congr_mem' G fun g hg n hn => ?_
    have hng : n ∈ st.strip.ghostLegsAll := List.mem_flatMap.mpr ⟨g, hg, hn⟩
    rw [hmXo, hmSr]
    constructor
    · intro h; rcases hnew_sub n h with h' | h'
      · exact h'
      · exact absurd hng (ha n h')
    · intro h; rcases hold_sub n h with h' | h'
      · exact h'
      · exact absurd hng (hSg n h')
  have hRL : ∀ n ∈ (readers G (itemLegs st.frame.outerReading)).flatMap CTree.legs, n ∈ st.strip.ghostLegsAll :=
    fun n hn => by
      obtain ⟨g, hg, hng⟩ := List.mem_flatMap.mp hn
      exact List.mem_flatMap.mpr ⟨g, List.mem_of_mem_filter hg, hng⟩
  have hndR : ((readers G (itemLegs st.frame.outerReading)).flatMap CTree.legs ++ stackSecond pl.ps).Nodup := by
    refine List.nodup_append.mpr ⟨hGnd.sublist ((List.filter_sublist (l := G)).flatMap _), ?_, ?_⟩
    · exact (List.nodup_append.mp (List.nodup_append.mp (dat.acd_ok inv).1).2.1).2.1
    · intro n hn n' hn' e₀
      subst e₀
      exact hSg n hn' (hRL n hn)
  rw [ghostCapV_sum_comm ldim G (stackSecond pl.ps) hrdr hndR _ _ (fun ℓ₁ ℓ₂ h => by
    have hm : ∀ l : List ℕ, (∀ n ∈ l, n ∉ st.strip.ghostLegsAll) → l.map ℓ₁ = l.map ℓ₂ := fun l hl =>
      List.map_congr_left fun n hn => h n fun h' => hl n hn (hRL n h')
    simp only [hm _ hSg, hm _ ha])]
  have hℓ' : ∀ n ∈ Lnew, ℓ n < K.A.dim (st.ltr n).1 := hℓ
  rw [hcont ℓ hℓ']
  refine sumVars_congr_on ldim (stackSecond pl.ps) _ _ ℓ fun ℓ₁ hv => ?_
  congr 1
  have hv₁ : ∀ n ∈ Lold, ℓ₁ n < K.A.dim (st.ltr n).1 := fun n hn => by
    by_cases hs : n ∈ stackSecond pl.ps
    · rw [hdim]; exact hv.1 n hs
    · rw [hv.2 n hs]
      rcases hSg_old n hn with h' | h'
      · exact hℓ' n h'
      · exact absurd h' hs
  have hsubS : ∀ n ∈ itemLegs st.strip.frame.outerReading,
      n ∈ itemLegs st.strip.canonBase.frame.outerReading ∨
        n ∈ (readers st.strip.ghostList (itemLegs st.strip.frame.outerReading)).flatMap CTree.legs := by
    intro n hn
    have hn' : n ∈ itemLegs (st.strip.deco.reading ds₀) := by
      rw [OState.strip_deco, Deco.stripSeg_reading, itemLegs_filter_notMark]; exact (hmSo n).mp hn
    rcases canonBase_names_sub st.strip ds₀ n hn' with h' | h'
    · exact .inl (by rw [outerReading_face st.strip.canonBase hps, mem_legs_afterMark]; exact h')
    · refine .inr ?_
      rwa [readers_congr_mem' _ fun g _ m _ => by
        rw [OState.strip_deco, Deco.stripSeg_reading, itemLegs_filter_notMark, hmSo]] at h'
  rw [← hval ℓ₁ hv₁, ← hNcs]
  show _ = ghostCapMap (fun n => Kt.dim (st.ltr n).1) st.strip.ghostList (itemLegs st.strip.frame.outerReading)
    (itemLegs st.strip.canonBase.frame.outerReading) st.strip.outerMap _
  rw [ghostCapMap_names _ _ (by rw [hNcs]; exact List.nodup_rotate.mpr hLold) hsubS _ ℓ₁,
    ghostCapV_congr_F _ _ _ fun ℓ' => strip_outer_names st hp ℓ']
  exact ghostCapV_congr_names _ _ (fun n => by rw [hmSr, hmSo]) _ _

end Beyond

end SymPlGH.Paper.Section14Record
