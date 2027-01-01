module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesDelim
public import SymPlGH.Paper.Section14RecordNormRecEntries

/-!
# The run of an entry between its corners (proof of Lemma 14.23)

The contour of the tree of the diagram is the contour of the record tree with every item spelt out by its legs
(`cexp`). A run of legs between two corners of the diagram's contour is the spelling of a run of items between the
same corners of the record tree (`delim_of_cexp`). So the items of an entry are the items of the stretch on the edge
of its dart, then the run of the contour of the tree of its vertex between the two black corners next to its white
corner (`entry_delim`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- The left end of a run of legs: nothing before it, or the corner `c`. -/
def LeftEndS (c : Option ℕ) (CA : List (ℕ ⊕ ℕ)) : Prop :=
  match c with
  | none => CA = []
  | some c => ∃ CA₀, CA = CA₀ ++ [.inr c]

/-- The right end of a run of legs: nothing after it, or the corner `c`. -/
def RightEndS (c : Option ℕ) (CB : List (ℕ ⊕ ℕ)) : Prop :=
  match c with
  | none => CB = []
  | some c => ∃ CB₀, CB = .inr c :: CB₀

theorem cexp_inl (ws : WordProgram) (nm : Naming) (it : RItem) :
    cexp ws nm (.inl it) = (it.legs ws nm).map Sum.inl := rfl

theorem split_map_inl {A X : List ℕ} {B Y : List (ℕ ⊕ ℕ)} {c : ℕ}
    (h : A.map Sum.inl ++ B = X.map Sum.inl ++ .inr c :: Y) : ∃ X', X = A ++ X' ∧ B = X'.map Sum.inl ++ .inr c :: Y := by
  induction A generalizing X with
  | nil => exact ⟨X, rfl, by simpa using h⟩
  | cons a A ih =>
    cases X with
    | nil => simp at h
    | cons x X =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Sum.inl.injEq] at h
      obtain ⟨X', h₁, h₂⟩ := ih h.2
      exact ⟨X', by rw [h.1, h₁]; rfl, h₂⟩

/-- **The first corner of a spelt-out contour.** -/
theorem first_corner (ws : WordProgram) (nm : Naming) :
    ∀ (L : List (RItem ⊕ ℕ)) (X : List ℕ) (c : ℕ) (Y : List (ℕ ⊕ ℕ)),
      L.flatMap (cexp ws nm) = X.map Sum.inl ++ .inr c :: Y →
      ∃ (G : List RItem) (L₄ : List (RItem ⊕ ℕ)), L = G.map Sum.inl ++ .inr c :: L₄ ∧ G.flatMap (RItem.legs ws nm) = X ∧ L₄.flatMap (cexp ws nm) = Y
  | [], X, c, Y, h => by simp at h
  | .inr c' :: L, X, c, Y, h => by
    cases X with
    | nil =>
      simp only [List.flatMap_cons, cexp, List.map_nil, List.nil_append, List.singleton_append,
        List.cons.injEq, Sum.inr.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨[], L, rfl, rfl, h⟩
    | cons x X => simp [cexp] at h
  | .inl it :: L, X, c, Y, h => by
    rw [List.flatMap_cons, cexp_inl] at h
    obtain ⟨X', rfl, h'⟩ := split_map_inl h
    obtain ⟨G, L₄, e, hG, hL⟩ := first_corner ws nm L X' c Y h'
    exact ⟨it :: G, L₄, by rw [e]; rfl, by simp [hG], hL⟩

/-- A spelt-out contour without corners is the spelling of items. -/
theorem no_corner (ws : WordProgram) (nm : Naming) : ∀ (L : List (RItem ⊕ ℕ)) (X : List ℕ),
    L.flatMap (cexp ws nm) = X.map Sum.inl → ∃ G : List RItem, L = G.map Sum.inl ∧ G.flatMap (RItem.legs ws nm) = X
  | [], X, h => by
    have : X = [] := by simpa using h.symm
    exact ⟨[], rfl, by simp [this]⟩
  | .inr c :: L, X, h => by
    simp only [List.flatMap_cons, cexp, List.singleton_append] at h
    exfalso
    have : Sum.inr c ∈ X.map (Sum.inl : ℕ → ℕ ⊕ ℕ) := by rw [← h]; exact List.mem_cons_self
    simp at this
  | .inl it :: L, X, h => by
    rw [List.flatMap_cons, cexp_inl] at h
    have hl : (it.legs ws nm).length ≤ X.length := by
      have := congrArg List.length h; simp at this; omega
    have e₁ : X.take (it.legs ws nm).length = it.legs ws nm := by
      have := congrArg (List.take (it.legs ws nm).length) h
      simp only [List.take_left' (List.length_map _), ← List.map_take] at this
      exact (List.map_injective_iff.mpr Sum.inl_injective this).symm
    have e₂ : L.flatMap (cexp ws nm) = (X.drop (it.legs ws nm).length).map Sum.inl := by
      have := congrArg (List.drop (it.legs ws nm).length) h
      simpa only [List.drop_left' (List.length_map _), ← List.map_drop] using this
    obtain ⟨G, rfl, hG⟩ := no_corner ws nm L _ e₂
    refine ⟨it :: G, rfl, ?_⟩
    rw [List.flatMap_cons, hG]
    conv_rhs => rw [← List.take_append_drop (it.legs ws nm).length X]
    rw [e₁]

theorem corners_flatMap_cexp (ws : WordProgram) (nm : Naming) : ∀ L : List (RItem ⊕ ℕ),
    (L.flatMap (cexp ws nm)).filterMap (fun x => x.getRight?) = L.filterMap fun x => x.getRight?
  | [] => rfl
  | .inl it :: L => by
    rw [List.flatMap_cons, List.filterMap_append, corners_flatMap_cexp ws nm L, cexp_inl]
    simp [List.filterMap_map, Function.comp_def, List.filterMap_cons]
  | .inr c :: L => by
    rw [List.flatMap_cons, List.filterMap_append, corners_flatMap_cexp ws nm L]
    simp [cexp]

/-- **A run of legs between corners is the spelling of a run of items between the same corners.** -/
theorem delim_of_cexp (ws : WordProgram) (nm : Naming) {L : List (RItem ⊕ ℕ)}
    (hcn : (L.filterMap fun x => x.getRight?).Nodup) {c₁ c₂ : Option ℕ} {CA CB : List (ℕ ⊕ ℕ)} {g : List ℕ}
    (h : L.flatMap (cexp ws nm) = CA ++ g.map Sum.inl ++ CB) (hA : LeftEndS c₁ CA) (hB : RightEndS c₂ CB) :
    ∃ G, Delim c₁ c₂ G L ∧ G.flatMap (RItem.legs ws nm) = g := by
  -- the part after the left end
  obtain ⟨L₁, L₂, hL, hL₂, hA'⟩ : ∃ L₁ L₂ : List (RItem ⊕ ℕ), L = L₁ ++ L₂ ∧
      L₂.flatMap (cexp ws nm) = g.map Sum.inl ++ CB ∧ LeftEnd c₁ L₁ := by
    cases c₁ with
    | none =>
      simp only [LeftEndS] at hA; subst hA
      exact ⟨[], L, rfl, by simpa using h, rfl⟩
    | some c =>
      obtain ⟨CA₀, rfl⟩ := hA
      have hc : Sum.inr c ∈ L := by
        have hm : Sum.inr c ∈ L.flatMap (cexp ws nm) := by rw [h]; simp
        obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hm
        rcases x with it | c'
        · simp [cexp] at hm
        · simp only [cexp, List.mem_singleton, Sum.inr.injEq] at hm; subst hm; exact hx
      obtain ⟨M₁, M₂, rfl⟩ := List.append_of_mem hc
      have hnd := hcn
      simp only [List.filterMap_append, List.filterMap_cons, Sum.getRight?_inr, List.nodup_append,
        List.nodup_cons] at hnd
      have hM₁ : c ∉ M₁.filterMap fun x => x.getRight? := fun hm => hnd.2.2 c hm c (List.mem_cons_self) rfl
      have e' : M₁.flatMap (cexp ws nm) ++ (.inr c : ℕ ⊕ ℕ) :: M₂.flatMap (cexp ws nm) =
          CA₀ ++ (.inr c : ℕ ⊕ ℕ) :: (g.map Sum.inl ++ CB) := by
        have h' := h
        simp only [List.flatMap_append, List.flatMap_cons, cexp, List.singleton_append] at h'
        rw [h']; simp
      have hn₁ : (Sum.inr c : ℕ ⊕ ℕ) ∉ M₁.flatMap (cexp ws nm) := fun hm => hM₁ (by
        rw [← corners_flatMap_cexp ws nm M₁]; exact List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
      have hn₂ : (Sum.inr c : ℕ ⊕ ℕ) ∉ M₂.flatMap (cexp ws nm) := fun hm => hnd.2.1.1 (by
        rw [← corners_flatMap_cexp ws nm M₂]; exact List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
      obtain ⟨-, e₂⟩ := split_of_once e'.symm hn₁ hn₂
      exact ⟨M₁ ++ [(.inr c : RItem ⊕ ℕ)], M₂, by simp, e₂.symm, ⟨M₁, rfl⟩⟩
  cases c₂ with
  | none =>
    simp only [RightEndS] at hB; subst hB
    obtain ⟨G, rfl, hG⟩ := no_corner ws nm L₂ g (by simpa using hL₂)
    exact ⟨G, ⟨L₁, [], by simp [hL], hA', rfl⟩, hG⟩
  | some c' =>
    obtain ⟨CB₀, rfl⟩ := hB
    obtain ⟨G, L₄, rfl, hG, -⟩ := first_corner ws nm L₂ g c' CB₀ hL₂
    exact ⟨G, ⟨L₁, .inr c' :: L₄, by simp [hL], hA', ⟨L₄, rfl⟩⟩, hG⟩

/-! ## The run of an entry -/

section Entries

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **The items of an entry, with the corners of their run**: the entry of the `k`-th dart `w` of a face (with the
dart `w'` before it) is the items of the stretch on the edge of `w`, then the run of the contour of the tree of the
vertex `u` of the white corner at `right w'`, between the black corners next to it in `u` (or the ends). -/
theorem entry_delim (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hs : StageInv K letters r)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {ds : List Dt} {R : List ℕ → ℂ}
    {reading : List (ℕ ⊕ ℕ)} (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f ds R reading)
    (hwhite : ∀ w ∈ ds, st.C.faceColour w = false) (k : ℕ) (hk : k < f.2.1.length) (hkD : k < (dartsOf e f.1).length) :
    ∃ (u : VRec Dt) (A B : List Dt), u ∈ st.verts ∧
      u.ds = A ++ st.S.right (((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))[k]'(by simp; omega)) :: B ∧
      ∃ tr, ((e u.root).val, tr) ∈ r.vertexTrees ∧ ∃ G,
        f.2.1[k] = r.stretchItems (e (st.S.right ((dartsOf e f.1)[k]))).val ++ G ∧
        Delim (A.getLast?.map st.cname) (B.head?.map st.cname) G tr.citems := by
  obtain ⟨hF, j, t₀, hds, -, -⟩ := hm
  set D := dartsOf e f.1 with hD
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hs.facesNodup.2.1 f hf i hi
  have hval := dartsOf_val_norm e f.1 hlt
  have hlen : f.2.1.length = f.1.length := hs.facesNodup.2.2 f hf
  have hzip : k < (D.zip (D.rotate (D.length - 1))).length := by simp; omega
  have hent := (List.forall₂_iff_get.mp hF).2 k hzip hk
  simp only [List.get_eq_getElem, List.getElem_zip] at hent
  set w := D[k]
  set w' := (D.rotate (D.length - 1))[k]'(by simp; omega)
  have hew : (e w).val = f.1[k]'(by omega) := by
    have := congrArg (·[k]?) hval
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem hkD, List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  have hstart := hs.entriesStart f hf (f.1[k]'(by omega), f.2.1[k]) (by
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp; omega, by simp⟩)
  obtain ⟨rest, hrest⟩ := hstart
  simp only at hrest
  have hR := hd.2.1.2.1 w
  have hSI : r.stretchItems (r.graph.right.getD (f.1[k]'(by omega)) 0) = r.stretchItems (e (st.S.right w)).val := by
    rw [hR, hew]
  rw [hSI] at hrest
  have hlegsF := fringe_legs hd hs (st.S.right w)
  have hsegeq : st.seg (st.S.right w') = (readingLegs r.program nm rest).map Sum.inl := by
    have h' := hent
    simp only [Deco.entry, OState.frame, OState.deco, Deco.fringeLegs] at h'
    rw [hlegsF, ← hrest, readingLegs_append, List.map_append] at h'
    exact List.append_cancel_left h'
  set c := st.S.right w'
  have hw'mem : w' ∈ ds := by
    rw [hds, List.mem_rotate]
    exact List.mem_rotate.mp (List.getElem_mem _)
  have hcw : st.black c = false := by rw [OState.black_right]; exact hwhite w' hw'mem
  obtain ⟨u, hu', hcu⟩ := uinv_white_mem hu hcw
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hcu
  have halt := uinv_altDarts hu hu'
  rw [hAB] at halt
  obtain ⟨hA, hB⟩ := altDarts_split halt hcw
  have hitems := hu.items u hu'
  rw [hAB, flatten_map_split] at hitems
  have hcc : st.cornerItems c = (readingLegs r.program nm rest).map Sum.inl := by
    simp [OState.cornerItems, hcw, hsegeq]
  rw [hcc] at hitems
  -- the record tree of the vertex
  obtain ⟨vs, hperm, hvs⟩ := hd.2.1.2.2.2.2.2.1
  obtain ⟨vr, hvr, hroot, hmatch⟩ : ∃ vr ∈ r.vertexTrees, (e u.root).val = vr.1 ∧
      CTree.Matches Kt (st.C.shore u.root) u.tree (vr.2.toCTree r.program nm) := by
    have hu'' : u ∈ vs := hperm.mem_iff.mpr hu'
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hu''
    exact ⟨r.vertexTrees[n]'(by rw [← hvs.length_eq]; exact hn), List.getElem_mem _,
      ((List.forall₂_iff_get.mp hvs).2 n hn _).1, ((List.forall₂_iff_get.mp hvs).2 n hn _).2⟩
  have hvt : vr.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hvr)
  rw [hmatch.1.1, RTree.items_toCTree _ _ _ (hs.fit _ hvt)] at hitems
  have hcn : (vr.2.citems.filterMap fun x => x.getRight?).Nodup := by
    rw [RTree.citems_corners, ← RTree.leaves_toCTree r.program nm, ← hmatch.1.leaves]
    have := hu.leaves_nodup
    rw [List.flatMap_def] at this
    exact this.sublist (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun v : VRec Dt => v.tree.leaves) hu'))
  obtain ⟨G, hG, hGl⟩ := delim_of_cexp r.program nm hcn hitems (c₁ := A.getLast?.map st.cname)
    (c₂ := B.head?.map st.cname) (by
      rcases hA with rfl | ⟨A₀, a, rfl, ha⟩
      · rfl
      · rw [show (A₀ ++ [a]).getLast?.map st.cname = some (st.cname a) by simp]
        exact ⟨(A₀.map st.cornerItems).flatten, by simp [OState.cornerItems, ha]⟩) (by
      rcases hB with rfl | ⟨b, B₀, rfl, hb⟩
      · rfl
      · rw [show (b :: B₀).head?.map st.cname = some (st.cname b) by simp]
        exact ⟨(B₀.map st.cornerItems).flatten, by simp [OState.cornerItems, hb]⟩)
  refine ⟨u, A, B, hu', hAB, vr.2, by rw [hroot]; exact hvr, G, ?_, hG⟩
  rw [← hrest]
  congr 1
  obtain ⟨hnd, hne⟩ := items_legs_nodup hd hu hs
  refine items_eq_of_legs hnd hne rest G (fun x hx => ?_) (fun x hx => ?_) hGl.symm
  · refine hs.itemsOfTrees x ?_
    refine List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨f.2.1[k], List.getElem_mem hk, ?_⟩⟩
    rw [← hrest]; exact List.mem_append_right _ hx
  · have := (Delim.mem_runs hG)
    refine List.mem_flatMap.mpr ⟨vr.2, hvt, ?_⟩
    rw [RTree.ritems_eq]
    exact List.mem_filterMap.mpr ⟨_, mem_of_mem_runs this hx, rfl⟩

end Entries

end SymPlGH.Paper.Section14Record
