module

public import SymPlGH.Decision.Even.Open.StateM2Trees
public import SymPlGH.Decision.Even.Open.RegionPlane

/-!
# The white regions after M2

Lemma 14.8 (the contraction) and Theorem 42.1: after M2 (`OState.m2Next`) every white list is read as
before or with the block of the new legs inserted in the entry of `ra` (`m2_readChange`, from the change of the
decorations `OState.m2Change` and the readings `m2_reading_W`, `m2_reading_other`); the region maps with the cup
inserted are plane (`m2_region_mem`, by `cup_insertF_mem`) and the inner regions keep no mark (`m2_inner_marks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The last entry of a cycle list is moved to the first. -/
theorem IsCycleList.apply_getLast {α : Type} {p : Equiv.Perm α} {x : α} {l : List α} (h : IsCycleList p (x :: l)) :
    p ((x :: l).getLast (List.cons_ne_nil x l)) = x := by
  have hl : (x :: l).length - 1 < (x :: l).length := by simp
  rw [List.getLast_eq_getElem, h.2.2 _ hl]
  simp

omit [Fintype D] [DecidableEq D] in
/-- An item of a chain of entries lies in the entry of a dart of the run, with a dart of the run or the dart before. -/
theorem Deco.mem_chain {dc : Deco D} : ∀ {p : D} {L : List D} {x : Item}, x ∈ dc.chain p L →
    ∃ w ∈ L, ∃ w' ∈ p :: L, x ∈ dc.entry w w'
  | _, [], _, h => by simp [Deco.chain] at h
  | p, w :: ws, x, h => by
      simp only [Deco.chain, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨u, hu, u', hu', hx⟩ := Deco.mem_chain h
        refine ⟨u, List.mem_cons_of_mem _ hu, u', ?_, hx⟩
        rcases List.mem_cons.mp hu' with e | e
        · rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
      · exact ⟨w, List.mem_cons_self, p, List.mem_cons_self, h⟩

omit [Fintype D] [DecidableEq D] in
/-- An item of the reading of a list lies in the entry of one of its darts, with another of its darts. -/
theorem Deco.mem_reading {dc : Deco D} {L : List D} {x : Item} (h : x ∈ dc.reading L) :
    ∃ w ∈ L, ∃ w' ∈ L, x ∈ dc.entry w w' := by
  unfold Deco.reading at h
  cases hl : L.getLast? with
  | none => rw [hl] at h; simp at h
  | some g =>
    rw [hl] at h
    obtain ⟨w, hw, w', hw', hx⟩ := Deco.mem_chain h
    refine ⟨w, hw, w', ?_, hx⟩
    rcases List.mem_cons.mp hw' with e | e
    · rw [e]; exact List.mem_of_getLast? hl
    · exact e

section Regions

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {d : D} (move : M2At st.S st.markedP d)
  (hd : st.black d = true) (normal : M2Normal st d) (yf ys : List ℕ)

include inv in
/-- **The legs read in a white list are legs of the state**: the fringes of the edges of a white face lie on black
faces, its corners are white corners of vertices. -/
theorem StateInv.reading_legs {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) :
    ∀ n ∈ itemLegs (st.deco.reading L), n ∈ st.legs := by
  intro n hn
  obtain ⟨cyc, colour⟩ : IsCycleList (facePerm st.S) L ∧ ∀ x ∈ L, st.C.faceColour x = false := by
    rcases List.mem_append.mp hL with h | h
    · exact inv.records.whiteCycle L h
    · exact inv.records.outerCycle L h
  rw [← inv.legs_obj.mem_iff]
  obtain ⟨x, hx, hxn⟩ := List.mem_filterMap.mp hn
  have hxe : x = Sum.inl n := by
    cases x with
    | inl n' => simp only [Sum.getLeft?_inl, Option.some.injEq] at hxn; rw [hxn]
    | inr _ => simp at hxn
  subst hxe
  obtain ⟨w, hw, w', hw', hxe⟩ := Deco.mem_reading hx
  simp only [Deco.entry, List.mem_append, List.mem_map, OState.deco] at hxe
  unfold OState.objLegs
  rcases hxe with ⟨n', hn', e⟩ | hseg
  · cases e
    have colour' : st.C.faceColour (st.S.right w) = true := by
      rw [st.C.colourAcrossEdge, colour w hw]; rfl
    have hcov := inv.records.face_cover (st.S.right w)
    rw [List.flatten_append, List.flatten_append, List.mem_append, List.mem_append] at hcov
    have hb : st.S.right w ∈ st.blacks.flatten := by
      rcases hcov with (h | h) | h
      · exact h
      · obtain ⟨M, hM, hxM⟩ := List.mem_flatten.mp h
        rw [(inv.records.whiteCycle M hM).2 _ hxM] at colour'; exact absurd colour' (by decide)
      · obtain ⟨M, hM, hxM⟩ := List.mem_flatten.mp h
        rw [(inv.records.outerCycle M hM).2 _ hxM] at colour'; exact absurd colour' (by decide)
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨st.S.right w, hb, hn'⟩))
  · have white : st.black (st.S.right w') = false := by
      change st.C.faceColour (st.S.left (st.S.right w')) = false
      exact colour _ (cyc.apply_mem hw')
    have hcov := inv.records.vertCover (st.S.right w')
    rw [List.flatMap_map] at hcov
    obtain ⟨v, hv, hmem⟩ := List.mem_flatMap.mp hcov
    have hds : st.S.right w' ∈ v.ds := by
      rcases List.mem_cons.mp hmem with h | h
      · have h' : st.S.right w' = v.root := h
        have := inv.root_black hv
        rw [← h', white] at this
        exact absurd this (by decide)
      · exact h
    have hit : Sum.inl n ∈ v.tree.items := by
      rw [inv.items v hv]
      refine List.mem_flatten.mpr ⟨st.cornerItems (st.S.right w'), List.mem_map.mpr ⟨_, hds, rfl⟩, ?_⟩
      simp only [OState.cornerItems, white, Bool.false_eq_true, ↓reduceIte]
      exact hseg
    have hleg : n ∈ v.tree.legs := by
      rw [CTree.legs_eq_items]
      exact List.mem_filterMap.mpr ⟨_, hit, rfl⟩
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, hleg⟩))

/-- **The change of the decorations at M2**: the edge `a`, the first white corner `h` of the merged vertex, the merged
white corner `rg`, the new legs and the merged contents `Sm`. -/
def OState.m2Change (st : OState D) (d : D) (yf ys : List ℕ)
    (hren : (intervalLegs (st.m2Fz d)).map (renameTo (intervalLegs (st.m2Fz d)) yf) = yf) :
    M2Change st.deco (st.m2Deco d yf ys) where
  a := st.m2Pa d
  h := st.m2h d
  rg := st.m2rg d
  yf := yf
  ys := ys
  Sm := st.m2Sm d
  right' := rfl
  fringes_other e he := by
    simp only [Deco.fringeLegs, OState.m2Deco, OState.deco, Function.update_of_ne he]
  fringes_a := by
    simp only [Deco.fringeLegs, OState.m2Deco, OState.deco, Function.update_self, List.flatMap_append]
    congr 1
    show intervalLegs (m2Renamed (st.m2Fz d) yf) = yf
    rw [m2Renamed, intervalLegs_mapLegs, hren]
  seg_other e h₁ h₂ := by
    show st.m2Seg d ys e = st.seg e
    unfold OState.m2Seg
    by_cases hh : st.m2h d = st.m2rg d <;> simp [hh, h₁, h₂]
  seg_rg hne := by
    show st.m2Seg d ys (st.m2rg d) = st.m2Sm d
    simp [OState.m2Seg, hne, Ne.symm hne]
  seg_h hne := by
    show st.m2Seg d ys (st.m2h d) = ys.reverse.map Sum.inl ++ st.seg (st.m2h d)
    simp [OState.m2Seg, hne]
  seg_hrg heq := by
    show st.m2Seg d ys (st.m2rg d) = ys.reverse.map Sum.inl ++ st.m2Sm d
    simp [OState.m2Seg, heq]

include inv move hd normal in
/-- The legs of the interval are renamed to `yf`. -/
theorem m2_rename (fresh : M2Fresh Kt st d yf ys) :
    (intervalLegs (st.m2Fz d)).map (renameTo (intervalLegs (st.m2Fz d)) yf) = yf := by
  have hY := m2_intervalWord inv move hd normal
  have hf' : yf.map st.ltr = (intervalLegs (st.m2Fz d)).map st.ltr := fresh.letters_f.trans hY
  have lenf : (intervalLegs (st.m2Fz d)).length = yf.length := by
    have := congrArg List.length hf'
    simp only [List.length_map] at this
    exact this.symm
  exact map_renameTo _ _ (m2_interval_nodup inv normal) lenf

include inv normal in
/-- **The vertex `x` has degree two** exactly when the first white corner of the merged vertex is `rg`, exactly when
the dart after `b` around `x` is `ra`. -/
theorem m2_h_eq_rg_iff : st.m2h d = st.m2rg d ↔ st.S.left (st.S.right d) = st.S.left⁻¹ (st.S.right d) := by
  obtain ⟨t, t', hX, -, -, bT, -, -, -, hnil, hcons⟩ := m2_merged_darts inv normal
  have cyc := inv.records.vertCycle ((st.m2PX d).root, (st.m2PX d).ds) (List.mem_map.mpr ⟨_, normal.memX, rfl⟩)
  change IsCycleList st.S.left⁻¹ ((st.m2PX d).root :: (st.m2PX d).ds) at cyc
  rw [normal.rootX, hX] at cyc
  have step := cyc.pow_head 1 (by simp)
  rw [pow_one] at step
  rcases t with _ | ⟨h₀, t₂⟩
  · simp only [List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero] at step
    refine ⟨fun _ => ?_, fun _ => hnil rfl⟩
    have e1 : st.S.left (st.S.left⁻¹ (st.S.left⁻¹ (st.S.right d))) = st.S.left⁻¹ (st.S.right d) := by simp
    rw [step] at e1
    exact e1
  · simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at step
    obtain ⟨-, hne⟩ := hcons h₀ t₂ rfl
    refine ⟨fun e => absurd e hne, fun e => ?_⟩
    exfalso
    apply bT
    have : st.S.left⁻¹ (st.S.left⁻¹ (st.S.right d)) = st.S.right d := by
      rw [← e]; simp
    rw [← this, step]
    exact List.mem_cons_self

include inv move hd normal in
/-- **Every white list reads as before M2, or with the block of the new legs inserted in the entry of `ra`.** -/
theorem m2_readChange (hren : (intervalLegs (st.m2Fz d)).map (renameTo (intervalLegs (st.m2Fz d)) yf) = yf)
    {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) :
    ReadChange st.deco (st.m2Deco d yf ys) (OState.m2Tr d) (st.S.left⁻¹ (st.S.right d))
      ((yf ++ ys.reverse).map Sum.inl) L := by
  set m := st.m2Change d yf ys hren with hm
  have cyc : IsCycleList (facePerm st.S) L := by
    rcases List.mem_append.mp hL with h | h
    · exact (inv.records.whiteCycle L h).1
    · exact (inv.records.outerCycle L h).1
  have hinv : Function.Involutive st.deco.right := st.C.pairInvolutive
  have hra : st.deco.right (st.S.left⁻¹ (st.S.right d)) = m.a := rfl
  have hdeg := m2_h_eq_rg_iff inv normal
  have hh : m.h ≠ m.rg → st.deco.right (st.S.right (st.m2h d)) = m.h ∧
      facePerm st.S (st.S.right (st.m2h d)) = st.S.left⁻¹ (st.S.right d) := by
    intro hne
    refine ⟨st.C.pairInvolutive _, ?_⟩
    have hh' : st.m2h d = st.S.left⁻¹ (st.S.left⁻¹ (st.S.right d)) := by
      change st.m2h d ≠ st.m2rg d at hne
      unfold OState.m2h at hne ⊢
      by_cases hl : (st.m2PX d).ds.length = 1
      · rw [ite_eq_left hl] at hne; exact absurd rfl hne
      · rw [ite_eq_right hl]
    change st.S.left (st.S.right (st.S.right (st.m2h d))) = _
    rw [st.C.pairInvolutive, hh']
    simp
  obtain ⟨k₁, -, -, k₄⟩ := m2_keep_ra move
  by_cases hdL : d ∈ L
  · obtain ⟨L₄, hL₄⟩ := normal.white L hL hdL
    have ne := (m2_white_list inv move hd normal hL).2.1
    have tr : OState.m2Tr d L = L₄ := by
      unfold OState.m2Tr
      rw [ite_eq_left hdL, hL₄]
      rfl
    rw [tr] at ne
    obtain ⟨lb, L₅, rfl⟩ := List.exists_cons_of_ne_nil ne
    subst hL₄
    unfold ReadChange
    rw [tr]
    have stepd : st.S.left (st.S.right d) = lb := by
      have h := cyc.2.2 1 (by simp)
      have e : (1 + 1) % (st.S.right (st.S.left d) :: d :: lb :: L₅).length = 2 :=
        Nat.mod_eq_of_lt (by simp only [List.length_cons]; omega)
      simp only [e, List.getElem_cons_succ, List.getElem_cons_zero] at h
      exact h
    have hg : st.deco.right ((lb :: L₅).getLast?.getD lb) = m.rg := by
      have hlast := cyc.apply_getLast
      have e : (st.S.right (st.S.left d) :: d :: lb :: L₅).getLast (List.cons_ne_nil _ _) =
          (lb :: L₅).getLast?.getD lb := by
        rw [List.getLast_cons_cons, List.getLast_cons_cons, getLast_cons_eq_getD, List.getLast?_cons,
          Option.getD_some]
      rw [e] at hlast
      change st.S.left (st.S.right _) = _ at hlast
      exact Equiv.Perm.eq_inv_iff_eq.mpr hlast
    exact m2_reading_W m (facePerm st.S) L₅ cyc hinv hra hh hg rfl (st.C.pairInvolutive _) ⟨k₄, k₁⟩
      (fun e => hdeg.mpr (stepd.trans e)) (fun ne e => ne (stepd.symm.trans (hdeg.mp e))) rfl
  · have tr : OState.m2Tr d L = L := by
      unfold OState.m2Tr
      rw [ite_eq_right hdL]
    unfold ReadChange
    rw [tr]
    have hg : st.deco.right (st.S.right (st.m2rg d)) = m.rg := st.C.pairInvolutive _
    have hgL : st.S.right (st.m2rg d) ∉ L := by
      intro hgL
      have h1 := cyc.apply_mem hgL
      have e1 : facePerm st.S (st.S.right (st.m2rg d)) = st.S.right (st.S.left d) := by
        change st.S.left (st.S.right (st.S.right (st.m2rg d))) = _
        rw [st.C.pairInvolutive]
        simp [OState.m2rg]
      rw [e1] at h1
      have h2 := cyc.apply_mem h1
      rw [show facePerm st.S (st.S.right (st.S.left d)) = d from (M2At.face_walks st.C move).2.2.1] at h2
      exact hdL h2
    have hdeg' : m.h = m.rg → st.S.left⁻¹ (st.S.right d) ∉ L := by
      intro e hraL
      have lb := hdeg.mp e
      have hpre : (facePerm st.S)⁻¹ (st.S.left⁻¹ (st.S.right d)) = d := by
        rw [Equiv.Perm.inv_eq_iff_eq]
        change _ = st.S.left (st.S.right d)
        exact lb.symm
      exact hdL (by rw [← hpre]; exact cyc.inv_apply_mem hraL)
    exact m2_reading_other m (facePerm st.S) hra hg hh hinv cyc hgL hdeg'

/-- **A cup inserted into a plane region map is plane**: the block of the new legs `yf` (the letters `Y`) and `ys`
reversed (the flipped letters) inserted after `A`. -/
theorem mem_insertCup {dim : ℕ → ℕ} (PM : PlaneMaps dim ℂ) {ltr : ℕ → Letter} {yf ys : List ℕ} {Y : Word}
    (hf : yf.map ltr = Y) (hs : ys.map ltr = Y.map flipLetter) (A B : List Item) {R : List ℕ → ℂ}
    (hA : ∀ y, yf.head? = some y → y ∉ itemLegs A) (hR : PM.mem ((itemLegs (A ++ B)).map ltr) R) :
    PM.mem ((itemLegs (A ++ (yf ++ ys.reverse).map Sum.inl ++ B)).map ltr)
      (insertCup yf.head? yf.length (itemLegs (A ++ (yf ++ ys.reverse).map Sum.inl ++ B)) R) := by
  have hY : (yf ++ ys.reverse).map ltr = Y ++ WordNode.dualWord Y := by
    rw [List.map_append, hf, List.map_reverse, hs, dualWord_eq_map_flip]
  have hlegs : (itemLegs (A ++ (yf ++ ys.reverse).map Sum.inl ++ B)).map ltr =
      (itemLegs A).map ltr ++ (Y ++ WordNode.dualWord Y) ++ (itemLegs B).map ltr := by
    rw [itemLegs_append, itemLegs_append, itemLegs_map_inl, List.map_append, List.map_append, hY]
  rw [itemLegs_append, List.map_append] at hR
  cases yf with
  | nil =>
    have hY0 : Y = [] := by rw [← hf, List.map_nil]
    subst hY0
    have hys : ys = [] := by simpa using hs
    subst hys
    simp only [List.head?_nil, insertCup]
    rw [hlegs]
    simpa [WordNode.dualWord] using hR
  | cons y rest =>
    have hy : y ∉ itemLegs A := hA y rfl
    have hmem : y ∈ itemLegs (A ++ ((y :: rest) ++ ys.reverse).map Sum.inl ++ B) := by
      rw [itemLegs_append, itemLegs_append, itemLegs_map_inl]
      exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    have hidx : (itemLegs (A ++ ((y :: rest) ++ ys.reverse).map Sum.inl ++ B)).idxOf y = (itemLegs A).length := by
      have := idxOf_insert A B y (rest ++ ys.reverse) hy
      rw [List.cons_append]
      exact this
    simp only [insertCup, List.head?_cons, hmem, ↓reduceIte, hidx]
    rw [hlegs]
    have hlenY : Y.length = (y :: rest).length := by rw [← hf, List.length_map]
    have key := cup_insertF_mem PM (Y := Y) hR
    have e1 : ((itemLegs A).map ltr).length = (itemLegs A).length := List.length_map _
    have e2 : (Y ++ WordNode.dualWord Y).length = 2 * (y :: rest).length := by
      rw [List.length_append, dualWord_length, hlenY]; ring
    rw [e1, e2, hlenY] at key
    exact key

include inv move hd normal in
/-- **The inner white faces after M2**: each is an old white face `w` read anew (`m2Tr`), with the cup inserted in its
map where `ra` is read; its reading after the cut is the new reading at the original addresses. -/
theorem m2_next_white (Kt' : OpenKit) {w' : WRec (move.cut st.C).Dart}
    (hw' : w' ∈ (st.m2Next Kt' d move yf ys).whites) :
    ∃ w ∈ st.whites, w'.R = insertCup yf.head? yf.length
        (itemLegs ((st.m2Deco d yf ys).reading (OState.m2Tr d w.ds))) w.R ∧
      (st.m2Next Kt' d move yf ys).deco.reading w'.ds = (st.m2Deco d yf ys).reading (OState.m2Tr d w.ds) := by
  change w' ∈ (st.m2WhitesD d yf ys).map (fun w => (⟨pullList (move.cut st.C).flag w.ds, w.R⟩ : WRec _)) at hw'
  obtain ⟨w₁, hw₁, rfl⟩ := List.mem_map.mp hw'
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw₁
  refine ⟨w, hw, rfl, ?_⟩
  have all := (m2_white_list inv move hd normal (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩))).1
  rw [OState.m2Next, OState.onCut_reading _ _ _ rfl,
    pullList_map_of_surv _ fun x hx => (move.cut_flag_iff st.C x).mpr (all x hx)]
  rfl

include inv move hd normal in
/-- **The region maps after M2 are plane.** -/
theorem m2_region_mem (fresh : M2Fresh Kt st d yf ys) : ∀ w' ∈ (st.m2Next Kt d move yf ys).whites,
    PM.mem ((st.m2Next Kt d move yf ys).legWord (itemLegs ((st.m2Next Kt d move yf ys).deco.reading w'.ds))) w'.R := by
  intro w' hw'
  obtain ⟨w, hw, hR, hread⟩ := m2_next_white inv move hd normal yf ys Kt hw'
  have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  have ch := m2_readChange inv move hd normal yf ys (m2_rename inv move hd normal yf ys fresh) hL
  have old := inv.region_mem w hw
  have legs := inv.reading_legs hL
  have yfHead : ∀ y, yf.head? = some y → y ∈ yf := fun y hy => by
    cases yf with
    | nil => simp at hy
    | cons y' r => simp only [List.head?_cons, Option.some.injEq] at hy; subst hy; exact List.mem_cons_self
  rw [hR, hread]
  change PM.mem ((itemLegs _).map st.ltr) _
  change PM.mem ((itemLegs _).map st.ltr) _ at old
  by_cases hra : st.S.left⁻¹ (st.S.right d) ∈ w.ds
  · obtain ⟨A, B, h₁, h₂⟩ := ch.2 hra
    rw [h₂]
    rw [h₁] at old
    refine mem_insertCup PM fresh.letters_f fresh.letters_s A B (fun y hy hyA => ?_) old
    exact (fresh.fresh y (legs y (by rw [h₁, itemLegs_append]; exact List.mem_append_left _ hyA))).1 (yfHead y hy)
  · rw [ch.1 hra, insertCup_keep _ _ _ _ (fun y hy hmem => (fresh.fresh y (legs y hmem)).1 (yfHead y hy))]
    exact old

include inv move hd normal in
/-- **The inner white faces after M2 keep no mark.** -/
theorem m2_inner_marks (fresh : M2Fresh Kt st d yf ys) : ∀ w' ∈ (st.m2Next Kt d move yf ys).whites,
    Sum.inr markOne ∉ (st.m2Next Kt d move yf ys).deco.reading w'.ds ∧
      Sum.inr markTwo ∉ (st.m2Next Kt d move yf ys).deco.reading w'.ds := by
  intro w' hw'
  obtain ⟨w, hw, -, hread⟩ := m2_next_white inv move hd normal yf ys Kt hw'
  have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  have ch := m2_readChange inv move hd normal yf ys (m2_rename inv move hd normal yf ys fresh) hL
  obtain ⟨n1, n2⟩ := inv.inner_marks w hw
  rw [hread]
  by_cases hra : st.S.left⁻¹ (st.S.right d) ∈ w.ds
  · obtain ⟨A, B, h₁, h₂⟩ := ch.2 hra
    rw [h₂]
    rw [h₁] at n1 n2
    have noMark : ∀ k : ℕ, Sum.inr k ∉ (yf ++ ys.reverse).map (Sum.inl : ℕ → Item) := by simp
    simp only [List.mem_append, not_or] at n1 n2 ⊢
    exact ⟨⟨⟨n1.1, noMark _⟩, n1.2⟩, ⟨⟨n2.1, noMark _⟩, n2.2⟩⟩
  · rw [ch.1 hra]
    exact ⟨n1, n2⟩

end Regions

end SymPlGH.Decision.Even.Open
