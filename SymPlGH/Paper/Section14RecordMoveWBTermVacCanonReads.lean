module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacCanonNames

/-!
# The readings across the vacuum step, for every state on the same map (proof of Theorem 14.10)

The spot of a vacuum step (`VacSpot`): the record of the vertex, its black corner `r`, the disk, which does not
hold `r`, and the new names `a₁`, `a₂`, fresh for the legs and the fringes. Every state on the same map reads every
face across the step as before, or with `a₁` inserted (the disk) or `a₂` inserted (the face of `r`)
(`VacSpot.readChangeT`): the readings depend on the map, the contents of the white corners and the fringes only.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The spot of a vacuum step** in a state: the record of the vertex, its black corner `r`, the disk (the inner
white face of `right (left r)`, not holding `r`), and the new names `a₁ ≠ a₂`, fresh for the legs and the fringes. -/
structure VacSpot (st : OState D) (pre post : List (VRec D)) (v₀ : D) (ds : List D) (T₀ : CTree) (r : D)
    (a₁ a₂ : ℕ) : Prop where
  verts : st.verts = pre ++ ⟨v₀, ds, T₀⟩ :: post
  mem : r ∈ ds
  black : st.black r = true
  disk : ∃ wd ∈ st.whites, st.S.right (st.S.left r) ∈ wd.ds
  apart : ∀ wd ∈ st.whites, st.S.right (st.S.left r) ∈ wd.ds → r ∉ wd.ds
  ne : a₁ ≠ a₂
  fresh₁ : a₁ ∉ st.legs
  fresh₂ : a₂ ∉ st.legs
  fringe₁ : ∀ e, a₁ ∉ intervalLegs (st.fringes e)
  fringe₂ : ∀ e, a₂ ∉ intervalLegs (st.fringes e)

theorem VacData.toSpot {Kt : OpenKit} {letters : List ℕ} {PM : PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}
    {st : OState D} {pre post : List (VRec D)} {v₀ : D} {ds : List D} {T₀ : CTree} {r : D} {M : Letter}
    {a₁ a₂ : ℕ} {Φd : List ℕ → ℕ → ℂ} (dat : VacData Kt letters PM vac st pre post v₀ ds T₀ r M a₁ a₂ Φd) :
    VacSpot st pre post v₀ ds T₀ r a₁ a₂ :=
  ⟨dat.verts, dat.mem, dat.black, dat.disk, dat.apart, dat.ne, dat.fresh₁, dat.fresh₂, dat.fringe₁, dat.fringe₂⟩

section Spot

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pre post : List (VRec D)} {v₀ : D} {ds : List D}
  {T₀ : CTree} {r : D} {a₁ a₂ : ℕ} (sp : VacSpot st pre post v₀ ds T₀ r a₁ a₂)

include sp in
theorem VacSpot.mem_rec : (⟨v₀, ds, T₀⟩ : VRec D) ∈ st.verts := by
  rw [sp.verts]; exact List.mem_append_right _ List.mem_cons_self

include inv sp in
/-- The white corners before and after the corner `r` differ. -/
theorem VacSpot.b_ne_c : st.S.left r ≠ st.S.left⁻¹ r := by
  obtain ⟨P, Q, hds⟩ := inv.corner_split sp.mem_rec sp.mem sp.black
  have nd : ds.Nodup := (List.nodup_cons.mp (inv.vert_nodup sp.mem_rec)).2
  rw [hds] at nd
  intro e
  rw [e] at nd
  have h := (List.nodup_append.mp nd).2.1
  exact (List.nodup_cons.mp h).1 (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The flattened white faces and the flattened pieces. -/
theorem faces_nodup_parts (inv : StateInv Kt letters decs PM st) :
    (st.whites.map (·.ds)).flatten.Nodup ∧ ∀ x ∈ (st.whites.map (·.ds)).flatten,
      ∀ y ∈ (facePieces st.pieces).flatten, x ≠ y := by
  have flat := inv.records.faceNodup
  rw [List.flatten_append] at flat
  have flat' := (List.nodup_append.mp flat).1
  rw [List.flatten_append] at flat'
  refine ⟨(List.nodup_append.mp flat').2.1, fun x hx y hy => ?_⟩
  have h1 : x ∈ (st.blacks ++ st.whites.map (·.ds)).flatten := by
    rw [List.flatten_append]; exact List.mem_append_right _ hx
  exact (List.nodup_append.mp flat).2.2 _ h1 _ hy

include inv in
/-- `left (left r)` follows `right (left r)` in the walk of its face. -/
theorem left_left_mem {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) {r : D}
    (h : st.S.right (st.S.left r) ∈ L) : st.S.left (st.S.left r) ∈ L := by
  have cyc := (inv.white_face hL).1
  have := cyc.apply_mem h
  rwa [show facePerm st.S (st.S.right (st.S.left r)) = st.S.left (st.S.left r) by
    show st.S.left (st.S.right (st.S.right (st.S.left r))) = _
    rw [st.C.pairInvolutive]] at this

include inv in
theorem right_left_mem {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) {r : D}
    (h : st.S.left (st.S.left r) ∈ L) : st.S.right (st.S.left r) ∈ L := by
  have cyc := (inv.white_face hL).1
  have := cyc.inv_apply_mem h
  rwa [show (facePerm st.S)⁻¹ (st.S.left (st.S.left r)) = st.S.right (st.S.left r) by
    rw [Equiv.Perm.inv_eq_iff_eq]
    show st.S.left (st.S.left r) = st.S.left (st.S.right (st.S.right (st.S.left r)))
    rw [st.C.pairInvolutive]] at this

include inv in
/-- **The face holding `left (left r)` is the disk**, when the disk is the inner white face `Ld`. -/
theorem disk_unique {L Ld : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hLd : Ld ∈ st.whites.map (·.ds)) {r : D} (hLr : st.S.right (st.S.left r) ∈ Ld)
    (h : st.S.left (st.S.left r) ∈ L) : L = Ld := by
  have hb := right_left_mem inv hL h
  obtain ⟨nd, disj⟩ := faces_nodup_parts inv
  rcases List.mem_append.mp hL with hL' | hL'
  · exact eq_of_mem_of_flatten_nodup nd hL' hLd hb hLr
  · exact absurd rfl (disj _ (List.mem_flatten.mpr ⟨Ld, hLd, hLr⟩) _ (List.mem_flatten.mpr ⟨L, hL', hb⟩))

include inv sp in
/-- The disk and the face of `r` are different faces. -/
theorem VacSpot.sep {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) :
    st.S.left (st.S.left r) ∈ L → r ∉ L := by
  intro hb hr
  obtain ⟨wd, hwd, hbd⟩ := sp.disk
  have same := disk_unique inv hL (List.mem_map_of_mem hwd) hbd hb
  rw [same] at hr
  exact sp.apart wd hwd hbd hr

end Spot

/-! ## The readings across the step -/

section Change

variable (t : OState D) (pre post : List (VRec D)) (v₀ : D) (ds : List D) (T₀ : CTree) (r : D) (M : Letter)
  (a₁ a₂ : ℕ)

/-- **The entry of `left (left r)` after the vacuum step**: `a₁` ends it. -/
theorem vacExit₁_entry_disk (hbc : t.S.left r ≠ t.S.left⁻¹ r) {w' : D}
    (hw : facePerm t.S w' = t.S.left (t.S.left r)) :
    ∃ Y, t.deco.entry (t.S.left (t.S.left r)) w' = t.deco.entry (t.S.left (t.S.left r)) w' ++ Y ∧
      (t.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.entry (t.S.left (t.S.left r)) w' =
        t.deco.entry (t.S.left (t.S.left r)) w' ++ [Sum.inl a₁] ++ Y := by
  have hstep : t.S.left (t.S.right w') = t.S.left (t.S.left r) := hw
  have hw' : t.S.right w' = t.S.left r := t.S.left.injective hstep
  refine ⟨[], by simp, ?_⟩
  show (t.deco.fringeLegs (t.S.right (t.S.left (t.S.left r)))).map Sum.inl ++
      (t.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).seg (t.S.right w') =
    (t.deco.fringeLegs (t.S.right (t.S.left (t.S.left r)))).map Sum.inl ++ t.seg (t.S.right w') ++
      [Sum.inl a₁] ++ []
  rw [OState.vacExit₁_seg, hw', ite_eq_right hbc, ite_eq_left rfl]
  simp only [List.append_nil, List.append_assoc]

/-- **Every face reads as before the vacuum step, or with `a₁` (the disk) or `a₂` (the face of `r`)
inserted**, for any state on the map. -/
theorem readChangeT {L : List D} (cyc : IsCycleList (facePerm t.S) L)
    (sep : t.S.left (t.S.left r) ∈ L → r ∉ L) (hbc : t.S.left r ≠ t.S.left⁻¹ r) :
    (t.S.left (t.S.left r) ∉ L → r ∉ L →
      (t.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading L = t.deco.reading L) ∧
    (t.S.left (t.S.left r) ∈ L → ∃ A B, t.deco.reading L = A ++ B ∧
      (t.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading L = A ++ [Sum.inl a₁] ++ B) ∧
    (r ∈ L → ∃ A B, t.deco.reading L = A ++ B ∧
      (t.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading L = A ++ [Sum.inl a₂] ++ B) := by
  have hL0 := cyc.ne_nil
  have steps : ∀ pr ∈ pairsOf (L.getLast hL0) L, facePerm t.S pr.2 = pr.1 := pairsOf_step cyc
  have read : ∀ dc : Deco D, dc.reading L = dc.chain (L.getLast hL0) L := by
    intro dc
    unfold Deco.reading
    rw [List.getLast?_eq_some_getLast hL0]
  have same : ∀ pr ∈ pairsOf (L.getLast hL0) L, pr.1 ≠ r → pr.1 ≠ t.S.left (t.S.left r) →
      (t.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.entry pr.1 pr.2 = t.deco.entry pr.1 pr.2 :=
    fun pr hpr h₁ h₃ => OState.vacExit₁_entry_same (steps pr hpr) h₁ h₃
  refine ⟨fun hb hr => ?_, fun hb => ?_, fun hr => ?_⟩
  · rw [read, read]
    exact Deco.chain_congr_pairs _ _ _ L fun pr hpr => same pr hpr
      (fun e => hr (by rw [← e]; exact mem_pairsOf_fst hpr)) (fun e => hb (by rw [← e]; exact mem_pairsOf_fst hpr))
  · have hr := sep hb
    rw [read, read]
    obtain ⟨w', hw'⟩ : ∃ w', facePerm t.S w' = t.S.left (t.S.left r) :=
      ⟨(facePerm t.S)⁻¹ (t.S.left (t.S.left r)), by simp⟩
    refine Deco.chain_insert_pairs _ _ (t.S.left (t.S.left r)) (t.deco.entry (t.S.left (t.S.left r)) w') _ _ L
      hb cyc.nodup (fun pr hpr hne => same pr hpr (fun e => hr (by rw [← e]; exact mem_pairsOf_fst hpr)) hne) ?_
    intro pr hpr he
    have hw2 : facePerm t.S pr.2 = t.S.left (t.S.left r) := (steps pr hpr).trans he
    have e2 : pr.2 = w' := (facePerm t.S).injective (hw2.trans hw'.symm)
    obtain ⟨Y, h₁, h₂⟩ := vacExit₁_entry_disk t pre post v₀ ds T₀ r M a₁ a₂ hbc hw'
    exact ⟨Y, by rw [he, e2]; exact h₁, by rw [he, e2]; exact h₂⟩
  · have hb : t.S.left (t.S.left r) ∉ L := fun h => sep h hr
    rw [read, read]
    refine Deco.chain_insert_pairs _ _ r ((t.deco.fringeLegs (t.S.right r)).map Sum.inl) _ _ L hr cyc.nodup
      (fun pr hpr hne => same pr hpr hne (fun e => hb (by rw [← e]; exact mem_pairsOf_fst hpr))) ?_
    intro pr hpr he
    obtain ⟨Y, h₁, h₂⟩ := OState.vacExit₁_entry_r (pre := pre) (post := post) (v₀ := v₀) (ds := ds) (T₀ := T₀)
      (M := M) (a₁ := a₁) ((steps pr hpr).trans he)
    exact ⟨Y, by rw [he]; exact h₁, by rw [he]; exact h₂⟩

end Change

/-! ## Insertions read as legs -/

theorem itemLegs_insert (A B : List Item) (a : ℕ) :
    itemLegs (A ++ [Sum.inl a] ++ B) = itemLegs A ++ a :: itemLegs B := by
  rw [itemLegs_append, itemLegs_append]
  simp [itemLegs]

/-- The names of a list with one name inserted. -/
theorem mem_insert_off {A B : List ℕ} {a : ℕ} : ∀ n, n ≠ a → (n ∈ A ++ a :: B ↔ n ∈ A ++ B) := by
  intro n hn
  simp [hn]

theorem mem_itemLegs_afterMark {n m : ℕ} (rd : List Item) : n ∈ itemLegs (afterMark rd m) ↔ n ∈ itemLegs rd := by
  unfold afterMark
  exact mem_itemLegs_rotate rd _

/-- **The outer map of the strip, read by names**, is the outer map of the state. -/
theorem stripMap_names (st : OState D) {ds : List D} (hp : st.pieces = [.face ds]) (ℓ : ℕ → ℕ) :
    st.stripMap ((itemLegs st.strip.frame.outerReading).map ℓ) =
      st.outerMap ((itemLegs st.frame.outerReading).map ℓ) := by
  have e₄ : st.stripMap = rotMap st.outerMap
      (legShift ((st.deco.reading ds).filter notMark)
        (((st.deco.reading ds).filter notMark).idxOf (Sum.inr markOne) + 1))
      (legShift (st.deco.reading ds) ((st.deco.reading ds).idxOf (Sum.inr markOne) + 1)) := by
    unfold OState.stripMap
    rw [hp]
  rw [e₄, OState.strip_outerReading_legs hp, OState.outerReading_legs hp]
  refine rotMap_apply _ _ ?_ ℓ
  have := legShift_le ((st.deco.reading ds).filter notMark)
    (((st.deco.reading ds).filter notMark).idxOf (Sum.inr markOne) + 1)
  rwa [itemLegs_filter_notMark] at this

end SymPlGH.Decision.Even.Open
