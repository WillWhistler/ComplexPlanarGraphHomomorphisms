module

public import SymPlGH.Decision.Even.Open.StateMergeTrees

/-!
# The regions after the merge of a white bigon

Theorems 14.10 and 42.1, on the open state: the map of the face beyond the stem
of the deleted `P` after the merge is the old map of the disk inserted after the second sides of the stack and capped
against them (`OState.mgCompose_mem`); so every inner region map after the merge is plane
(`MergeData.mg_region_mem`), and the inner faces read no mark (`MergeData.mg_inner_marks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The map reading the old map of the disk is plane**: the old map of the face beyond the stem with the disk,
listed from the first sides of the stack, inserted after the second sides of the stack, and the two capped. -/
theorem OState.mgCompose_mem (st : OState D) (pl : MergePlan D) (Kt : OpenKit) (PM : PlaneMaps Kt.dim ℂ)
    {A B : List ℕ} {R : List ℕ → ℂ} (hR : PM.mem (st.legWord (A ++ stackSecond pl.ps ++ B)) R)
    (hD : PM.mem (st.legWord (pl.a ++ stackFirst pl.ps)) pl.disk) (hread : StackRead st.ltr pl.ps)
    (hnd : (A ++ pl.a ++ B).Nodup) (hdd : (stackSecond pl.ps).Nodup)
    (hdisj : ∀ n ∈ stackSecond pl.ps, n ∉ A ++ pl.a ++ B) :
    PM.mem (st.legWord (A ++ pl.a ++ B)) (st.mgCompose pl Kt (A ++ stackSecond pl.ps ++ B) (A ++ pl.a ++ B) R) := by
  obtain ⟨hc, hd⟩ := stack_sides_read hread
  have lw : ∀ l₁ l₂ : List ℕ, st.legWord (l₁ ++ l₂) = st.legWord l₁ ++ st.legWord l₂ := fun l₁ l₂ =>
    List.map_append
  have hlc : st.legWord (stackFirst pl.ps) = WordNode.dualWord (stackWord pl.ps) := hc
  have hld : st.legWord (stackSecond pl.ps) = stackWord pl.ps := hd
  have lenc : (stackFirst pl.ps).length = (stackWord pl.ps).length := by
    have := congrArg List.length hc
    rwa [List.length_map, length_dualWord] at this
  have hD' := PM.rot (PM.cast hD (lw pl.a (stackFirst pl.ps)))
  have hR' : PM.mem ((st.legWord A ++ stackWord pl.ps) ++ st.legWord B) R := PM.cast hR (by rw [lw, lw, hld])
  have hins := PM.insert' hR' hD'
  have hcap := PM.cap (u := st.legWord A) (Y := stackWord pl.ps) (v := st.legWord pl.a ++ st.legWord B)
    (PM.cast hins (by rw [hlc]; simp only [List.append_assoc]))
  refine PM.ext (PM.cast hcap (by rw [lw, lw, List.append_assoc])) fun l hl => ?_
  have hlen : l.length = A.length + (pl.a.length + B.length) := by
    rw [← hl.length_eq]
    simp [OState.legWord]
  obtain ⟨lA, rest, rfl, hlA⟩ : ∃ lA rest, l = lA ++ rest ∧ lA.length = A.length :=
    ⟨l.take A.length, l.drop A.length, (List.take_append_drop _ _).symm, by simp; omega⟩
  obtain ⟨la, lB, rfl, hla⟩ : ∃ la lB, rest = la ++ lB ∧ la.length = pl.a.length :=
    ⟨rest.take pl.a.length, rest.drop pl.a.length, (List.take_append_drop _ _).symm, by
      simp only [List.length_append] at hlen; simp; omega⟩
  have hlB : lB.length = B.length := by simp only [List.length_append] at hlen; omega
  -- the assignment of the legs after the merge
  set base := assign (fun _ => 0) (A ++ pl.a ++ B) (lA ++ (la ++ lB)) with hbase
  have hmap := map_assign (fun _ => 0) (A ++ pl.a ++ B) (lA ++ (la ++ lB)) hnd (by simp; omega)
  rw [← hbase, List.map_append, List.map_append, List.append_assoc] at hmap
  obtain ⟨hA, hrest⟩ := List.append_inj hmap (by simp [hlA])
  obtain ⟨ha, hB⟩ := List.append_inj hrest (by simp [hla])
  -- the right side: a sum over the assignments of the word of the stack
  have hdims : (stackSecond pl.ps).map (fun m => (st.ltr m).1) = (stackWord pl.ps).map Prod.fst := by
    rw [← hd, List.map_map]
    rfl
  have rhs : st.mgCompose pl Kt (A ++ stackSecond pl.ps ++ B) (A ++ pl.a ++ B) R (lA ++ (la ++ lB)) =
      sumOver Kt.dim (stackWord pl.ps) (fun δ => pl.O δ.reverse la.reverse * R (lA ++ δ ++ lB)) := by
    unfold OState.mgCompose
    rw [ite_eq_left (by simp; omega), ← hbase,
      ← sumVars_block Kt.dim st.ltr (stackSecond pl.ps) hdd (stackWord pl.ps) hdims
      (fun δ => pl.O δ.reverse la.reverse * R (lA ++ δ ++ lB)) base]
    refine sumVars_congr_on _ _ _ _ _ fun ℓ₁ hv => ?_
    have off : ∀ L : List ℕ, (∀ n ∈ L, n ∈ A ++ pl.a ++ B) → L.map ℓ₁ = L.map base := fun L hL =>
      List.map_congr_left fun n hn => hv.2 n fun h => hdisj n h (hL n hn)
    have hA' : A.map ℓ₁ = lA := by
      rw [off A fun n hn => List.mem_append_left _ (List.mem_append_left _ hn), hA]
    have ha' : pl.a.map ℓ₁ = la := by
      rw [off pl.a fun n hn => List.mem_append_left _ (List.mem_append_right _ hn), ha]
    have hB' : B.map ℓ₁ = lB := by
      rw [off B fun n hn => List.mem_append_right _ hn, hB]
    simp only [List.map_append, hA', ha', hB']
  rw [rhs]
  -- the left side: the cap of the disk inserted into the old map
  rw [List.take_left' (by simp [OState.legWord, hlA]), List.drop_left' (by simp [OState.legWord, hlA])]
  refine sumOver_congr Kt.dim _ fun δ hδ => ?_
  have hδl : δ.length = (stackWord pl.ps).length := hδ.length_eq.symm
  rw [show lA ++ δ ++ δ.reverse ++ (la ++ lB) = (lA ++ δ) ++ (δ.reverse ++ la) ++ lB by simp only [List.append_assoc],
    PlaneMaps.insertF_apply _ _ _ _ _ (by simp [OState.legWord, hlA, hδl]) (by simp [OState.legWord, hla, hδl, lenc])]
  simp only [MergePlan.O, List.reverse_reverse]
  rw [List.drop_left' (by simp [OState.legWord, hδl, lenc]), List.take_left' (by simp [OState.legWord, hδl, lenc])]
  simp only [List.append_assoc]
  ring

/-- A mark not read before a replacement of a block holding no mark is not read after it. -/
theorem inr_not_mem_replace {A X Y B : List Item} {m : ℕ} (h : Sum.inr m ∉ A ++ X ++ B) (hY : Sum.inr m ∉ Y) :
    Sum.inr m ∉ A ++ Y ++ B := fun h' => by
  rcases List.mem_append.mp h' with h' | h'
  · rcases List.mem_append.mp h' with h' | h'
    · exact h (List.mem_append_left _ (List.mem_append_left _ h'))
    · exact hY h'
  · exact h (List.mem_append_right _ h')

/-- No leaf item lies in a list of leg items. -/
theorem inr_not_mem_map_inl (l : List ℕ) (m : ℕ) : Sum.inr m ∉ l.map Sum.inl := fun h => by
  obtain ⟨_, _, h⟩ := List.mem_map.mp h
  cases h

section Regions

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv dat move in
/-- The reading of an inner white face after the merge, at the original addresses. -/
theorem MergeData.mg_reading {w : WRec D} (hw : w ∈ pl.restW) :
    (st.mgNext Kt move).deco.reading (pullList (move.cut st.C).flag w.ds) = (st.mgDeco pl).reading w.ds := by
  rw [OState.mgNext, OState.onCut_reading _ _ _ rfl, pullList_map_of_surv _ fun x hx =>
    dat.surv_rest_faces inv move (.inr (List.mem_append_left _ (List.mem_map_of_mem hw))) hx]
  rfl

include inv dat in
/-- **The legs read by the face beyond the stem after the merge are distinct and apart from the second sides of the
stack.** -/
theorem MergeData.beyond_legs {L : List D} (hL : L ∈ pl.restW.map (·.ds) ++ facePieces st.pieces) {A B : List Item}
    (h₁ : st.deco.reading L = A ++ (stackSecond pl.ps).map Sum.inl ++ B) :
    (itemLegs A ++ pl.a ++ itemLegs B).Nodup ∧ (stackSecond pl.ps).Nodup ∧
      ∀ n ∈ stackSecond pl.ps, n ∉ itemLegs A ++ pl.a ++ itemLegs B := by
  have nd := inv.reading_legs_nodup (dat.rest_mem hL)
  rw [h₁, itemLegs_append, itemLegs_append, itemLegs_map_inl] at nd
  obtain ⟨ndacd, -, -⟩ := dat.acd_ok inv
  have nda : pl.a.Nodup := (List.nodup_append.mp ndacd).1
  have ndd : (stackSecond pl.ps).Nodup := (List.nodup_append.mp (List.nodup_append.mp ndacd).2.1).2.1
  have offA : ∀ n ∈ itemLegs A ++ itemLegs B, n ∉ pl.a := fun n hn ha => by
    refine dat.reading_off_disk inv hL ?_ (List.mem_append_left _ ha)
    rw [h₁]
    rcases List.mem_append.mp hn with hn | hn
    · exact List.mem_append_left _ (List.mem_append_left _ (mem_itemLegs.mp hn))
    · exact List.mem_append_right _ (mem_itemLegs.mp hn)
  have ndAB := List.nodup_append.mp nd
  have ndA := List.nodup_append.mp ndAB.1
  refine ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨ndA.1, nda, fun x hx y hy e => offA x
      (List.mem_append_left _ hx) (by rw [e]; exact hy)⟩, ndAB.2.1, fun x hx y hy e => ?_⟩, ndd, fun n hn h => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact ndAB.2.2 x (List.mem_append_left _ hx) y hy e
    · exact offA y (List.mem_append_right _ hy) (by rw [← e]; exact hx)
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ndA.2.2 n h n hn rfl
      · exact (dat.legs_apart inv).1 n h (List.mem_append_right _ hn)
    · exact ndAB.2.2 n (List.mem_append_right _ hn) n h rfl

include inv dat move in
/-- **The inner region maps after the merge are plane.** -/
theorem MergeData.mg_region_mem : ∀ w ∈ (st.mgNext Kt move).whites,
    PM.mem ((st.mgNext Kt move).legWord (itemLegs ((st.mgNext Kt move).deco.reading w.ds))) w.R := by
  intro w' hw'
  change w' ∈ (st.mgWhitesD pl Kt).map (fun w => (⟨pullList (move.cut st.C).flag w.ds, w.R⟩ : WRec _)) at hw'
  obtain ⟨w₁, hw₁, rfl⟩ := List.mem_map.mp hw'
  unfold OState.mgWhitesD at hw₁
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw₁
  dsimp only
  change PM.mem (st.legWord (itemLegs ((st.mgNext Kt move).deco.reading (pullList (move.cut st.C).flag w.ds)))) _
  rw [dat.mg_reading inv move hw]
  have hwS : w ∈ st.whites := by rw [dat.whites]; exact List.mem_cons_of_mem _ hw
  have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_left _ (List.mem_map_of_mem hwS)
  have hLr : w.ds ∈ pl.restW.map (·.ds) ++ facePieces st.pieces := List.mem_append_left _ (List.mem_map_of_mem hw)
  by_cases hz : st.mgKz pl ∈ w.ds
  · rw [ite_eq_left hz]
    obtain ⟨A, B, h₁, h₂⟩ := dat.reading_beyond inv hL hz
    obtain ⟨hnd, hdd, hdisj⟩ := dat.beyond_legs inv hLr h₁
    rw [h₂, h₁]
    simp only [itemLegs_append, itemLegs_map_inl]
    refine st.mgCompose_mem pl Kt PM ?_ ?_ (dat.readX inv).2.2 hnd hdd hdisj
    · have := inv.region_mem w hwS
      rw [h₁] at this
      simpa only [itemLegs_append, itemLegs_map_inl] using this
    · have := inv.region_mem _ (show (⟨[pl.d, facePerm st.S pl.d], pl.disk⟩ : WRec D) ∈ st.whites by
        rw [dat.whites]; exact List.mem_cons_self)
      change PM.mem (st.legWord (itemLegs (st.deco.reading [pl.d, facePerm st.S pl.d]))) pl.disk at this
      rwa [dat.disk_reading inv, itemLegs_map_inl] at this
  · rw [ite_eq_right hz, inv.mgReading_same hL hz]
    exact inv.region_mem w hwS

include inv dat move in
/-- **The inner white faces after the merge read no mark.** -/
theorem MergeData.mg_inner_marks : ∀ w ∈ (st.mgNext Kt move).whites,
    Sum.inr markOne ∉ (st.mgNext Kt move).deco.reading w.ds ∧
      Sum.inr markTwo ∉ (st.mgNext Kt move).deco.reading w.ds := by
  intro w' hw'
  change w' ∈ (st.mgWhitesD pl Kt).map (fun w => (⟨pullList (move.cut st.C).flag w.ds, w.R⟩ : WRec _)) at hw'
  obtain ⟨w₁, hw₁, rfl⟩ := List.mem_map.mp hw'
  unfold OState.mgWhitesD at hw₁
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw₁
  dsimp only
  rw [dat.mg_reading inv move hw]
  have hwS : w ∈ st.whites := by rw [dat.whites]; exact List.mem_cons_of_mem _ hw
  have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_left _ (List.mem_map_of_mem hwS)
  have old := inv.inner_marks w hwS
  by_cases hz : st.mgKz pl ∈ w.ds
  · obtain ⟨A, B, h₁, h₂⟩ := dat.reading_beyond inv hL hz
    rw [h₁] at old
    rw [h₂]
    exact ⟨inr_not_mem_replace old.1 (inr_not_mem_map_inl _ _), inr_not_mem_replace old.2 (inr_not_mem_map_inl _ _)⟩
  · rw [inv.mgReading_same hL hz]
    exact old

end Regions

end SymPlGH.Decision.Even.Open
