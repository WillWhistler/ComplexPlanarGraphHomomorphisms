module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafOtherCorners
public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvItems
public import SymPlGH.Paper.Section14RecordGraftDeadRuns

/-!
# A run of the hub's tree away from the graft corner after the shaded doubled leaf (Lemma 14.9(b), proof of
Lemma 14.23)

A run of the contour of the hub's re-rooted tree between two corners other than the corner that receives the graft
goes, through the steps of the two normal forms of the move, to a run of the hub's new tree, which reads under the
naming after the move the legs that the run read before the steps: the normal form of the hub deletes nothing from
it (`DelR.eq_of_run`) and the normal form of the leaf does not touch it (`Record.sl_hub_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem readingLegs_congr_sl {ws ws' : WordProgram} {nm nm' : Naming} (l : List RItem)
    (h : ∀ it ∈ l, nm' it.key = nm it.key ∧ ws'.word it.node = ws.word it.node) :
    readingLegs ws' nm' l = readingLegs ws nm l := by
  unfold readingLegs
  exact List.flatMap_congr fun it hit => RItem.legs_congr it (h it hit).1 (h it hit).2

theorem keys_of_subst_sl {k : ℕ} {s t : RTree} (hn : (RTree.sbSubstCorner k s t).keys.Nodup)
    (hc : t.cornerNames.count k = 1) : t.keys.Nodup ∧ ∀ κ ∈ t.keys, κ ∉ s.keys := by
  have hcnt : ∀ κ, (RTree.sbSubstCorner k s t).keys.count κ = t.keys.count κ + s.keys.count κ := fun κ => by
    rw [RTree.keys_count_substCorner, hc, one_mul]
  refine ⟨List.nodup_iff_count_le_one.mpr fun κ => ?_, fun κ h₁ h₂ => ?_⟩
  · have := List.nodup_iff_count_le_one.mp hn κ; rw [hcnt] at this; omega
  · have := List.nodup_iff_count_le_one.mp hn κ
    rw [hcnt] at this
    have := List.count_pos_iff.mpr h₁
    have := List.count_pos_iff.mpr h₂
    omega

theorem keys_mem_subst_sl {k : ℕ} {s t : RTree} {κ : ℕ} (h : κ ∈ t.keys) : κ ∈ (RTree.sbSubstCorner k s t).keys := by
  have hcnt := RTree.keys_count_substCorner k s t κ
  exact List.count_pos_iff.mp (by rw [hcnt]; have := List.count_pos_iff.mpr h; omega)

theorem mem_ritems_of_runs_sl {t : RTree} {G : List RItem} (hG : G ∈ contourRuns t.citems) {it : RItem}
    (hit : it ∈ G) : it ∈ t.ritems := by
  rw [RTree.ritems_eq]
  exact List.mem_filterMap.mpr ⟨_, mem_of_mem_runs hG hit, rfl⟩

namespace Record

variable {K : RecordKit} {r : Record} {d : ℕ}

section Hub

variable (hI : RunInv K r) (hS : SLShape r d)
  (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
  (hfin : r.graph.slFinal d = false) (nm : Naming) (zpx zpy zLx zLy : List ℕ)
include hI hS hcnt hfin

/-- **A run of the hub's re-rooted tree between corners other than the graft corner keeps its legs through the
steps of the move.** -/
theorem sl_hub_run {ws' : WordProgram} (hws : ∃ m, ws' = r.slProgram d ++ m) {Grr : List RItem}
    {c₁ c₂ : Option ℕ}
    (hG : Delim c₁ c₂ Grr (if r.graph.slSide d then (r.sbParts d).vx.1.2 else (r.sbParts d).vy.1.2).citems)
    (h₁ : c₁ ≠ some (if r.graph.slSide d then r.graph.sbCname (r.graph.sbP d) else r.graph.sbCname (r.graph.sbQ d)))
    (h₂ : c₂ ≠ some (if r.graph.slSide d then r.graph.sbCname (r.graph.sbP d) else r.graph.sbCname (r.graph.sbQ d)))
    (hlive : (if r.graph.slSide d then (r.sbParts d).vx.1.2 else (r.sbParts d).vy.1.2).Live)
    (hnode : ∀ it ∈ Grr, it.node < r.program.length) :
    readingLegs ws' (slNaming r d nm zpx zpy zLx zLy) (NormStep.applyAll (r.slParts d).steps Grr) =
      readingLegs ws' (slNaming r d nm zpx zpy zLx zLy) Grr := by
  set b := r.sbKeyBound
  set F₀ := 2 * b + 1 + (r.sbParts d).sL.1.length
  set nm₀ := sbNaming₀ r d nm zpx zpy zLx zLy
  have hx := Record.sl_pre_x hI d
  have hy := Record.sl_pre_y hI d
  have hok := Record.sl_norm_x hI d shadedKit₀ false
  have hoky := Record.sl_norm_y hI d shadedKit₀ false
  have hkey : F₀ ≤ (r.slParts d).nx.2.1.2 := hok.keys
  have hsteps : (r.slParts d).steps = (r.slParts d).nx.2.2 ++ (r.slParts d).ny.2.2 := rfl
  have hnm : slNaming r d nm zpx zpy zLx zLy = normNaming (r.slParts d).ny.2.2 (normNaming (r.slParts d).nx.2.2 nm₀) := by
    unfold slNaming; rw [hsteps, normNaming_append]
  obtain ⟨m, hm⟩ := hws
  obtain ⟨my, hmy⟩ := hoky.grow
  obtain ⟨mx, hmx⟩ := hok.grow
  obtain ⟨mL, hmL⟩ := (Record.sb_sLL_spec hI d).1
  have hprog : r.slProgram d = (r.slParts d).ny.2.1.1 := rfl
  have hlow : ∀ κ, κ < F₀ → slNaming r d nm zpx zpy zLx zLy κ = nm₀ κ := fun κ hκ =>
    sl_naming_low_keep (hI := hI) (d := d) (nm := nm) (zpx := zpx) (zpy := zpy) (zLx := zLx) (zLy := zLy) hκ
  have hw' : ∀ p < r.program.length, ws'.word p = r.program.word p := by
    obtain ⟨more, hmore⟩ := Record.slProgram_extends hI d
    intro p hp; rw [hm, hmore, List.append_assoc]; exact WordProgram.word_append _ _ hp
  have hwx : ∀ p < r.program.length, (r.slParts d).nx.2.1.1.word p = r.program.word p := by
    intro p hp; rw [hmx]; show ((r.sbParts d).sLL.2 ++ mx).word p = _
    rw [hmL, List.append_assoc]; exact WordProgram.word_append _ _ hp
  have hwL : ∀ p < r.program.length, (r.sbParts d).sLL.2.word p = r.program.word p := by
    intro p hp; rw [hmL]; exact WordProgram.word_append _ _ hp
  rw [hsteps, applyAll_append]
  cases hs : r.graph.slSide d
  · -- the hub is `y`
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hG h₁ h₂ hlive
    have hcy : r.graph.slClosedY d = false := by unfold DartCode.slClosedY; rw [hs, hfin]; rfl
    have hty : r.slTy d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
        (r.sbParts d).vy.1.2 := by unfold Record.slTy; rw [hcy]; rfl
    obtain ⟨hT₀n, hT₀g⟩ := keys_of_subst_sl (by rw [← hty]; rw [hty]; exact (sl_pre_y_keys hI hS (hcnt.2 hcy)).1)
      (hcnt.2 hcy)
    have hGk : ∀ it ∈ Grr, it.key ∈ (r.slTy d).keys := fun it hit => by
      rw [hty]; exact keys_mem_subst_sl (RTree.citems_key _ it (Delim.mem_runs hG |> fun h => mem_of_mem_runs h hit))
    -- the leaf's normal form leaves the run alone
    have tX := RTree.norm_touched' (r.slTx d) ((r.sbParts d).sLL.2, F₀)
    rw [← Record.slParts_nx] at tX
    rw [applyAll_untouched (r.slParts d).nx.2.2 Grr fun x hx' it hit hm' => by
      rcases tX x hx' _ hm' with h' | h'
      · exact sl_XY_disj hI hS h' (hGk it hit)
      · have := sl_ty_lt hI hS (hGk it hit); omega]
    -- the hub's normal form
    have hYn : (r.slTy d).keys.Nodup := by rw [hty]; exact (sl_pre_y_keys hI hS (hcnt.2 hcy)).1
    have hy' := hy
    rw [hty] at hy' hYn
    obtain ⟨G', G₀, hG'r, hDel, happ, hlegs⟩ := end_run shadedKit₀ (r.sbParts d).vy.1.2 (r.sbParts d).yg _ hG h₁ h₂
      (r.slParts d).nx.2.1 hok.backward hy'.1 hy'.2.1 hy'.2.2 hYn (normNaming (r.slParts d).nx.2.2 nm₀)
    have hny : (r.slParts d).ny = (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
        (r.sbParts d).vy.1.2).norm (r.slParts d).nx.2.1 := by rw [Record.slParts_ny, hty]
    rw [← hny] at hG'r hDel happ hlegs
    have hG₀ := DelR.eq_of_run hlive hT₀n hG h₁ h₂ (fun it hit => hT₀g _ (RTree.citems_key _ it
      (mem_of_mem_runs (Delim.mem_runs hG) hit))) _ (by rw [← hny]; exact hDel)
    rw [hG₀] at hlegs
    rw [happ]
    -- the new run lies on the program of the hub
    have spec := RTree.norm_spec shadedKit₀ false _ (r.slParts d).nx.2.1 hok.backward hy'.1 hy'.2.1 hy'.2.2
    rw [← hny] at spec
    have hG'n : ∀ it ∈ G', it.node < (r.slParts d).ny.2.1.1.length := fun it hit =>
      (RTree.mem_ritems _ spec.2.1 it (mem_ritems_of_runs_sl hG'r hit)).2
    calc readingLegs ws' (slNaming r d nm zpx zpy zLx zLy) G'
        = readingLegs (r.slParts d).ny.2.1.1 (slNaming r d nm zpx zpy zLx zLy) G' :=
          readingLegs_congr_sl _ fun it hit => ⟨rfl, by rw [hm, hprog]; exact WordProgram.word_append _ _ (hG'n it hit)⟩
      _ = readingLegs (r.slParts d).nx.2.1.1 (normNaming (r.slParts d).nx.2.2 nm₀) Grr := by rw [hnm]; exact hlegs
      _ = readingLegs ws' (slNaming r d nm zpx zpy zLx zLy) Grr := by
          refine (readingLegs_congr_sl _ fun it hit => ⟨?_, ?_⟩).symm
          · have hk := sl_ty_lt hI hS (hGk it hit)
            rw [hlow _ hk, hok.naming _ _ (.inl hk)]
          · rw [hw' _ (hnode it hit), hwx _ (hnode it hit)]
  · -- the hub is `x`
    simp only [hs, ↓reduceIte] at hG h₁ h₂ hlive
    have hcx : r.graph.slClosedX d = false := by unfold DartCode.slClosedX; rw [hs, hfin]; rfl
    have htx : r.slTx d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
        (r.sbParts d).vx.1.2 := by unfold Record.slTx; rw [hcx]; rfl
    have hXn : (r.slTx d).keys.Nodup := by rw [htx]; exact (sl_pre_x_keys hI hS (hcnt.1 hcx)).1
    have hx' := hx
    rw [htx] at hx' hXn
    obtain ⟨hT₀n, hT₀g⟩ := keys_of_subst_sl hXn (hcnt.1 hcx)
    obtain ⟨G', G₀, hG'r, hDel, happ, hlegs⟩ := end_run shadedKit₀ (r.sbParts d).vx.1.2 (r.sbParts d).xg _ hG h₁ h₂
      ((r.sbParts d).sLL.2, F₀) (Record.sb_sLL_spec hI d).2.1 hx'.1 hx'.2.1 hx'.2.2 hXn nm₀
    have hnx : (r.slParts d).nx = (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
        (r.sbParts d).vx.1.2).norm ((r.sbParts d).sLL.2, F₀) := by rw [Record.slParts_nx, htx]
    rw [← hnx] at hG'r hDel happ hlegs
    have hG₀ := DelR.eq_of_run hlive hT₀n hG h₁ h₂ (fun it hit => hT₀g _ (RTree.citems_key _ it
      (mem_of_mem_runs (Delim.mem_runs hG) hit))) _ (by rw [← hnx]; exact hDel)
    rw [hG₀] at hlegs
    rw [happ]
    have spec := RTree.norm_spec shadedKit₀ false _ ((r.sbParts d).sLL.2, F₀) (Record.sb_sLL_spec hI d).2.1
      hx'.1 hx'.2.1 hx'.2.2
    rw [← hnx] at spec
    have kA := (RTree.norm_keys_sub (r.slTx d) ((r.sbParts d).sLL.2, F₀)).1
    rw [← Record.slParts_nx] at kA
    have hG'm : ∀ it ∈ G', it ∈ (r.slParts d).nx.1.ritems := fun it hit => mem_ritems_of_runs_sl hG'r hit
    have hG'k : ∀ it ∈ G', it.key < (r.slParts d).nx.2.1.2 := fun it hit =>
      spec.2.2.1 _ (RTree.key_mem_keys_of_ritems _ it (hG'm it hit))
    have tY := RTree.norm_touched' (r.slTy d) (r.slParts d).nx.2.1
    rw [← Record.slParts_ny] at tY
    rw [applyAll_untouched (r.slParts d).ny.2.2 G' fun x hx'' it hit hm' => by
      have hk := RTree.key_mem_keys_of_ritems _ it (hG'm it hit)
      rcases tY x hx'' _ hm' with h' | h' <;> rcases kA _ hk with h'' | h''
      · exact sl_XY_disj hI hS h'' h'
      · have := sl_ty_lt hI hS h'; omega
      · have := hG'k it hit; omega
      · have := hG'k it hit; omega]
    have hG'n : ∀ it ∈ G', it.node < (r.slParts d).nx.2.1.1.length := fun it hit =>
      (RTree.mem_ritems _ spec.2.1 it (hG'm it hit)).2
    have hGlt : ∀ it ∈ Grr, it.key < F₀ := fun it hit => hx'.2.1 _ (keys_mem_subst_sl (RTree.citems_key _ it
      (mem_of_mem_runs (Delim.mem_runs hG) hit)))
    calc readingLegs ws' (slNaming r d nm zpx zpy zLx zLy) G'
        = readingLegs (r.slParts d).nx.2.1.1 (normNaming (r.slParts d).nx.2.2 nm₀) G' := by
          refine readingLegs_congr_sl _ fun it hit => ⟨?_, ?_⟩
          · rw [hnm, hoky.naming _ _ (.inl (hG'k it hit))]
          · rw [hm, hprog, hmy, List.append_assoc]; exact WordProgram.word_append _ _ (hG'n it hit)
      _ = readingLegs (r.sbParts d).sLL.2 nm₀ Grr := hlegs
      _ = readingLegs ws' (slNaming r d nm zpx zpy zLx zLy) Grr := by
          refine (readingLegs_congr_sl _ fun it hit => ⟨hlow _ (hGlt it hit), ?_⟩).symm
          rw [hw' _ (hnode it hit), hwL _ (hnode it hit)]

end Hub

end Record

end SymPlGH.Paper.Section14Record
