module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvBelow

/-!
# The unshaded bigon on records: the nodes below through the steps (Theorem 14.10, `The content`)

Below the emitted vector and below `G` lie fresh nodes of the disk step and the nodes below the old map `J`
(`vac_disk_below`); through a rotation and the juxtaposition with `β_N`, the nodes below the content and below the
map of a form gain fresh nodes of the step only (`vac_rot_below`, `vac_juxt_below`, `vac_beyond_below`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem exprsBackward_prefix {R R' : Record} (h : R.Extends R') (hBk : R'.ExprsBackward) : R.ExprsBackward := by
  intro i hi c hc
  obtain ⟨new, hn⟩ := h.exprs
  have hi' : i < R'.exprs.length := by rw [hn, List.length_append]; omega
  have e : R'.exprs[i] = R.exprs[i] := by rw [List.getElem_of_eq hn, List.getElem_append_left hi]
  exact hBk i hi' c (by rw [e]; exact hc)

theorem rot_below_abs {s R : Record} {f : BVForm} {k c : ℕ} {eR eL : ENode}
    (he : R.exprs = s.exprs ++ [eR, eL, .rotMap s.exprs.length (s.exprs.length + 1) f.map k, .scalar c (s.exprs.length + 2), .rotate f.node k])
    (heR : eR.refs = []) (heL : eL.refs = []) (hBk : s.ExprsBackward)
    (hBkR : R.ExprsBackward) (hfn : f.node < s.exprs.length) (hfm : f.map < s.exprs.length) :
    BelowOf R (s.exprs.length + 4) = [s.exprs.length + 4] ++ BelowOf s f.node ∧
      BelowOf R (s.exprs.length + 3) = [s.exprs.length + 3, s.exprs.length + 2, s.exprs.length, s.exprs.length + 1] ++ BelowOf s f.map := by
  have G : ∀ j (hj : j < 5), ∃ h : s.exprs.length + j < R.exprs.length, R.exprs[s.exprs.length + j] =
      [eR, eL, .rotMap s.exprs.length (s.exprs.length + 1) f.map k, .scalar c (s.exprs.length + 2), .rotate f.node k][j] := fun j hj => by
    exact getElem_new he j (by simpa using hj)
  obtain ⟨h0, e0⟩ := G 0 (by omega)
  obtain ⟨h1, e1⟩ := G 1 (by omega)
  obtain ⟨h2, e2⟩ := G 2 (by omega)
  obtain ⟨h3, e3⟩ := G 3 (by omega)
  obtain ⟨h4, e4⟩ := G 4 (by omega)
  have bm : BelowOf R f.map = BelowOf s f.map := belowOf_old he hBk (by omega)
  have bn : BelowOf R f.node = BelowOf s f.node := belowOf_old he hBk (by omega)
  have b0 : BelowOf R (s.exprs.length + 0) = [s.exprs.length] := by rw [belowOf_new hBkR h0, e0]; simp [heR]
  have b1 : BelowOf R (s.exprs.length + 1) = [s.exprs.length + 1] := by rw [belowOf_new hBkR h1, e1]; simp [heL]
  have b2 : BelowOf R (s.exprs.length + 2) = [s.exprs.length + 2, s.exprs.length, s.exprs.length + 1] ++ BelowOf s f.map := by
    rw [belowOf_new hBkR h2, e2]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, bm, b1]
    rw [show s.exprs.length = s.exprs.length + 0 from rfl, b0]; simp
  have b3 : BelowOf R (s.exprs.length + 3) = [s.exprs.length + 3, s.exprs.length + 2, s.exprs.length, s.exprs.length + 1] ++ BelowOf s f.map := by
    rw [belowOf_new hBkR h3, e3]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, b2]
    simp
  have b4 : BelowOf R (s.exprs.length + 4) = [s.exprs.length + 4] ++ BelowOf s f.node := by
    rw [belowOf_new hBkR h4, e4]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, bn]
    rfl
  exact ⟨b4, b3⟩

theorem vac_rot_below (ops : KitFormOps K Kt letters bank Gen) (r₀ : Record) (Y : List RItem) (rf : Record × BVForm)
    (hBk : rf.1.ExprsBackward) (hBkR : (vacRotStep ops r₀ Y rf).1.ExprsBackward) (hn : rf.2.node < rf.1.exprs.length)
    (hm : rf.2.map < rf.1.exprs.length) : StepBelow rf.1 (vacRotStep ops r₀ Y rf).1 rf.2 (vacRotStep ops r₀ Y rf).2 := by
  by_cases hY : Y = []
  · subst hY
    have e : vacRotStep ops r₀ [] rf = rf := by simp [vacRotStep]
    rw [e]; exact StepBelow.refl _ _
  have hch := vacChain_rot ops r₀ hY rf hn hm
  have hf' := vacRotStep_eq ops r₀ hY rf
  have hR : ∀ s' o, (rotSideNode ops s' ((rf.1.vacPushWords (dualChain r₀ rf.1.program.length Y).1).program.word
      (dualChain r₀ rf.1.program.length Y).2) (dualChain r₀ rf.1.program.length Y).2 o).refs = [] :=
    fun s' o => by cases o <;> rfl
  obtain ⟨b4, b3⟩ := rot_below_abs (s := rf.1) (R := (vacRotStep ops r₀ Y rf).1) hch.exprs
    (hR true _) (hR false _) hBk hBkR hn hm
  have hlen : (vacRotStep ops r₀ Y rf).1.exprs.length = rf.1.exprs.length + 5 := by
    rw [hch.exprs, List.length_append]; rfl
  have fn : (vacRotStep ops r₀ Y rf).2.node = rf.1.exprs.length + 4 := by rw [hf']; rfl
  have fm : (vacRotStep ops r₀ Y rf).2.map = rf.1.exprs.length + 3 := by rw [hf']; rfl
  refine ⟨[rf.1.exprs.length + 4], [rf.1.exprs.length + 3, rf.1.exprs.length + 2, rf.1.exprs.length,
    rf.1.exprs.length + 1], by simp, by simp, fun x hx => ?_, by rw [fn, b4], by rw [fm, b3]⟩
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega

theorem juxt_below_abs {s R : Record} {f : BVForm} {a hd N' c t pA : ℕ} {src tgt : List ℕ}
    (he : R.exprs = s.exprs ++ ([.fixed a [] [pA], .fixedMap hd [pA] [pA], .fixedMap t src tgt] ++
      juxtNodes (s.exprs.length + 3) f ⟨s.exprs.length, none, some N', s.exprs.length + 1⟩ (s.exprs.length + 2) c))
    (hBk : s.ExprsBackward) (hBkR : R.ExprsBackward) (hfn : f.node < s.exprs.length) (hfm : f.map < s.exprs.length) :
    BelowOf R (s.exprs.length + 6) = (s.exprs.length + 6) :: (BelowOf s f.node ++ [s.exprs.length]) ∧
      BelowOf R (s.exprs.length + 5) = (s.exprs.length + 5) :: (s.exprs.length + 4) :: (s.exprs.length + 2) :: (s.exprs.length + 3) :: (BelowOf s f.map ++ [s.exprs.length + 1]) := by
  have G : ∀ j (hj : j < 7), ∃ h : s.exprs.length + j < R.exprs.length, R.exprs[s.exprs.length + j] =
      ([.fixed a [] [pA], .fixedMap hd [pA] [pA], .fixedMap t src tgt] ++
        juxtNodes (s.exprs.length + 3) f ⟨s.exprs.length, none, some N', s.exprs.length + 1⟩ (s.exprs.length + 2) c)[j]'(by
          simp [juxtNodes]; omega) := fun j hj =>
    getElem_new he j (by simp [juxtNodes]; omega)
  obtain ⟨h0, e0⟩ := G 0 (by omega)
  obtain ⟨h1, e1⟩ := G 1 (by omega)
  obtain ⟨h2, e2⟩ := G 2 (by omega)
  obtain ⟨h3, e3⟩ := G 3 (by omega)
  obtain ⟨h4, e4⟩ := G 4 (by omega)
  obtain ⟨h5, e5⟩ := G 5 (by omega)
  obtain ⟨h6, e6⟩ := G 6 (by omega)
  have bm : BelowOf R f.map = BelowOf s f.map := belowOf_old he hBk (by omega)
  have bn : BelowOf R f.node = BelowOf s f.node := belowOf_old he hBk (by omega)
  have b0 : BelowOf R (s.exprs.length + 0) = [s.exprs.length] := by rw [belowOf_new hBkR h0, e0]; simp [ENode.refs]
  have b1 : BelowOf R (s.exprs.length + 1) = [s.exprs.length + 1] := by rw [belowOf_new hBkR h1, e1]; simp [ENode.refs]
  have b2 : BelowOf R (s.exprs.length + 2) = [s.exprs.length + 2] := by rw [belowOf_new hBkR h2, e2]; simp [ENode.refs]
  have b3 : BelowOf R (s.exprs.length + 3) = (s.exprs.length + 3) :: (BelowOf s f.map ++ [s.exprs.length + 1]) := by
    rw [belowOf_new hBkR h3, e3]; simp [juxtNodes, ENode.refs, bm, b1]
  have b4 : BelowOf R (s.exprs.length + 4) = (s.exprs.length + 4) :: ((s.exprs.length + 2) :: (s.exprs.length + 3) :: (BelowOf s f.map ++ [s.exprs.length + 1])) := by
    rw [belowOf_new hBkR h4, e4]
    simp only [juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero,
      ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [b2, b3]; rfl
  have b5 : BelowOf R (s.exprs.length + 5) = (s.exprs.length + 5) :: BelowOf R (s.exprs.length + 4) := by
    rw [belowOf_new hBkR h5, e5]
    simp only [juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero,
      ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have b6 : BelowOf R (s.exprs.length + 6) = (s.exprs.length + 6) :: (BelowOf s f.node ++ [s.exprs.length]) := by
    rw [belowOf_new hBkR h6, e6]
    simp only [juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero,
      ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil, bn]
    rw [show s.exprs.length = s.exprs.length + 0 from rfl, b0]; rfl
  exact ⟨b6, by rw [b5, b4]⟩

theorem vac_juxt_below (ops : KitFormOps K Kt letters bank Gen) (N pA : ℕ) (rf : Record × BVForm)
    (hBk : rf.1.ExprsBackward) (hBkR : (vacJuxtStep ops N pA rf).1.ExprsBackward) (hn : rf.2.node < rf.1.exprs.length)
    (hm : rf.2.map < rf.1.exprs.length) : StepBelow rf.1 (vacJuxtStep ops N pA rf).1 rf.2 (vacJuxtStep ops N pA rf).2 := by
  obtain ⟨he, -, -, -, h2f⟩ := vacJuxtStep_eq ops N pA rf
  obtain ⟨b6, b5⟩ := juxt_below_abs (s := rf.1) (R := (vacJuxtStep ops N pA rf).1) he
    hBk hBkR hn hm
  have hlen : (vacJuxtStep ops N pA rf).1.exprs.length = rf.1.exprs.length + 7 := by
    rw [he, List.length_append]; rfl
  have fn : (vacJuxtStep ops N pA rf).2.node = rf.1.exprs.length + 6 := by rw [h2f]
  have fm : (vacJuxtStep ops N pA rf).2.map = rf.1.exprs.length + 5 := by rw [h2f]
  refine ⟨[rf.1.exprs.length + 6, rf.1.exprs.length], [rf.1.exprs.length + 5, rf.1.exprs.length + 4,
    rf.1.exprs.length + 2, rf.1.exprs.length + 3, rf.1.exprs.length + 1], by simp, by simp,
    fun x hx => ?_, ?_, ?_⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rw [fn, b6]
    simp only [List.cons_append, List.singleton_append]
    exact List.Perm.cons _ List.perm_append_comm
  · rw [fm, b5]
    simp only [List.cons_append, List.nil_append]
    exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ List.perm_append_comm)))

end SymPlGH.Paper.Section14Record
