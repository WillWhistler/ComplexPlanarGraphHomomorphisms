module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvBelowSteps

/-!
# The unshaded bigon on records: the nodes below the emitted vector and the face beyond (Theorem 14.10)

Below the emitted vector and below `G` lie fresh nodes of the disk step and the nodes below the old map `J`
(`vac_disk_below`); below the content of the face beyond and its map after the step of the face beyond lie fresh
nodes of that step and the nodes below the old content and its map (`vac_beyond_below`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **Below the emitted vector and `G`**: fresh nodes of the disk step and the nodes below the old map `J`. -/
def DiskBelow (s R : Record) (j dV dM : ℕ) : Prop :=
  ∃ Fd Fm : List ℕ, Fd.Nodup ∧ Fm.Nodup ∧ (∀ x ∈ Fd ++ Fm, s.exprs.length ≤ x ∧ x < R.exprs.length) ∧
    (BelowOf R dV).Perm (Fd ++ BelowOf s j) ∧ (BelowOf R dM).Perm (Fm ++ BelowOf s j)

theorem vac_disk_below (ops : KitFormOps K Kt letters bank Gen) (uTag pA pAd pB j : ℕ) (R₀ : Option ℕ) {s R : Record}
    (he : R.exprs = s.exprs ++ vacDiskNodes ops uTag s.exprs.length j pA pAd pB R₀) (hBk : s.ExprsBackward)
    (hBkR : R.ExprsBackward) (hj : j < s.exprs.length) :
    DiskBelow s R j (vacDiskNode s.exprs.length R₀) (vacDiskMap s.exprs.length R₀) := by
  have bj : BelowOf R j = BelowOf s j := belowOf_old he hBk hj
  have hl : R.exprs.length = s.exprs.length + (vacDiskNodes ops uTag s.exprs.length j pA pAd pB R₀).length := by
    rw [he, List.length_append]
  have G := fun k (hk : k < (vacDiskNodes ops uTag s.exprs.length j pA pAd pB R₀).length) => getElem_new he k hk
  rcases R₀ with _ | b
  · obtain ⟨h0, e0⟩ := G 0 (by simp [vacDiskNodes])
    obtain ⟨h1, e1⟩ := G 1 (by simp [vacDiskNodes])
    obtain ⟨h2, e2⟩ := G 2 (by simp [vacDiskNodes])
    obtain ⟨h3, e3⟩ := G 3 (by simp [vacDiskNodes])
    obtain ⟨h4, e4⟩ := G 4 (by simp [vacDiskNodes])
    obtain ⟨h5, e5⟩ := G 5 (by simp [vacDiskNodes])
    have b0 : BelowOf R (s.exprs.length + 0) = [s.exprs.length] := by
      rw [belowOf_new hBkR h0, e0]; simp [vacDiskNodes, ENode.refs]
    have b1 : BelowOf R (s.exprs.length + 1) = [s.exprs.length + 1] := by
      rw [belowOf_new hBkR h1, e1]; simp [vacDiskNodes, ENode.refs]
    have b2 : BelowOf R (s.exprs.length + 2) = (s.exprs.length + 2) :: (BelowOf s j ++ [s.exprs.length + 1]) := by
      rw [belowOf_new hBkR h2, e2]; simp [vacDiskNodes, ENode.refs, bj, b1]
    have b3 : BelowOf R (s.exprs.length + 3) =
        (s.exprs.length + 3) :: (s.exprs.length :: (s.exprs.length + 2) :: (BelowOf s j ++ [s.exprs.length + 1])) := by
      rw [belowOf_new hBkR h3, e3]
      simp only [vacDiskNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [show s.exprs.length = s.exprs.length + 0 from rfl, b0, b2]; rfl
    have b4 : BelowOf R (s.exprs.length + 4) = [s.exprs.length + 4] := by
      rw [belowOf_new hBkR h4, e4]; simp [vacDiskNodes, ENode.refs]
    have b5 : BelowOf R (s.exprs.length + 5) = (s.exprs.length + 5) :: ((s.exprs.length + 4) :: BelowOf R (s.exprs.length + 3)) := by
      rw [belowOf_new hBkR h5, e5]
      simp only [vacDiskNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, b4]
      rfl
    refine ⟨[s.exprs.length + 5, s.exprs.length + 4, s.exprs.length + 3, s.exprs.length, s.exprs.length + 2,
      s.exprs.length + 1], [s.exprs.length + 3, s.exprs.length, s.exprs.length + 2, s.exprs.length + 1],
      by simp, by simp, fun x hx => ?_, ?_, ?_⟩
    · rw [hl]; simp only [vacDiskNodes, List.length_cons, List.length_nil]
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · simp only [vacDiskNode]; rw [b5, b3]
      simp only [List.cons_append, List.nil_append]
      exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
        List.perm_append_comm))))
    · simp only [vacDiskMap]; rw [b3]
      simp only [List.cons_append, List.nil_append]
      exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ List.perm_append_comm))
  · obtain ⟨h0, e0⟩ := G 0 (by simp [vacDiskNodes])
    obtain ⟨h1, e1⟩ := G 1 (by simp [vacDiskNodes])
    obtain ⟨h2, e2⟩ := G 2 (by simp [vacDiskNodes])
    obtain ⟨h3, e3⟩ := G 3 (by simp [vacDiskNodes])
    obtain ⟨h4, e4⟩ := G 4 (by simp [vacDiskNodes])
    obtain ⟨h5, e5⟩ := G 5 (by simp [vacDiskNodes])
    obtain ⟨h6, e6⟩ := G 6 (by simp [vacDiskNodes])
    obtain ⟨h7, e7⟩ := G 7 (by simp [vacDiskNodes])
    have b0 : BelowOf R (s.exprs.length + 0) = [s.exprs.length] := by
      rw [belowOf_new hBkR h0, e0]; simp [vacDiskNodes, ENode.refs]
    have b1 : BelowOf R (s.exprs.length + 1) = [s.exprs.length + 1] := by
      rw [belowOf_new hBkR h1, e1]; simp [vacDiskNodes, ENode.refs]
    have b2 : BelowOf R (s.exprs.length + 2) = [s.exprs.length + 2, s.exprs.length, s.exprs.length + 1] := by
      rw [belowOf_new hBkR h2, e2]
      simp only [vacDiskNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [show s.exprs.length = s.exprs.length + 0 from rfl, b0, b1]; rfl
    have b3 : BelowOf R (s.exprs.length + 3) = [s.exprs.length + 3] := by
      rw [belowOf_new hBkR h3, e3]; simp [vacDiskNodes, ENode.refs]
    have b4 : BelowOf R (s.exprs.length + 4) = (s.exprs.length + 4) :: (BelowOf s j ++ [s.exprs.length + 3]) := by
      rw [belowOf_new hBkR h4, e4]; simp [vacDiskNodes, ENode.refs, bj, b3]
    have b5 : BelowOf R (s.exprs.length + 5) = (s.exprs.length + 5) :: ([s.exprs.length + 2, s.exprs.length, s.exprs.length + 1] ++
        ((s.exprs.length + 4) :: (BelowOf s j ++ [s.exprs.length + 3]))) := by
      rw [belowOf_new hBkR h5, e5]
      simp only [vacDiskNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, b2, b4]
    have b6 : BelowOf R (s.exprs.length + 6) = [s.exprs.length + 6] := by
      rw [belowOf_new hBkR h6, e6]; simp [vacDiskNodes, ENode.refs]
    have b7 : BelowOf R (s.exprs.length + 7) = (s.exprs.length + 7) :: ((s.exprs.length + 6) :: BelowOf R (s.exprs.length + 5)) := by
      rw [belowOf_new hBkR h7, e7]
      simp only [vacDiskNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, b6]
      rfl
    refine ⟨[s.exprs.length + 7, s.exprs.length + 6, s.exprs.length + 5, s.exprs.length + 2, s.exprs.length, s.exprs.length + 1, s.exprs.length + 4, s.exprs.length + 3],
      [s.exprs.length + 5, s.exprs.length + 2, s.exprs.length, s.exprs.length + 1, s.exprs.length + 4, s.exprs.length + 3], by simp, by simp, fun x hx => ?_, ?_, ?_⟩
    · rw [hl]; simp only [vacDiskNodes, List.length_cons, List.length_nil]
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · simp only [vacDiskNode]; rw [b7, b5]
      simp only [List.cons_append, List.nil_append]
      exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
        (List.Perm.cons _ (List.Perm.cons _ List.perm_append_comm))))))
    · simp only [vacDiskMap]; rw [b5]
      simp only [List.cons_append, List.nil_append]
      exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
        List.perm_append_comm))))

/-- **Below the content of the face beyond and its map after the step of the face beyond.** -/
theorem vac_beyond_below (ops : KitFormOps K Kt letters bank Gen) (r₀ : Record) (N pA : ℕ) (Y₁ Y₂ : List RItem)
    (r : Record) (fm : BVForm) (hBk : r.ExprsBackward)
    (hBkF : (vacRotStep ops r₀ Y₂ (vacJuxtStep ops N pA (vacRotStep ops r₀ Y₁ (r, fm)))).1.ExprsBackward)
    (hn : fm.node < r.exprs.length) (hm : fm.map < r.exprs.length) :
    StepBelow r (vacRotStep ops r₀ Y₂ (vacJuxtStep ops N pA (vacRotStep ops r₀ Y₁ (r, fm)))).1 fm
      (vacRotStep ops r₀ Y₂ (vacJuxtStep ops N pA (vacRotStep ops r₀ Y₁ (r, fm)))).2 := by
  set rf₁ := vacRotStep ops r₀ Y₁ (r, fm) with hrf₁
  set rf₂ := vacJuxtStep ops N pA rf₁ with hrf₂
  have e₁ : r.Extends rf₁.1 := vacExt_rotStep ops r₀ Y₁ (r, fm)
  have e₂ : rf₁.1.Extends rf₂.1 := vacExt_juxtStep ops N pA rf₁
  have e₃ : rf₂.1.Extends (vacRotStep ops r₀ Y₂ rf₂).1 := vacExt_rotStep ops r₀ Y₂ rf₂
  have B₂ : rf₂.1.ExprsBackward := exprsBackward_prefix e₃ hBkF
  have B₁ : rf₁.1.ExprsBackward := exprsBackward_prefix e₂ B₂
  have lt₁ : rf₁.2.node < rf₁.1.exprs.length ∧ rf₁.2.map < rf₁.1.exprs.length := by
    by_cases hY : Y₁ = []
    · have e : rf₁ = (r, fm) := by rw [hrf₁, hY]; simp [vacRotStep]
      rw [e]; exact ⟨hn, hm⟩
    · have hch := vacChain_rot ops r₀ hY (r, fm) hn hm
      exact ⟨hch.node_new.2, hch.map_new.2⟩
  have hch₂ := vacChain_juxt ops N pA rf₁ lt₁.1 lt₁.2
  have s₁ := vac_rot_below ops r₀ Y₁ (r, fm) hBk B₁ hn hm
  have s₂ := vac_juxt_below ops N pA rf₁ B₁ B₂ lt₁.1 lt₁.2
  have s₃ := vac_rot_below ops r₀ Y₂ rf₂ B₂ hBkF hch₂.node_new.2 hch₂.map_new.2
  exact (s₁.trans s₂ e₁.length_le e₂.length_le).trans s₃ (le_trans e₁.length_le e₂.length_le) e₃.length_le

end SymPlGH.Paper.Section14Record
