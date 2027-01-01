module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedPorts
public import SymPlGH.Paper.Section14RecordMoveWLPContentSteps
public import SymPlGH.Paper.Section14RecordNormSpec

/-!
# The runs of the shaded doubled leaf: the box refers below its program (proof of Lemma 14.23)

Each step of the pipeline of the box of the leaf keeps the program referring backwards and the expressions referring
below it (`WlpGood`): the rotations of a content by items on the program, the box of a tree below the program, its
regrouping along entries on the program and the cups of crossings on the program. So the rotated content of `W`
(`Record.slRf₂_good`), the box with its cups (`Record.slCoarse_good`) and the regrouped box (`Record.slBoxR_good`)
refer below their programs, and the entries of the output list lie on the program of the box with its cups
(`Record.slOutList_lt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## The steps -/

theorem slNearNode_good_ex {ws : WordProgram} (hB : Backward ws) {p : ℕ} (hp : p < ws.length) (inv : Bool) :
    Backward (slNearNode ws p inv).2 ∧ (slNearNode ws p inv).1 < (slNearNode ws p inv).2.length ∧
      ∃ more, (slNearNode ws p inv).2 = ws ++ more := by
  unfold slNearNode
  split
  · exact ⟨hB, hp, [], by simp⟩
  · exact ⟨hB.snoc_dual' hp, by simp, _, rfl⟩

theorem slRegroupNodes_good_ex : ∀ (ws : WordProgram) (l : List (ℕ × Bool)), Backward ws → (∀ x ∈ l, x.1 < ws.length) →
    Backward (slRegroupNodes ws l).2 ∧ (∃ more, (slRegroupNodes ws l).2 = ws ++ more) ∧
      ∀ q ∈ (slRegroupNodes ws l).1, q < (slRegroupNodes ws l).2.length
  | ws, [], hB, _ => ⟨hB, ⟨[], by simp [slRegroupNodes]⟩, by simp [slRegroupNodes]⟩
  | ws, x :: xs, hB, h => by
    obtain ⟨hB₁, hq, ⟨m, hm⟩⟩ := slNearNode_good_ex hB (h x List.mem_cons_self) x.2
    obtain ⟨hB₂, ⟨m', hm'⟩, hl⟩ := slRegroupNodes_good_ex (slNearNode ws x.1 x.2).2 xs hB₁ (fun y hy => by
      have := h y (List.mem_cons_of_mem _ hy); rw [hm, List.length_append]; omega)
    refine ⟨hB₂, ⟨m ++ m', by simp only [slRegroupNodes]; rw [hm', hm, List.append_assoc]⟩, fun q hq' => ?_⟩
    simp only [slRegroupNodes, List.mem_cons] at hq'
    rcases hq' with rfl | hq'
    · show _ < (slRegroupNodes (slNearNode ws x.1 x.2).2 xs).2.length
      rw [hm', List.length_append]; omega
    · exact hl q hq'

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem slRotItem_good {rf : Record × BVForm} (hg : WlpGood rf.1) (x : ℕ × Bool) (hx : x.1 < rf.1.program.length) :
    WlpGood (slRotItem ops x rf).1 ∧ ∃ more, (slRotItem ops x rf).1.program = rf.1.program ++ more := by
  obtain ⟨hB₁, hq, ⟨m, hm⟩⟩ := slNearNode_good_ex hg.1 hx x.2
  have hg₁ : WlpGood ({ rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 } : Record) :=
    wlpGood_progExt hg hB₁ ⟨m, hm⟩
  refine ⟨wlpGood_pushExprs hg₁ _ fun e he => ?_, ⟨m, by
    unfold slRotItem; dsimp only; rw [Record.pushExprs_program']; exact hm⟩⟩
  unfold rotateNodes at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · unfold rotSideNode; split <;> exact hq
  · unfold rotSideNode; split <;> exact hq
  · trivial
  · trivial
  · trivial

theorem slRotItems_good : ∀ (xs : List (ℕ × Bool)) {rf : Record × BVForm}, WlpGood rf.1 →
    (∀ x ∈ xs, x.1 < rf.1.program.length) →
    WlpGood (slRotItems ops xs rf).1 ∧ ∃ more, (slRotItems ops xs rf).1.program = rf.1.program ++ more
  | [], rf, hg, _ => ⟨hg, [], by simp [slRotItems]⟩
  | x :: xs, rf, hg, hl => by
    obtain ⟨hg₁, ⟨m, hm⟩⟩ := slRotItem_good ops hg x (hl x List.mem_cons_self)
    obtain ⟨hg₂, ⟨m', hm'⟩⟩ := slRotItems_good xs hg₁ (fun y hy => by
      have := hl y (List.mem_cons_of_mem _ hy); rw [hm, List.length_append]; omega)
    exact ⟨hg₂, m ++ m', by simp only [slRotItems]; rw [hm', hm, List.append_assoc]⟩

theorem slBoxOf_good (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) {r : Record} (hg : WlpGood r)
    (ht : t.NodesBelow r.program.length) :
    WlpGood (slBoxOf ops scale s t N r).1 ∧ ∃ more, (slBoxOf ops scale s t N r).1.program = r.program ++ more := by
  unfold slBoxOf
  split
  · refine ⟨wlpGood_pushExprs hg _ fun e he => ?_, [], by simp [slUnitBox, Record.pushExprs_program']⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [ENode.NodesBelow]
  · have hB₁ : Backward (r.program ++ [.letter (K.wire N).1 (K.wire N).2]) :=
      hg.1.snoc' (fun _ _ h => by cases h) (fun _ h => by cases h)
    have hg₁ : WlpGood ({ r with program := r.program ++ [.letter (K.wire N).1 (K.wire N).2] } : Record) :=
      wlpGood_progExt hg hB₁ ⟨_, rfl⟩
    refine ⟨wlpGood_pushExprs hg₁ _ fun e he => ?_, [.letter (K.wire N).1 (K.wire N).2], by
      simp [slBoxStep, Record.pushExprs_program']⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · refine ⟨by simp, fun p hp => ?_⟩
      simp only [List.mem_singleton] at hp; subst hp; simp
    · exact RTree.nodesBelow_le (by simp) t ht
    · trivial
    · trivial

theorem slIdents_below_ex {b : ℕ} : ∀ (g : ℕ) (qs : List ℕ), (∀ q ∈ qs, q < b) → ∀ e ∈ slIdents g qs, e.NodesBelow b
  | _, [], _, e, he => by simp [slIdents] at he
  | _, [q], h, e, he => by
    simp only [slIdents, List.mem_singleton] at he; subst he; exact h q List.mem_cons_self
  | g, q :: q' :: qs, h, e, he => by
    simp only [slIdents, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
    rcases he with rfl | he | rfl
    · exact h q List.mem_cons_self
    · exact slIdents_below_ex (g + 1) (q' :: qs) (fun y hy => h y (List.mem_cons_of_mem _ hy)) e he
    · trivial

theorem slRegroup_good (cs : List (ℕ × Bool)) {rf : Record × BVForm} (hg : WlpGood rf.1)
    (hcs : ∀ x ∈ cs, x.1 < rf.1.program.length) :
    WlpGood (slRegroup cs rf).1 ∧ ∃ more, (slRegroup cs rf).1.program = rf.1.program ++ more := by
  unfold slRegroup
  split
  · exact ⟨hg, [], by simp⟩
  · obtain ⟨hB₁, hpre, hl⟩ := slRegroupNodes_good_ex rf.1.program cs hg.1 hcs
    have hg₁ : WlpGood ({ rf.1 with program := (slRegroupNodes rf.1.program cs).2 } : Record) :=
      wlpGood_progExt hg hB₁ hpre
    refine ⟨wlpGood_pushExprs hg₁ _ fun e he => ?_, by
      obtain ⟨m, hm⟩ := hpre; exact ⟨m, by dsimp only; rw [Record.pushExprs_program']; exact hm⟩⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (he | he) | rfl | rfl
    · exact slIdents_below_ex _ _ hl e he
    · exact slIdents_below_ex _ _ hl e he
    · trivial
    · trivial

theorem slCupChain_good (ws : WordProgram) : ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) {rf : Record × BVForm},
    WlpGood rf.1 → (∀ c ∈ cs, c.2.2.1 < rf.1.program.length) →
    WlpGood (slCupChain ws cs rf).1 ∧ ∃ more, (slCupChain ws cs rf).1.program = rf.1.program ++ more
  | [], rf, hg, _ => ⟨hg, [], by simp [slCupChain]⟩
  | (a, k, p, inv) :: rest, rf, hg, hl => by
    simp only [slCupChain]
    obtain ⟨hB₁, hq, ⟨m, hm⟩⟩ := slNearNode_good_ex hg.1 (hl _ List.mem_cons_self) inv
    have hg₁ : WlpGood ({ rf.1 with program := (slNearNode rf.1.program p inv).2 } : Record) :=
      wlpGood_progExt hg hB₁ ⟨m, hm⟩
    have hg₂ : WlpGood (cupAtStep k (slNearNode rf.1.program p inv).1
        ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2)).1 := by
      refine wlpGood_pushExprs hg₁ _ fun e he => ?_
      simp only [cupNodes, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact hq
    have hp₂ : (cupAtStep k (slNearNode rf.1.program p inv).1
        ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2)).1.program = rf.1.program ++ m := by
      simp only [cupAtStep, Record.pushExprs_program']; exact hm
    obtain ⟨hg₃, ⟨m', hm'⟩⟩ := slCupChain_good ws rest hg₂ (fun c hc => by
      have := hl c (List.mem_cons_of_mem _ hc); rw [hp₂, List.length_append]; omega)
    exact ⟨hg₃, m ++ m', by rw [hm', hp₂, List.append_assoc]⟩

theorem slRegroupOut_good (V : List (ℕ × Bool)) (cf : Option (List (ℕ × Bool))) {rf : Record × BVForm}
    (hg : WlpGood rf.1) (hV : ∀ x ∈ V, x.1 < rf.1.program.length)
    (hcf : ∀ C, cf = some C → ∀ x ∈ C, x.1 < rf.1.program.length) :
    WlpGood (slRegroupOut V cf rf).1 ∧ ∃ more, (slRegroupOut V cf rf).1.program = rf.1.program ++ more := by
  cases cf with
  | none => exact ⟨hg, [], by simp [slRegroupOut]⟩
  | some C =>
    refine slRegroup_good _ hg fun x hx => ?_
    simp only [List.mem_append, List.mem_map, List.mem_reverse] at hx
    rcases hx with ⟨y, hy, rfl⟩ | hx
    · exact hcf C rfl y hy
    · exact hV x hx

/-! ## The box of the leaf -/

namespace Record

variable (scale : ℕ → ℕ)

/-- The closed tree of the leaf in normal form lies on the program of the normal forms. -/
theorem slLeafTree_below {r : Record} (hI : RunInv K r) (d : ℕ) :
    (r.slLeafTree d).NodesBelow (r.slProgram d).length := by
  have hx := Record.sl_pre_x hI d
  have hy := Record.sl_pre_y hI d
  have nx := (RTree.norm_spec shadedKit₀ false (r.slTx d)
    ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) (Record.sb_sLL_spec hI d).2.1 hx.1 hx.2.1
    hx.2.2).2.1
  have ny := (RTree.norm_spec shadedKit₀ false (r.slTy d) (r.slParts d).nx.2.1
    (Record.sl_norm_x hI d shadedKit₀ false).backward hy.1 hy.2.1 hy.2.2).2.1
  unfold Record.slLeafTree
  split
  · show (r.slParts d).ny.1.NodesBelow (r.slParts d).ny.2.1.1.length
    rw [Record.slParts_ny]; exact ny
  · obtain ⟨b, eb⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
    have h1 : (r.slParts d).nx.1.NodesBelow (r.slParts d).nx.2.1.1.length := by
      rw [Record.slParts_nx]; exact nx
    refine RTree.nodesBelow_le ?_ _ h1
    show _ ≤ (r.slParts d).ny.2.1.1.length
    rw [eb]; simp

/-- **The rotated content of `W` refers below its program.** -/
theorem slRf₂_good {r : Record} (hI : RunInv K r) (d : ℕ) : WlpGood (r.slRf₂ ops d).1 := by
  have hprog := Record.sl_program_le hI d
  have hit := Record.sl_items_lt hI d
  have hg₀ : WlpGood (r.slRf₀ d).1 :=
    ⟨(Record.sl_norm_y hI d shadedKit₀ false).backward, fun e he => ENode.nodesBelow_mono hprog e (hI.exprsBelow e he)⟩
  obtain ⟨hg₁, ⟨m, hm⟩⟩ := slRotItems_good ops ((r.slY₀ d).map r.slItemFlag) hg₀ (fun x hx => by
    obtain ⟨it, hi, rfl⟩ := List.mem_map.mp hx
    rw [slItemFlag_fst]; have := hit it (by simp [hi]); show it.node < (r.slProgram d).length; omega)
  refine (slRotItems_good ops ((r.slA d).map r.slItemFlag) hg₁ (fun x hx => ?_)).1
  obtain ⟨it, hi, rfl⟩ := List.mem_map.mp hx
  rw [slItemFlag_fst, hm, List.length_append]
  have := hit it (by simp [hi]); show it.node < (r.slProgram d).length + m.length; omega

/-- **The box of the leaf with its cups refers below its program**, which extends the program of the rotated
content. -/
theorem slCoarse_good {r : Record} (hI : RunInv K r) (d N : ℕ) :
    WlpGood (r.slCoarse ops scale d N).1 ∧
      ∃ more, (r.slCoarse ops scale d N).1.program = (r.slRf₂ ops d).1.program ++ more := by
  obtain ⟨m₂, hm₂⟩ := slRf₂_prog_ex ops r d
  have hlt : (r.slProgram d).length ≤ (r.slRf₂ ops d).1.program.length := by rw [hm₂]; simp
  obtain ⟨hgb, ⟨mb, hmb⟩⟩ := slBoxOf_good ops scale (r.graph.slSide d) (r.slLeafTree d) N (slRf₂_good ops hI d)
    (RTree.nodesBelow_le hlt _ (slLeafTree_below hI d))
  obtain ⟨hgg, ⟨mg, hmg⟩⟩ := slRegroup_good (r.slTu₀ d).clearStubs.contour.reverse hgb (fun x hx => by
    have := Record.sl_tu₀_clear_contour_lt hI d x (List.mem_reverse.mp hx)
    rw [hmb, List.length_append]; omega)
  obtain ⟨hgc, ⟨mc, hmc⟩⟩ := slCupChain_good (r.slRf₂ ops d).1.program
    (slStubCups (r.slRf₂ ops d).1.program (r.slTu₀ d) (r.slStubs d)) hgg (fun c hc => by
      unfold slStubCups at hc
      simp only [List.mem_map] at hc
      obtain ⟨x, hx, rfl⟩ := hc
      have hx' := (List.mem_filter.mp ((List.mem_mergeSort).mp hx)).1
      have := Record.sl_stubs_lt hI d x hx'
      show x.2.1 < _
      rw [hmg, hmb, List.length_append, List.length_append]; omega)
  exact ⟨hgc, mb ++ mg ++ mc, by
    show (slCupChain _ _ _).1.program = _
    rw [hmc, hmg, hmb]; simp [List.append_assoc]⟩

/-- **The regrouped box of the leaf refers below its program.** -/
theorem slBoxR_good {r : Record} (hI : RunInv K r) (d N : ℕ) : WlpGood (r.slBoxR ops scale d N).1 := by
  obtain ⟨hgc, ⟨mc, hmc⟩⟩ := slCoarse_good ops scale hI d N
  obtain ⟨m₂, hm₂⟩ := slRf₂_prog_ex ops r d
  have hP : ∀ x : ℕ × Bool, x.1 < (r.slProgram d).length → x.1 < (r.slCoarse ops scale d N).1.program.length :=
    fun x hx => by rw [hmc, hm₂]; simp only [List.length_append]; omega
  rw [slBoxR_eq]
  exact (slRegroupOut_good (r.slV d) (some (r.slCfine d)) hgc
    (fun x hx => hP x (Record.sl_tu₀_contour_lt hI d x (List.mem_of_mem_take hx)))
    (fun C hC x hx => by cases hC; exact hP x ((sl_cfineString hI d).1 x hx))).1

/-- **The entries of the output list lie on the program of the box with its cups.** -/
theorem slOutList_lt {r : Record} (hI : RunInv K r) (d N : ℕ) :
    ∀ x ∈ r.slOutList d, x.1 < (r.slCoarse ops scale d N).1.program.length := by
  obtain ⟨-, ⟨mc, hmc⟩⟩ := slCoarse_good ops scale hI d N
  obtain ⟨m₂, hm₂⟩ := slRf₂_prog_ex ops r d
  have hP : ∀ x : ℕ × Bool, x.1 < (r.slProgram d).length → x.1 < (r.slCoarse ops scale d N).1.program.length :=
    fun x hx => by rw [hmc, hm₂]; simp only [List.length_append]; omega
  intro x hx
  simp only [slOutList, List.mem_append, List.mem_map, List.mem_reverse] at hx
  rcases hx with ⟨y, hy, rfl⟩ | hx
  · exact hP y ((sl_cfineString hI d).1 y hy)
  · exact hP x (Record.sl_tu₀_contour_lt hI d x (List.mem_of_mem_take hx))

end Record

end SymPlGH.Paper.Section14Record
