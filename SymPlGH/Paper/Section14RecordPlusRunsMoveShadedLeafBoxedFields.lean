module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedFresh
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalStage
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoveredOp
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxSides
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxStart
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAbsentSteps
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAbsentAbove
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsMergeRow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBounds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsRot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxW
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsFacts
public import SymPlGH.Paper.Section14RecordMoveShadedFacesPreValue
public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipeBox

/-!
# The runs of the shaded doubled leaf: the nodes and letters of the record after the box (proof of Lemma 14.23)

In the final digon the record after the box (`Record.slBoxRec`) has the program and the expressions of the record `r'`
after the move, which extends the content of `W` after the retirement of the closed tree of the leaf
(`Record.slRf₃_extends_final`). The nodes that the first retirement reads lie where it needs them: the rotated content
of `W` and the regrouped box are nodes of their expressions (`Record.slRf₂_node_lt`, `slRetBox_node_lt`), the nodes of
the fresh crossings lie on the program of the regrouped box (`Record.slBoxPs_lt_NV`) and are the ports of closings of
the expressions (`Record.slBoxPs_roots`), and the items that `W` and the box face read after the box lie on the
program of the rotated content (`Record.slBox_zn`). For the leaf at `y` the items `S_h M' C_r` read as many letters as
`S_h ρ A` and the contour of the closed tree of the leaf after the block `V` (`Record.slBox_i₀`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## The node of a box is one of its expressions -/

section BoxNode

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem slBoxOf_node_lt_ex (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record) :
    (slBoxOf ops scale s t N r).2.node < (slBoxOf ops scale s t N r).1.exprs.length := by
  unfold slBoxOf slUnitBox slBoxStep
  split <;> simp [Record.pushExprs_eq_with']

theorem slRegroup_node_lt_ex (cs : List (ℕ × Bool)) {rf : Record × BVForm} (h : rf.2.node < rf.1.exprs.length) :
    (slRegroup cs rf).2.node < (slRegroup cs rf).1.exprs.length := by
  unfold slRegroup
  split
  · exact h
  · simp only [Record.pushExprs_eq_with', List.length_append, List.length_cons, List.length_nil]
    omega

theorem slCupChain_node_lt_ex (ws : WordProgram) : ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) (rf : Record × BVForm),
    rf.2.node < rf.1.exprs.length → (slCupChain ws cs rf).2.node < (slCupChain ws cs rf).1.exprs.length
  | [], _, h => h
  | (_, k, p, inv) :: rest, rf, _ => by
    simp only [slCupChain]
    exact slCupChain_node_lt_ex ws rest _ (by
      simp [cupAtStep, closeForm, cupNodes, Record.pushExprs_eq_with'])

theorem slRegroupOut_node_lt_ex (V : List (ℕ × Bool)) (cf : Option (List (ℕ × Bool))) {rf : Record × BVForm}
    (h : rf.2.node < rf.1.exprs.length) : (slRegroupOut V cf rf).2.node < (slRegroupOut V cf rf).1.exprs.length := by
  cases cf with
  | none => exact h
  | some C => exact slRegroup_node_lt_ex _ h

/-- **The node of the regrouped box of a retirement is one of its expressions.** -/
theorem slRetBox_node_lt (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ) (stubs : List (ℕ × ℕ × Bool))
    (V : List (ℕ × Bool)) (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm) :
    (slRetBox ops scale s t t₀ N stubs V cf rf).2.node < (slRetBox ops scale s t t₀ N stubs V cf rf).1.exprs.length :=
  slRegroupOut_node_lt_ex _ _ (slCupChain_node_lt_ex _ _ _ (slRegroup_node_lt_ex _ (slBoxOf_node_lt_ex ops _ _ _ _ _)))

/-- **The nodes of the duals of a list of nodes lie on the program that holds them**, when the nodes read forwards lie
on the program. -/
theorem slRegroupNodes_lt_ex : ∀ (ws : WordProgram) (l : List (ℕ × Bool)), (∀ x ∈ l, x.2 = true → x.1 < ws.length) →
    ws.length ≤ (slRegroupNodes ws l).2.length ∧ ∀ q ∈ (slRegroupNodes ws l).1, q < (slRegroupNodes ws l).2.length
  | ws, [], _ => ⟨le_refl _, by simp [slRegroupNodes]⟩
  | ws, x :: xs, h => by
    have hq : (slNearNode ws x.1 x.2).1 < (slNearNode ws x.1 x.2).2.length ∧
        ws.length ≤ (slNearNode ws x.1 x.2).2.length := by
      unfold slNearNode
      split
      · rename_i hinv; exact ⟨h x List.mem_cons_self hinv, le_refl _⟩
      · simp
    obtain ⟨h1, h2⟩ := slRegroupNodes_lt_ex (slNearNode ws x.1 x.2).2 xs
      (fun y hy hb => lt_of_lt_of_le (h y (List.mem_cons_of_mem _ hy) hb) hq.2)
    refine ⟨hq.2.trans h1, fun q hq' => ?_⟩
    simp only [slRegroupNodes, List.mem_cons] at hq'
    rcases hq' with rfl | hq'
    · exact lt_of_lt_of_le hq.1 h1
    · exact h2 q hq'

/-- **The closings of a list of nodes read forwards have those nodes as ports.** -/
theorem slCloseItems_ports_ex (i₀ : ℕ) : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm), ∀ x ∈ l, x.2 = true →
    ∃ e ∈ (slCloseItems i₀ l rf).1.exprs, x.1 ∈ e.portRoots
  | [], _, x, hx, _ => by simp at hx
  | y :: ys, rf, x, hx, hb => by
    simp only [slCloseItems]
    rcases List.mem_cons.mp hx with rfl | hx
    · set rf' := closeStep (i₀ + slLetters rf.1.program ys) (slNearNode rf.1.program x.1 x.2).1
        ({ rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 }, rf.2) with hrf'
      have hmem : ENode.close rf.2.node (i₀ + slLetters rf.1.program ys) x.1 ∈ rf'.1.exprs := by
        rw [hrf']
        simp [closeStep, Record.pushExprs_eq_with', slNearNode, hb]
      obtain ⟨-, ⟨new, hnew⟩⟩ := slCloseItems_ext i₀ ys rf'
      exact ⟨_, by rw [hnew]; exact List.mem_append_left _ hmem, by simp [ENode.portRoots]⟩
    · exact slCloseItems_ports_ex i₀ ys _ x hx hb

end BoxNode

/-! ## Items of the stretches with the sides of their crossings -/

theorem sbStretchNear_mem_ex : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (ns : List (Option ℕ)),
    ∀ it ∈ sbStretchNear fs keys ns, (∃ f ∈ fs, it ∈ f.2.ritems) ∨ some it.node ∈ ns
  | [], _, _, it, h => by simp [sbStretchNear] at h
  | f :: fs, keys, ns, it, h => by
    rw [sbStretchNear.eq_2] at h
    split at h
    · rcases List.mem_append.mp h with h | h
      · exact .inl ⟨f, List.mem_cons_self, h⟩
      · rcases sbStretchNear_mem_ex fs keys ns it h with ⟨g, hg, h'⟩ | h'
        · exact .inl ⟨g, List.mem_cons_of_mem _ hg, h'⟩
        · exact .inr h'
    · split at h
      · rename_i p hp
        rcases List.mem_cons.mp h with rfl | h
        · right
          cases ns with
          | nil => simp at hp
          | cons a t => simp at hp; subst hp; exact List.mem_cons_self
        · rcases sbStretchNear_mem_ex fs keys.tail ns.tail it h with ⟨g, hg, h'⟩ | h'
          · exact .inl ⟨g, List.mem_cons_of_mem _ hg, h'⟩
          · exact .inr (List.mem_of_mem_tail h')
      · rcases sbStretchNear_mem_ex fs keys.tail ns.tail it h with ⟨g, hg, h'⟩ | h'
        · exact .inl ⟨g, List.mem_cons_of_mem _ hg, h'⟩
        · exact .inr (List.mem_of_mem_tail h')

theorem sbStretchFar_mem_ex : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (ns : List (Option ℕ)),
    ∀ it ∈ sbStretchFar fs keys ns, some it.node ∈ ns
  | [], _, _, it, h => by simp [sbStretchFar] at h
  | f :: fs, keys, ns, it, h => by
    rw [sbStretchFar.eq_2] at h
    split at h
    · exact sbStretchFar_mem_ex fs keys ns it h
    · split at h
      · rename_i p hp
        rcases List.mem_append.mp h with h | h
        · exact List.mem_of_mem_tail (sbStretchFar_mem_ex fs keys.tail ns.tail it h)
        · simp only [List.mem_singleton] at h
          subst h
          cases ns with
          | nil => simp at hp
          | cons a t => simp at hp; subst hp; exact List.mem_cons_self
      · exact List.mem_of_mem_tail (sbStretchFar_mem_ex fs keys.tail ns.tail it h)

theorem sbItemsLen_relabel_ex (ws : WordProgram) (B : ℕ) (N : List ℕ) (l : List RItem) :
    sbItemsLen ws (l.map (relabel B N)) = sbItemsLen ws l := by
  unfold sbItemsLen
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun it _ => by simp [relabel_node]

theorem sbItemsLen_append_ex (ws : WordProgram) (a b : List RItem) :
    sbItemsLen ws (a ++ b) = sbItemsLen ws a + sbItemsLen ws b := by
  simp [sbItemsLen]

theorem Record.slItemFlag_fst (r : Record) (it : RItem) : (r.slItemFlag it).1 = it.node := by
  unfold Record.slItemFlag
  split <;> rfl

theorem slLetters_flags (r : Record) (ws : WordProgram) (l : List RItem) :
    slLetters ws (l.map r.slItemFlag) = sbItemsLen ws l := by
  unfold slLetters
  rw [itemsString_length_pairs, sbItemsLen_eq]
  simp only [List.map_map]
  congr 1
  refine List.map_congr_left fun it _ => ?_
  simp [Function.comp_def, Record.slItemFlag_fst]

theorem slLetters_dualList (ws : WordProgram) (l : List (ℕ × Bool)) :
    slLetters ws (dualList l) = slLetters ws l := by
  unfold slLetters dualList
  rw [itemsString_length_pairs, itemsString_length_pairs]
  simp only [List.map_map, List.map_reverse, List.sum_reverse]
  rfl

theorem slLetters_append_ex (ws : WordProgram) (a b : List (ℕ × Bool)) :
    slLetters ws (a ++ b) = slLetters ws a + slLetters ws b := by
  simp [slLetters, itemsString, List.flatMap_append]

theorem slLetters_grow_ex (ws more : WordProgram) (l : List (ℕ × Bool)) (h : ∀ x ∈ l, x.1 < ws.length) :
    slLetters (ws ++ more) l = slLetters ws l := by
  unfold slLetters; rw [itemsString_grow_sl ws more l h]

/-! ## The record of the run -/

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- The rotated content of `W` extends the record on the program of the normal forms. -/
theorem slRf₂_prog_ex (r : Record) (d : ℕ) : ∃ more, (r.slRf₂ ops d).1.program = r.slProgram d ++ more :=
  (slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _)).program

/-- **The rotated content of `W` is one of its expressions.** -/
theorem slRf₂_node_lt {r : Record} {d : ℕ} (hI : RunInv K r) (hWE : SLWEnds r d) :
    (r.slRf₂ ops d).2.node < (r.slRf₂ ops d).1.exprs.length := by
  have hc0 : (r.slRf₀ d).2.node < (r.slRf₀ d).1.exprs.length := by
    rw [show (r.slRf₀ d).2.node = (r.slW d).2.2 from Record.slFormOf_node r _]
    obtain ⟨its, hl, -⟩ := hI.contentItems _ hWE.W_mem
    show (r.slW d).2.2 < r.exprs.length
    exact Record.exprLegs_lt hl
  have h1 := (slRotItems_scratchOK ops (forms₀ := []) ((r.slY₀ d).map r.slItemFlag) (r.slRf₀ d)
    (by simp) (by simp) hc0).2.2
  exact (slRotItems_scratchOK ops (forms₀ := []) ((r.slA d).map r.slItemFlag) _ (by simp) (by simp) h1).2.2

/-- **In the final digon the record after the move extends the content of `W` after the retirement of the closed tree
of the leaf.** -/
theorem slRf₃_extends_final (test : Bool × RTree × WordProgram → Option ℕ) {r r' : Record} {d N : ℕ}
    (hop : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    (r.slRf₃ ops scale d N).1.Extends r' := by
  obtain ⟨N₁, N', hN₁, -, hp, he⟩ := shadedLeafOpAt_final ops test scale hop hf
  rw [hN] at hN₁
  cases hN₁
  have h := slRetire_ext ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
    (r.slTh₀ d).contour 0 none (r.slRf₃ ops scale d N)
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := h
  exact ⟨⟨m, by rw [hp, hm]⟩, ⟨n, by rw [he, hn]⟩⟩

/-- **The record after the box extends the content of `W` after the retirement of the closed tree of the leaf.** -/
theorem slBoxRec_ext (test : Bool × RTree × WordProgram → Option ℕ) {r r' : Record} {d N : ℕ}
    (hop : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    (r.slRf₃ ops scale d N).1.Extends (r.slBoxRec ops scale r' d N) := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := slRf₃_extends_final ops scale test hop hf hN
  exact ⟨⟨m, by rw [slBoxRec_program]; exact hm⟩, ⟨n, by rw [slBoxRec_exprs]; exact hn⟩⟩

/-- **The regrouped box of the leaf is one of its expressions.** -/
theorem slBox_nD (r : Record) (d N : ℕ) :
    (slRetBox ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d) (r.slV d)
      (some (r.slCfine d)) (r.slRf₂ ops d)).2.node <
    (slRetBox ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d) (r.slV d)
      (some (r.slCfine d)) (r.slRf₂ ops d)).1.exprs.length :=
  slRetBox_node_lt ops scale _ _ _ _ _ _ _ _

theorem slBoxPs_snd_mem {r R : Record} {d N : ℕ} {x : ℕ × ℕ} (hx : x ∈ r.slBoxPs ops scale R d N) :
    x.2 ∈ (r.slNV ops scale d N).1 := by
  unfold slBoxPs at hx
  exact (List.of_mem_zip hx).2

/-- **The nodes of the fresh crossings lie on the program of the nodes of the block of the regrouped box.** -/
theorem slBoxPs_lt_NV {r : Record} (hI : RunInv K r) (d N : ℕ) (R : Record) :
    ∀ x ∈ r.slBoxPs ops scale R d N, x.2 < (slRetNV ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N
      (r.slStubs d) (r.slV d) (some (r.slCfine d)) (r.slRf₂ ops d)).2.length := by
  intro x hx
  have hq := slBoxPs_snd_mem ops scale hx
  obtain ⟨m₂, hm₂⟩ := slRf₂_prog_ex ops r d
  obtain ⟨⟨mb, hmb⟩, -⟩ := slRetBox_ext ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
    (r.slV d) (some (r.slCfine d)) (r.slRf₂ ops d)
  have hV : ∀ y ∈ r.slV d, y.2 = true → y.1 < (slRetBox ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N
      (r.slStubs d) (r.slV d) (some (r.slCfine d)) (r.slRf₂ ops d)).1.program.length := by
    intro y hy _
    have := Record.sl_tu₀_contour_lt hI d y (List.mem_of_mem_take hy)
    rw [hmb, hm₂]; simp only [List.length_append]; omega
  exact (slRegroupNodes_lt_ex _ _ hV).2 _ hq

/-- **The nodes of the fresh crossings are ports of the expressions of the record after the box.** -/
theorem slBoxPs_roots (test : Bool × RTree × WordProgram → Option ℕ) {r r' : Record} {d N : ℕ}
    (hop : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    ∀ x ∈ r.slBoxPs ops scale r' d N, ∃ p₀ ∈ (r.slBoxRec ops scale r' d N).exprs.flatMap ENode.portRoots,
      ProgReach (r.slBoxRec ops scale r' d N).program p₀ x.2 := by
  intro x hx
  have hq := slBoxPs_snd_mem ops scale hx
  have h3 : (r.slRf₃ ops scale d N) = slCloseItems (slRetI₀ (r.slTu₀ d) (r.slV d) (r.slNX d) (r.slRf₂ ops d))
      ((r.slNV ops scale d N).1.map fun q => (q, true))
      (slRotItems ops ((r.slNV ops scale d N).1.map fun q => (q, true))
        (slRetJ ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d) (r.slV d)
          (some (r.slCfine d)) (r.slRf₂ ops d))) := slRetire_eq ops scale _ _ _ _ _ _ _ _ _
  obtain ⟨e, he, hr⟩ := slCloseItems_ports_ex _ _ (slRotItems ops ((r.slNV ops scale d N).1.map fun q => (q, true))
    (slRetJ ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d) (r.slV d)
      (some (r.slCfine d)) (r.slRf₂ ops d))) (x.2, true) (List.mem_map_of_mem (f := fun q => (q, true)) hq) rfl
  rw [← h3] at he
  obtain ⟨-, ⟨n, hn⟩⟩ := slBoxRec_ext ops scale test hop hf hN
  refine ⟨x.2, List.mem_flatMap.mpr ⟨e, by rw [hn]; exact List.mem_append_left _ he, hr⟩, ProgReach.refl _⟩

/-! ## The nodes of the items read after the box -/

/-- **The items of the blocks of `W` lie on the program of the normal forms.** -/
theorem slBlock_nodes {r : Record} (hI : RunInv K r) (d : ℕ) :
    ∀ it ∈ r.slSegR d ++ r.slRho d ++ r.sbSide2b d false ++ r.sbSide2b d true ++ r.slNearJ d ++ r.slNearI d ++
      r.slFarL d ++ r.sbLeftItems d, it.node < (r.slProgram d).length := by
  have hprog := Record.sl_program_le hI d
  have hLL := Record.sl_sLL_le hI d
  obtain ⟨-, -, ⟨mI, hmI⟩, ⟨mL, hmL⟩⟩ := Record.sb_sLL_spec hI d
  have hsI : ∀ p, (r.sbParts d).sI.1 = some p → p < (r.slProgram d).length := fun p hp => by
    have := (Record.sb_sI_spec hI d).2.2 p hp
    have e := congrArg List.length hmI
    simp only [List.length_append] at e; omega
  have hsL : ∀ p, some p ∈ (r.sbParts d).sL.1 → p < (r.slProgram d).length := fun p hp => by
    have := (Record.sb_sL_spec hI d).2.2 p hp
    have e := congrArg List.length hmL
    simp only [List.length_append] at e; omega
  have htree : ∀ f ∈ r.sbJI d, ∀ it ∈ f.2.ritems, it.node < (r.slProgram d).length := fun f hf it hit => by
    have := (RTree.mem_ritems f.2 (Record.sb_JI_fine hI d f hf).1 it hit).2; omega
  have hside : ∀ c, ∀ it ∈ r.sbSide2b d c, it.node < (r.slProgram d).length := by
    intro c it hit
    unfold Record.sbSide2b at hit
    cases hp : (r.sbParts d).sI.1 with
    | none => rw [hp] at hit; simp at hit
    | some p =>
      rw [hp] at hit
      simp only [List.mem_singleton] at hit
      subst hit; exact hsI p hp
  intro it hit
  simp only [List.mem_append] at hit
  rcases hit with ((((((h | h) | h) | h) | h) | h) | h) | h
  · have := Record.sl_items_lt hI d it (by simp [h]); omega
  · have := Record.sl_items_lt hI d it (List.mem_append_right _ h); omega
  · exact hside false it h
  · exact hside true it h
  · rcases sbStretchNear_mem_ex _ _ _ it h with ⟨f, hf, h'⟩ | h'
    · exact htree f (List.mem_append_left _ hf) it h'
    · exact hsL _ h'
  · rcases sbStretchNear_mem_ex _ _ _ it h with ⟨f, hf, h'⟩ | h'
    · exact htree f (List.mem_append_right _ hf) it h'
    · exact hsL _ (List.mem_of_mem_drop h')
  · exact hsL _ (sbStretchFar_mem_ex _ _ _ it h)
  · unfold Record.sbLeftItems at h
    obtain ⟨f, hf, h'⟩ := List.mem_flatMap.mp h
    exact htree f (List.mem_filter.mp hf).1 it h'

/-- **The items that `W` and the box face read after the box lie on the program of the rotated content of `W`.** -/
theorem slBox_zn {r : Record} (hI : RunInv K r) (d : ℕ) :
    ∀ x ∈ (r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d, x.node < (r.slRf₂ ops d).1.program.length := by
  obtain ⟨m₂, hm₂⟩ := slRf₂_prog_ex ops r d
  have hB := slBlock_nodes hI d
  intro x hx
  have hsub : (r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d ⊆ (r.slSegR d ++ r.slRho d ++ r.sbSide2b d false ++
      r.sbSide2b d true ++ r.slNearJ d ++ r.slNearI d ++ r.slFarL d ++ r.sbLeftItems d).map (r.slRl d) := by
    intro y hy
    unfold slBoxSg slBoxM slBoxCr at hy
    cases hs : r.graph.slSide d <;>
      simp only [hs, Bool.false_eq_true, ↓reduceIte, List.map_append, List.mem_append] at hy ⊢ <;> tauto
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp (hsub hx)
  have := hB it hit
  rw [slRl, relabel_node, hm₂, List.length_append]; omega

/-! ## The letters before the block -/

/-- The side `c` of the crossing `2b` reads as many letters as the items of `I`. -/
theorem sbSide2b_letters {r : Record} (hI : RunInv K r) (d : ℕ) {ws : WordProgram}
    (hext : ∃ more, ws = (r.sbParts d).sI.2 ++ more) (c : Bool) :
    sbItemsLen ws (r.sbSide2b d c) = sbItemsLen ws (stretchItemsOf (r.sbParts d).I) := by
  unfold Record.sbSide2b
  cases hsI : (r.sbParts d).sI.1 with
  | none =>
    have hc : stretchContour (r.sbParts d).I = [] := pushAll_none_iff r.program _ hsI
    have := length_stretchItemsOf (r.sbParts d).I
    rw [hc] at this
    rw [List.length_eq_zero_iff.mp this]
  | some p =>
    simp only [sbItemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact Record.sI_word_letters hI hext hsI

/-- **For the leaf at `y` the items `S_h M' C_r` read the letters of `S_h ρ A` and of the contour of the closed tree of
the leaf after the block `V`.** -/
theorem slBox_i₀ {r : Record} (hI : RunInv K r) (d : ℕ)
    (hRL : r.graph.R (r.graph.L d) = r.graph.F d) (hFF : r.graph.F (r.graph.F d) = d)
    (hs : r.graph.slSide d = true) :
    sbItemsLen (r.slRf₂ ops d).1.program ((r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d) =
      slRetI₀ (r.slTu₀ d) (r.slV d) (r.slNX d) (r.slRf₂ ops d) := by
  obtain ⟨m₂, hm₂⟩ := slRf₂_prog_ex ops r d
  obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d
  have eA : r.slA d = stretchItemsOf (r.sbParts d).I := ((Record.sl_stretch_sides hRL hFF).2 hs).2
  have hB := slBlock_nodes hI d
  have hR0 := Record.sl_items_lt hI d
  -- the program of the normal forms extends the string of `I`
  have hextI : ∃ more, (r.slProgram d) = (r.sbParts d).sI.2 ++ more := by
    obtain ⟨-, -, ⟨mI, hmI⟩, -⟩ := Record.sb_sLL_spec hI d
    obtain ⟨a, ea⟩ := (Record.sl_norm_x hI d shadedKit₀ false).grow
    obtain ⟨b, eb⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
    exact ⟨mI ++ a ++ b, by
      show (r.slParts d).ny.2.1.1 = _
      rw [eb]; show (r.slParts d).nx.2.1.1 ++ b = _; rw [ea]
      show (r.sbParts d).sLL.2 ++ a ++ b = _; rw [hmI]; simp⟩
  -- the left-hand side
  have hL : sbItemsLen (r.slRf₂ ops d).1.program ((r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d) =
      sbItemsLen (r.slProgram d) (r.slSegR d) + sbItemsLen (r.slProgram d) (r.slRho d) + 2 * sbItemsLen (r.slProgram d) (stretchItemsOf (r.sbParts d).I) +
        sbItemsLen (r.slProgram d) (r.sbLeftItems d) := by
    have e1 : sbItemsLen (r.slRf₂ ops d).1.program ((r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d) =
        sbItemsLen (r.slRf₂ ops d).1.program (r.slSegR d ++ r.slRho d ++ r.sbSide2b d false ++ r.sbLeftItems d ++ r.sbSide2b d true) := by
      unfold slBoxSg slBoxM slBoxCr
      simp only [hs, ↓reduceIte, List.map_append, sbItemsLen_append_ex, sbItemsLen_relabel_ex]
      omega
    have hn : ∀ x ∈ r.slSegR d ++ r.slRho d ++ r.sbSide2b d false ++ r.sbLeftItems d ++ r.sbSide2b d true,
        x.node < (r.slProgram d).length := fun x hx => hB x (by simp only [List.mem_append] at hx ⊢; tauto)
    rw [e1, hm₂, sbItemsLen_append_prog _ hn]
    simp only [sbItemsLen_append_ex, sbSide2b_letters hI d hextI]
    omega
  -- the right-hand side
  have hX : r.slNX d = sbItemsLen (r.slProgram d) (r.slSegR d) + sbItemsLen (r.slProgram d) (r.slRho d) +
      sbItemsLen (r.slProgram d) (stretchItemsOf (r.sbParts d).I) := by
    unfold slNX
    rw [slLetters_flags]
    have hn : ∀ x ∈ r.slSegR d ++ r.slRho d ++ r.slA d, x.node < r.program.length := by
      intro x hx
      simp only [List.mem_append] at hx
      rcases hx with (h | h) | h
      · exact hR0 x (by simp [h])
      · exact hR0 x (List.mem_append_right _ h)
      · exact hR0 x (by simp [h])
    rw [← sbItemsLen_append_prog m₀ hn, ← hm₀]
    simp only [sbItemsLen_append_ex, eA]
  have hC : slLetters (r.slRf₂ ops d).1.program (r.slTu₀ d).contour - slLetters (r.slRf₂ ops d).1.program (r.slV d) =
      sbItemsLen (r.slProgram d) (r.sbLeftItems d) + sbItemsLen (r.slProgram d) (stretchItemsOf (r.sbParts d).I) := by
    have hcl := Record.sl_tu₀_contour_lt hI d
    have e0 : (r.slTu₀ d).contour = r.slV d ++ (r.slTu₀ d).contour.drop (r.slCntU d) :=
      (List.take_append_drop _ _).symm
    have hdrop : ∀ x ∈ (r.slTu₀ d).contour.drop (r.slCntU d), x.1 < (r.slProgram d).length :=
      fun x hx => hcl x (List.mem_of_mem_drop hx)
    rw [e0, slLetters_append_ex, Nat.add_sub_cancel_left, hm₂, slLetters_grow_ex _ _ _ hdrop]
    obtain ⟨-, hstr⟩ := sl_cfineString hI d
    have e2 : slLetters (r.slProgram d) ((r.slTu₀ d).contour.drop (r.slCntU d)) = slLetters (r.slProgram d) (r.slCfine d) := by
      unfold slLetters; rw [hstr, length_dualWord']
    rw [e2]
    unfold Record.slCfine
    rw [if_pos hs, slLetters_append_ex, slLetters_dualList]
    unfold slLetters
    rw [← sbItemsLen_stretchItemsOf, ← sbItemsLen_stretchItemsOf]
    rfl
  unfold slRetI₀
  rw [hL, hX, hC]
  omega

end Record

/-! ## At a record of the run in the final digon -/

section Run

open SymPlGH.TwoSorted SymPlGH.Paper.Section14OpenUnmarked

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The facts of the record after the box in the final digon that concern its program, its expressions and the
letters of `W`**: it extends the content of `W` after the retirement of the leaf, its words are listed and old, it is
typed, covered and backward; the rotated content and the regrouped box are nodes of their expressions, the fresh
crossings lie on the program of the block and are ports of its expressions, and the items read after the box lie on
the program of the rotated content and read the letters before the block. -/
theorem slBoxed_progFacts (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    {x : Input D} {r r' : Record} {d N : ℕ} (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    (r.slRf₃ ops scale d N).1.Extends (r.slBoxRec ops scale r' d N) ∧
      Cat.WordsListed (r.slBoxRec ops scale r' d N).program ∧ Cat.OldWords (r.slBoxRec ops scale r' d N).program ∧
      (r.slBoxRec ops scale r' d N).WellTyped K ∧ (r.slBoxRec ops scale r' d N).Covered Cat K ∧
      Backward (r.slBoxRec ops scale r' d N).program ∧
      (r.slRf₂ ops d).2.node < (r.slRf₂ ops d).1.exprs.length ∧
      (slRetBox ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d) (r.slV d)
        (some (r.slCfine d)) (r.slRf₂ ops d)).2.node <
        (slRetBox ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d) (r.slV d)
          (some (r.slCfine d)) (r.slRf₂ ops d)).1.exprs.length ∧
      (∀ x ∈ r.slBoxPs ops scale r' d N, x.2 < (slRetNV ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N
        (r.slStubs d) (r.slV d) (some (r.slCfine d)) (r.slRf₂ ops d)).2.length) ∧
      (∀ x ∈ (r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d, x.node < (r.slRf₂ ops d).1.program.length) ∧
      sbItemsLen (r.slRf₂ ops d).1.program ((r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d) =
        slRetI₀ (r.slTu₀ d) (r.slV d) (r.slNX d) (r.slRf₂ ops d) ∧
      (∀ x ∈ r.slBoxPs ops scale r' d N, ∃ p₀ ∈ (r.slBoxRec ops scale r' d N).exprs.flatMap ENode.portRoots,
        ProgReach (r.slBoxRec ops scale r' d N).program p₀ x.2) := by
  have hI := hH.1
  have hI' := hH'.1
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  have hWE := slWEnds_of_denotes hde hu hI hA
  obtain ⟨hRR, hFc⟩ := sb_RR_of_denotes (K := K) hde
  have hdc : d < r.graph.count := hA.1
  have hRL : r.graph.R (r.graph.L d) = r.graph.F d := by rw [← hWE.RF, (hRR _ (hFc d hdc)).2]
  have hFF : r.graph.F (r.graph.F d) = d := by
    show r.graph.L (r.graph.R (r.graph.F d)) = d
    rw [hWE.RF]; exact hA.2.1
  exact ⟨Record.slBoxRec_ext ops scale test hop hfin hN, hWL _, hOW _, hI'.typed, hcov', hI'.backward,
    Record.slRf₂_node_lt ops hI hWE, Record.slBox_nD ops scale r d N, Record.slBoxPs_lt_NV ops scale hI d N r',
    Record.slBox_zn ops hI d, Record.slBox_i₀ ops hI d hRL hFF hside,
    Record.slBoxPs_roots ops scale test hop hfin hN⟩

end Run

end SymPlGH.Paper.Section14Record
