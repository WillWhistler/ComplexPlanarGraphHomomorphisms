module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoveredOp
public import SymPlGH.Paper.Section14RecordRotSidesContraction
public import SymPlGH.Paper.Section14RecordRotSidesSteps
public import SymPlGH.Paper.Section14RecordRotSidesRun

/-!
# The shaded doubled leaf keeps the sides of the maps of the rotations (Lemma 14.9(b) with Lemma 14.22 on records)

Every step of the operation of the shaded doubled leaf grows the program and keeps the sides of the maps of the
rotations: the boxes of the closed trees, their regrouping, the cups, the juxtapositions and the closings write no
map of a rotation, and every rotation by items turns across nodes of the program (`slRotItems_rotSides`), the items
of the record and of the contours of the closed trees lying on the program (`Record.sl_items_lt`,
`Record.sl_tu₀_contour_lt`). So the record after the move has sides for the maps of its rotations
(`shadedLeafOpAt_rotSides`, `shadedLeaf_moveSpecRotSides`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- **A step of a node with its form that grows the program and keeps the sides of the maps of the rotations.** -/
def RfRotGrow (rf rf' : Record × BVForm) : Prop := rf.1.RotGrow rf'.1

theorem closeStep_rfRotGrow (i p : ℕ) (rf : Record × BVForm) : RfRotGrow rf (closeStep i p rf) :=
  Record.pushExprs_rotGrow _ _ (by simp)

theorem cupAtStep_rfRotGrow (k p : ℕ) (rf : Record × BVForm) : RfRotGrow rf (cupAtStep k p rf) :=
  Record.pushExprs_rotGrow _ _ (by simp [cupNodes])

theorem closeStep_rotGrow' (i p : ℕ) (s : Record) (f : BVForm) : s.RotGrow (closeStep i p (s, f)).1 :=
  closeStep_rfRotGrow i p (s, f)

theorem cupAtStep_rotGrow' (k p : ℕ) (s : Record) (f : BVForm) : s.RotGrow (cupAtStep k p (s, f)).1 :=
  cupAtStep_rfRotGrow k p (s, f)

/-- A record with an extended program. -/
theorem withProgram_rotGrow (r : Record) {ws : WordProgram} (h : ∃ more, ws = r.program ++ more) :
    r.RotGrow ({ r with program := ws } : Record) := by
  obtain ⟨m, rfl⟩ := h
  exact Record.RotGrow.plain rfl (new := []) (by simp) (by simp)

theorem slIdents_not_rotMap : ∀ (g : ℕ) (qs : List ℕ), ∀ e ∈ slIdents g qs, ∀ tR tL j k, e ≠ .rotMap tR tL j k
  | _, [], e, he => by simp [slIdents] at he
  | _, [_], e, he => by simp only [slIdents, List.mem_singleton] at he; subst he; simp
  | g, q :: q' :: qs, e, he => by
    simp only [slIdents, List.mem_cons, List.mem_append] at he
    rcases he with rfl | he | rfl | he
    · simp
    · exact slIdents_not_rotMap (g + 1) (q' :: qs) e he
    · simp
    · simp at he

theorem slRegroupNodes_lt : ∀ (ws : WordProgram) (cs : List (ℕ × Bool)), (∀ x ∈ cs, x.1 < ws.length) →
    (∀ q ∈ (slRegroupNodes ws cs).1, q < (slRegroupNodes ws cs).2.length) ∧
      ∃ more, (slRegroupNodes ws cs).2 = ws ++ more
  | ws, [], _ => ⟨by simp [slRegroupNodes], [], by simp [slRegroupNodes]⟩
  | ws, x :: xs, h => by
    obtain ⟨⟨m₀, hm₀⟩, hq⟩ := slNearNode_spec ws x.1 x.2 (h x List.mem_cons_self)
    obtain ⟨ih, m, hm⟩ := slRegroupNodes_lt (slNearNode ws x.1 x.2).2 xs fun y hy => by
      rw [hm₀, List.length_append]; have := h y (List.mem_cons_of_mem _ hy); omega
    refine ⟨fun q hq' => ?_, m₀ ++ m, by simp only [slRegroupNodes]; rw [hm, hm₀, List.append_assoc]⟩
    simp only [slRegroupNodes, List.mem_cons] at hq' ⊢
    rcases hq' with rfl | hq'
    · rw [hm, List.length_append]; omega
    · exact ih q hq'

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem slRotItems_rfRotGrow (hinv : ops.rotInv = true) (xs : List (ℕ × Bool)) (rf : Record × BVForm)
    (hxs : ∀ x ∈ xs, x.1 < rf.1.program.length) : RfRotGrow rf (slRotItems ops xs rf) := by
  refine ⟨?_, fun h => (slRotItems_rotSides ops hinv xs h hxs).1⟩
  have := (slRotItems_rotSides ops hinv xs (rf := rf)); exact progOK_slRotItems ops xs (ProgOK.self rf.1)

theorem slJuxtStep_rfRotGrow (f₂ : BVForm) (rf : Record × BVForm) : RfRotGrow rf (slJuxtStep ops f₂ rf) := by
  refine (withProgram_rotGrow rf.1 ⟨_, rfl⟩).trans (Record.pushExprs_rotGrow _ _ ?_)
  intro e he tR tL j k
  rcases List.mem_append.mp he with he | he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; simp
  · simp only [juxtNodes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp

theorem slBoxOf_rotGrow (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record) :
    r.RotGrow (slBoxOf ops scale s t N r).1 := by
  unfold slBoxOf
  split
  · exact Record.pushExprs_rotGrow _ _ (by simp)
  · exact (withProgram_rotGrow r ⟨_, rfl⟩).trans (Record.pushExprs_rotGrow _ _ (by simp))

theorem slRegroup_rfRotGrow (cs : List (ℕ × Bool)) (rf : Record × BVForm) : RfRotGrow rf (slRegroup cs rf) := by
  unfold slRegroup
  split
  · exact Record.RotGrow.refl _
  · refine (withProgram_rotGrow rf.1 (slRegroupNodes_grow _ _)).trans (Record.pushExprs_rotGrow _ _ ?_)
    intro e he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (he | he) | rfl | rfl
    · exact slIdents_not_rotMap _ _ e he
    · exact slIdents_not_rotMap _ _ e he
    · simp
    · simp

theorem slCupChain_rfRotGrow (ws₀ : WordProgram) :
    ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) (rf : Record × BVForm), RfRotGrow rf (slCupChain ws₀ cs rf)
  | [], _ => Record.RotGrow.refl _
  | (_, k, p, inv) :: rest, rf => by
    simp only [slCupChain]
    exact ((withProgram_rotGrow rf.1 (slNearNode_grow _ _ _)).trans (cupAtStep_rotGrow' _ _ _ rf.2)).trans
      (slCupChain_rfRotGrow ws₀ rest _)

theorem slCloseItems_rfRotGrow (i₀ : ℕ) : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm),
    RfRotGrow rf (slCloseItems i₀ l rf)
  | [], _ => Record.RotGrow.refl _
  | x :: xs, rf => by
    simp only [slCloseItems]
    exact ((withProgram_rotGrow rf.1 (slNearNode_grow _ _ _)).trans (closeStep_rotGrow' _ _ _ rf.2)).trans
      (slCloseItems_rfRotGrow i₀ xs _)

theorem slStubCloses_rfRotGrow : ∀ (cs : List (ℕ × ℕ × Bool)) (its : List RItem) (rf : Record × BVForm),
    rf.1.RotGrow (slStubCloses cs its rf).1
  | [], _, _ => Record.RotGrow.refl _
  | (key, p, inv) :: rest, its, rf => by
    simp only [slStubCloses]
    exact ((withProgram_rotGrow rf.1 (slNearNode_grow _ _ _)).trans (closeStep_rotGrow' _ _ _ rf.2)).trans
      (slStubCloses_rfRotGrow rest _ _)

/-- **The retirement of a closed tree keeps the sides of the maps of the rotations**, when the nodes of the block
`V` lie on the program. -/
theorem slRetire_rfRotGrow (hinv : ops.rotInv = true) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
    (rf : Record × BVForm) (hV : ∀ x ∈ V, x.1 < rf.1.program.length) :
    RfRotGrow rf (slRetire ops scale s t t₀ N stubs V nX cf rf) := by
  unfold slRetire
  dsimp only
  have g₁ := slBoxOf_rotGrow ops scale s t N rf.1
  have g₂ := slRegroup_rfRotGrow t₀.clearStubs.contour.reverse (slBoxOf ops scale s t N rf.1)
  have g₃ := slCupChain_rfRotGrow rf.1.program (slStubCups rf.1.program t₀ stubs)
    (slRegroup t₀.clearStubs.contour.reverse (slBoxOf ops scale s t N rf.1))
  set rbc := slCupChain rf.1.program (slStubCups rf.1.program t₀ stubs)
    (slRegroup t₀.clearStubs.contour.reverse (slBoxOf ops scale s t N rf.1))
  have g₃' : RfRotGrow rbc (slRegroupOut V cf rbc) := by
    cases cf
    · exact Record.RotGrow.refl _
    · exact slRegroup_rfRotGrow _ _
  set rbo := slRegroupOut V cf rbc
  have g₁₃ : rf.1.RotGrow rbo.1 := ((g₁.trans g₂).trans g₃).trans g₃'
  obtain ⟨hlt, hgrow⟩ := slRegroupNodes_lt rbo.1.program V fun x hx =>
    lt_of_lt_of_le (hV x hx) g₁₃.length_le
  have g₄ := withProgram_rotGrow rbo.1 hgrow
  have g₅ := slJuxtStep_rfRotGrow ops rbo.2 (({ rbo.1 with program := (slRegroupNodes rbo.1.program V).2 } : Record),
    rf.2)
  set rj := slJuxtStep ops rbo.2 (({ rbo.1 with program := (slRegroupNodes rbo.1.program V).2 } : Record), rf.2)
  have g₆ := slRotItems_rfRotGrow ops hinv ((slRegroupNodes rbo.1.program V).1.map fun q => (q, true)) rj
    fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact lt_of_lt_of_le (hlt q hq) g₅.length_le
  have g₇ := slCloseItems_rfRotGrow (nX + (slLetters rf.1.program t₀.contour - slLetters rf.1.program V))
    ((slRegroupNodes rbo.1.program V).1.map fun q => (q, true))
    (slRotItems ops ((slRegroupNodes rbo.1.program V).1.map fun q => (q, true)) rj)
  exact ((((g₁₃.trans g₄).trans g₅).trans g₆).trans g₇)

end Steps

/-- Two records with the same program and the same expressions have the same sides of rotations. -/
theorem Record.RotSides.of_eq {r s : Record} (hp : r.program = s.program) (he : r.exprs = s.exprs)
    (h : s.RotSides) : r.RotSides := by
  intro i tR tL j k hi
  rw [he] at hi
  obtain ⟨h₁, h₂⟩ := h i tR tL j k hi
  refine ⟨?_, ?_⟩
  · unfold Record.RotSide at h₁ ⊢; rw [hp, he]; exact h₁
  · unfold Record.RotSide at h₂ ⊢; rw [hp, he]; exact h₂

section Op

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The shaded doubled leaf read at `d` keeps the sides of the maps of the rotations** (Lemma 14.9(b) with Lemma
14.22 on records), at a record of the run. -/
theorem shadedLeafOpAt_rotSides (hinv : ops.rotInv = true) {test : Bool × RTree × WordProgram → Option ℕ}
    {scale : ℕ → ℕ} {r : Record} (hI : RunInv K r) (h : r.RotSides) (d : ℕ) {r' : Record}
    (hop : shadedLeafOpAt ops test scale r d = some r') : r'.RotSides := by
  have hlen := Record.sl_program_le hI d
  have hit := Record.sl_items_lt hI d
  have hY : ∀ it ∈ r.slY₀ d, it.node < r.program.length := fun it h => hit it (by simp [h])
  have hA : ∀ it ∈ r.slA d, it.node < r.program.length := fun it h => hit it (by simp [h])
  have hR : ∀ it ∈ r.slSegR d, it.node < r.program.length := fun it h => hit it (by simp [h])
  set rf₀ : Record × BVForm := (({ r with program := r.slProgram d } : Record),
    r.slFormOf ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).2.2)) with hrf₀
  have g₀ : r.RotGrow rf₀.1 := withProgram_rotGrow r (Record.slProgram_extends hI d)
  have g₁ := slRotItems_rfRotGrow ops hinv ((r.slY₀ d).map r.slItemFlag) rf₀
    (sl_flags_lt hY (hlen.trans le_rfl))
  set rf₁ := slRotItems ops ((r.slY₀ d).map r.slItemFlag) rf₀
  have g₂ := slRotItems_rfRotGrow ops hinv ((r.slA d).map r.slItemFlag) rf₁
    (sl_flags_lt hA (hlen.trans g₁.length_le))
  set rf₂ := slRotItems ops ((r.slA d).map r.slItemFlag) rf₁
  have G₂ : rf₀.1.RotGrow rf₂.1 := g₁.trans g₂
  have g₃ : ∀ N, rf₀.1.RotGrow (r.slRf₃ ops scale d N).1 := fun N => by
    have hV : ∀ x ∈ r.slV d, x.1 < (r.slRf₂ ops d).1.program.length := fun x hx =>
      lt_of_lt_of_le (Record.sl_tu₀_contour_lt hI d x (List.mem_of_mem_take hx)) G₂.length_le
    unfold Record.slRf₃
    exact G₂.trans (slRetire_rfRotGrow ops hinv scale _ _ _ N _ _ _ _ (r.slRf₂ ops d) hV)
  cases hf : r.graph.slFinal d
  · obtain ⟨N, -, hp, he, -, -⟩ := shadedLeafOpAt_nonfinal ops test scale hop hf
    have g₄ : r.RotGrow (r.slRf₄ ops scale d N).1 := by
      unfold Record.slRf₄
      exact (g₀.trans (g₃ N)).trans (slRotItems_rfRotGrow ops hinv ((r.slSegR d).map r.slItemFlag) _
        (sl_flags_lt hR (g₀.trans (g₃ N)).length_le))
    have g₅ : r.RotGrow (r.slCl ops scale d N).1 := by
      unfold Record.slCl
      exact g₄.trans (slStubCloses_rfRotGrow _ _ _)
    exact Record.RotSides.of_eq hp he (g₅.2 h)
  · obtain ⟨N, N', -, -, hp, he⟩ := shadedLeafOpAt_final ops test scale hop hf
    have hV₂ : ∀ x ∈ (r.slTh₀ d).contour, x.1 < (r.slRf₃ ops scale d N).1.program.length := fun x hx =>
      lt_of_lt_of_le (Record.sl_th₀_contour_lt hI d hf x hx) (g₃ N).length_le
    exact Record.RotSides.of_eq hp he
      (((g₀.trans (g₃ N)).trans (slRetire_rfRotGrow ops hinv scale _ _ _ N' _ _ 0 none _ hV₂)).2 h)

end Op

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The shaded doubled leaf keeps the sides of the maps of the rotations** (Lemma 14.9(b) with Lemma 14.22 on
records). -/
theorem shadedLeaf_moveSpecRotSides (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) :
    MoveSpecRotSides D K Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale) :=
  fun _ _ _ hH _ hs _ hop => shadedLeafOpAt_rotSides ops hinv hH.1 hs _ hop

end Move

end SymPlGH.Paper.Section14Record
