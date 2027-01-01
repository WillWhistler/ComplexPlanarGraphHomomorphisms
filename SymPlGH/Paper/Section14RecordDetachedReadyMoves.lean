module

public import SymPlGH.Paper.Section14RecordDetachedFitsNaming
public import SymPlGH.Paper.Section14RecordMovesProgramGrow
public import SymPlGH.Paper.Section14RecordMoveDetachedSmallShaded
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDetached
public import SymPlGH.Paper.Section14RecordMoveWLPDetached
public import SymPlGH.Paper.Section14RecordAssemblyFinalDetached
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafHubFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxFacts
public import SymPlGH.Paper.Section14CompositeSourcesMoveLeaf
public import SymPlGH.Paper.Section14RecordAssembly
public import SymPlGH.Paper.Section14RecordProgramOpsGuard
public import SymPlGH.Paper.Section14RecordTableLedgerRun
public import SymPlGH.Paper.Section14RecordKitDetachedReadsMain
public import SymPlGH.Paper.Section14RecordDetachedReversedForm

/-!
# The detached trees of the records of the run fit the decoder (Lemma 14.22, proof of Lemma 14.23)

`Record.DetReady X r`: every node `detached t w` of the expressions of `r` has a closed tree that fits its strings at
the side of the bank wire `w` (`ctreeFits`, on the program of `r`), with readout depths at most the length of the
program. It holds for a record without detached trees; a move that grows the program keeps it for the old nodes
(`Record.DetReady.of_progExt`). The contraction, the shaded bigon, the unshaded bigon and the unshaded doubled leaf
write no detached tree; the shaded doubled leaf writes the boxes of the closed trees of the leaf and, in the final
digon, of the hub, on the wires that the box test returns (`detP_shadedLeafOpAt`), and these trees fit their strings
at the side of these wires when the test returns only the bank wires of the side of a fitting tree with bounded
readout depths (`sl_moveSpecKeeps_detReady`).

A property kept by the entrance and the moves holds at every record of the run (`runMoves_keeps`,
`Section14Pieces.keeps_records`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit

/-! ## A property kept along the run -/

section Specs

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **A move keeps a property of records**: at a record of the run with the property, where the configuration of the
move applies, the record that the move produces has it. -/
def MoveSpecKeeps (Q : Record → Prop) (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d → Q r →
    ∀ r', op r d = some r' → Q r'

theorem moveSpecKeeps_shapedOp (Q : Record → Prop) (kind : MoveKind) (op : Record → ℕ → Option Record)
    (h : MoveSpecKeeps D K Kt letters decs PM Q kind op) :
    MoveSpecKeeps D K Kt letters decs PM Q kind (shapedOp op) := by
  intro x r d hr ha hs r' h'
  rw [hr.shapedOp op d] at h'
  exact h x r d hr ha hs r' h'

end Specs

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Pd : PlusData} {Cat : PlusCatalogue Pd}

/-- **The moves keep a property along the run**: from a record of the run with the property, every record written and
the last record have it. -/
theorem runMoves_keeps (Q : Record → Prop) {select : Record → Option (ℕ × ℕ)}
    {ops : MoveKind → Record → ℕ → Option Record}
    (hsel : SelectSpec D K Kt letters decs PM select)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hTg : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind))
    (hc : MovesClose D K Kt letters decs PM ops)
    (hmr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecKeeps D K Kt letters decs PM Q kind (ops kind)) (x : Input D) :
    ∀ (f k : ℕ) (r : Record), RunStateCoverN D K Kt letters decs PM Cat x k r → Q r →
      (∀ r' ∈ (runMoves select ops f r).1, Q r') ∧
      ∀ r', (runMoves select ops f r).2 = some r' → Q r' := by
  intro f
  induction f with
  | zero =>
      intro k r _ hds
      refine ⟨by simp [runMoves], fun r' h => ?_⟩
      simp only [runMoves, Option.some.injEq] at h
      exact h ▸ hds
  | succ f ih =>
      intro k r hs hds
      rcases hselr : select r with _ | ⟨c, d⟩
      · simp only [runMoves, hselr]
        refine ⟨by simp, fun r' h => ?_⟩
        simp only [Option.some.injEq] at h
        exact h ▸ hds
      · obtain ⟨kind, hcode, ha⟩ := hsel.1 r c d hselr
        have hkind : MoveKind.ofCode c = kind := by rw [← hcode, MoveKind.ofCode_code]
        rcases hop : ops kind r d with _ | r'
        · simp only [runMoves, hselr, hkind, hop]
          exact ⟨by simp, by simp⟩
        · have hs' := hs.step (hm kind) (hmp kind) (hTg kind) hc (hmr kind) ha hop
          have hds' := hd kind x r d hs.1.1 ha hds r' hop
          obtain ⟨i1, i2⟩ := ih (k + 1) r' hs' hds'
          simp only [runMoves, hselr, hkind, hop]
          refine ⟨fun r'' hr'' => ?_, i2⟩
          rcases List.mem_cons.1 hr'' with rfl | hr''
          · exact hds'
          · exact i1 r'' hr''

end Run

namespace Section14Pieces

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} (S : Section14Pieces D)

/-- **A property of the entrance kept by every move holds at every record of the run.** -/
theorem keeps_records (Q : Record → Prop) (hE : ∀ x, Q (S.entrance x))
    (hM : ∀ kind, MoveSpecKeeps D S.K S.Kt S.letters S.decs S.PM Q kind (S.ops kind)) (x : Input D) :
    ∀ r ∈ (S.run x).records, Q r := by
  have h := runMoves_keeps Q (selectMove_spec D S.K S.Kt S.letters S.decs S.PM) S.moves S.movesPlus S.movesTgtShape
    S.close S.movesRotSides hM x (edges D x / 2) 0 (S.entrance x) (S.runState_entrance x) (hE x)
  intro r hr
  simp only [Section14Pieces.run, recordRun] at hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact hE x
  · exact h.1 r hr

end Section14Pieces

/-! ## The boxes of the detached trees written by the shaded doubled leaf -/

/-- **The expressions of `r` extend those of `r₀`**, by nodes `detached t N` with `p t N`. -/
def DetP (p : RTree → ℕ → Prop) (r₀ r : Record) : Prop :=
  ∃ es : List ENode, r.exprs = r₀.exprs ++ es ∧ ∀ t N, ENode.detached t N ∈ es → p t N

namespace DetP

variable {p : RTree → ℕ → Prop} {r₀ r : Record}

theorem self (r₀ : Record) : DetP p r₀ r₀ := ⟨[], by simp, by simp⟩

theorem prog (h : DetP p r₀ r) (ws : WordProgram) : DetP p r₀ { r with program := ws } := h

theorem push (h : DetP p r₀ r) {es : List ENode} (hes : ∀ t N, ENode.detached t N ∈ es → p t N) :
    DetP p r₀ (r.pushExprs es) := by
  obtain ⟨fs, hf, hfT⟩ := h
  refine ⟨fs ++ es, by rw [slPushExprs_exprs, hf, List.append_assoc], fun t N hm => ?_⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact hfT t N hm
  · exact hes t N hm

end DetP

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {p : RTree → ℕ → Prop} {r₀ : Record}

theorem detP_slRotItem (ops : KitFormOps K Kt letters bank Gen) (x : ℕ × Bool) {rf : Record × BVForm}
    (h : DetP p r₀ rf.1) : DetP p r₀ (slRotItem ops x rf).1 := by
  unfold slRotItem
  refine (h.prog _).push fun t N hm => ?_
  simp only [rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm | hm | hm
  · exact absurd hm.symm (slRotSideNode_ne ops _ _ _ _ t N)
  · exact absurd hm.symm (slRotSideNode_ne ops _ _ _ _ t N)
  all_goals cases hm

theorem detP_slRotItems (ops : KitFormOps K Kt letters bank Gen) : ∀ (l : List (ℕ × Bool)) {rf : Record × BVForm},
    DetP p r₀ rf.1 → DetP p r₀ (slRotItems ops l rf).1
  | [], _, h => h
  | x :: xs, _, h => detP_slRotItems ops xs (detP_slRotItem ops x h)

theorem detP_slJuxtStep (ops : KitFormOps K Kt letters bank Gen) (f₂ : BVForm) {rf : Record × BVForm}
    (h : DetP p r₀ rf.1) : DetP p r₀ (slJuxtStep ops f₂ rf).1 := by
  refine (h.prog _).push fun t N hm => ?_
  simp only [juxtNodes, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm | hm | hm <;> cases hm

theorem detP_slBoxStep (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) {t₁ : RTree} (N : ℕ)
    {r : Record} (h : DetP p r₀ r) (ht : p t₁ N) : DetP p r₀ (slBoxStep ops scale s t₁ N r).1 := by
  refine (h.prog _).push fun t N' hm => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm | hm
  · cases hm
  · cases hm; exact ht
  · cases hm
  · cases hm

theorem detP_slBoxOf (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) {t₁ : RTree} (N : ℕ)
    {r : Record} (h : DetP p r₀ r) (ht : p t₁ N) : DetP p r₀ (slBoxOf ops scale s t₁ N r).1 := by
  unfold slBoxOf
  split
  · refine h.push fun t N' hm => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm <;> cases hm
  · exact detP_slBoxStep ops scale s N h ht

theorem detP_closeStep (k q : ℕ) {rf : Record × BVForm} (h : DetP p r₀ rf.1) : DetP p r₀ (closeStep k q rf).1 := by
  refine h.push fun t N hm => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm <;> cases hm

theorem detP_cupAtStep (k q : ℕ) {rf : Record × BVForm} (h : DetP p r₀ rf.1) : DetP p r₀ (cupAtStep k q rf).1 := by
  refine h.push fun t N hm => ?_
  simp only [cupNodes, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm <;> cases hm

theorem detP_slCupChain (ws : WordProgram) : ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) {rf : Record × BVForm},
    DetP p r₀ rf.1 → DetP p r₀ (slCupChain ws cs rf).1
  | [], _, h => h
  | (_, k, q, inv) :: rest, rf, h => by
    simp only [slCupChain]
    exact detP_slCupChain ws rest (detP_cupAtStep _ _ (h.prog _))

theorem detP_slStubCloses : ∀ (cs : List (ℕ × ℕ × Bool)) (its : List RItem) {rf : Record × BVForm},
    DetP p r₀ rf.1 → DetP p r₀ (slStubCloses cs its rf).1
  | [], _, _, h => h
  | (key, q, inv) :: rest, its, rf, h => by
    simp only [slStubCloses]
    exact detP_slStubCloses rest _ (detP_closeStep _ _ (h.prog _))

theorem detP_slCloseItems (i₀ : ℕ) : ∀ (l : List (ℕ × Bool)) {rf : Record × BVForm},
    DetP p r₀ rf.1 → DetP p r₀ (slCloseItems i₀ l rf).1
  | [], _, h => h
  | x :: xs, rf, h => by
    simp only [slCloseItems]
    exact detP_slCloseItems i₀ xs (detP_closeStep _ _ (h.prog _))

theorem detP_slRegroup (cs : List (ℕ × Bool)) {rf : Record × BVForm} (h : DetP p r₀ rf.1) :
    DetP p r₀ (slRegroup cs rf).1 := by
  unfold slRegroup
  split
  · exact h
  · refine (h.prog _).push fun t N hm => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with (hm | hm) | hm | hm
    · exact absurd hm (detached_not_mem_slIdents t N _ _)
    · exact absurd hm (detached_not_mem_slIdents t N _ _)
    · cases hm
    · cases hm

theorem detP_slRegroupOut (V : List (ℕ × Bool)) :
    ∀ (cf : Option (List (ℕ × Bool))) {rf : Record × BVForm}, DetP p r₀ rf.1 → DetP p r₀ (slRegroupOut V cf rf).1
  | none, _, h => h
  | some _, _, h => detP_slRegroup _ h

theorem detP_slRetire (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) {t t₀ : RTree} (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
    {rf : Record × BVForm} (h : DetP p r₀ rf.1)
    (ht : p t N) : DetP p r₀ (slRetire ops scale s t t₀ N stubs V nX cf rf).1 := by
  unfold slRetire
  dsimp only
  exact detP_slCloseItems _ _ (detP_slRotItems ops _ (detP_slJuxtStep ops _ (rf := (_, rf.2))
    (DetP.prog (detP_slRegroupOut V cf (detP_slCupChain _ _ (detP_slRegroup _
      (detP_slBoxOf ops scale s N h ht)))) _)))

/-- **The boxes written by the shaded doubled leaf**: the move extends the expressions by nodes whose detached trees
are the closed tree of the leaf, on a wire that the test returns at the side of the leaf, or, in the final digon, the
closed tree of the hub, on a wire that the test returns at the other side. -/
theorem detP_shadedLeafOpAt (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale : ℕ → ℕ) {r r' : Record} {d : ℕ} (h : shadedLeafOpAt ops test scale r d = some r') :
    DetP (fun t N => (t = r.slLeafTree d ∧ test (r.graph.slSide d, t, r.slProgram d) = some N) ∨
      (r.graph.slFinal d = true ∧ t = r.slHubTree d ∧ test (!r.graph.slSide d, t, r.slProgram d) = some N)) r r' := by
  have h₀ : DetP (fun t N => (t = r.slLeafTree d ∧ test (r.graph.slSide d, t, r.slProgram d) = some N) ∨
      (r.graph.slFinal d = true ∧ t = r.slHubTree d ∧ test (!r.graph.slSide d, t, r.slProgram d) = some N)) r
      ({ r with program := r.slProgram d } : Record) := (DetP.self r).prog _
  unfold shadedLeafOpAt at h
  dsimp only at h
  split at h
  · cases h
  · rename_i N hN
    split at h
    · rename_i hfin
      split at h
      · cases h
      · rename_i N' hN'
        cases h
        unfold DetP
        dsimp only
        exact detP_slRetire ops scale _ _ _ _ _ _
          (detP_slRetire ops scale _ _ _ _ _ _ (detP_slRotItems ops _ (detP_slRotItems ops _ h₀))
            (Or.inl ⟨rfl, hN⟩)) (Or.inr ⟨hfin, rfl, hN'⟩)
    · cases h
      unfold DetP
      dsimp only
      exact detP_slStubCloses _ _ (detP_slRotItems ops _
        (detP_slRetire ops scale _ _ _ _ _ _ (detP_slRotItems ops _ (detP_slRotItems ops _ h₀)) (Or.inl ⟨rfl, hN⟩)))

/-- **The shaded doubled leaf grows the program from the program of the normal forms.** -/
theorem shadedLeafOpAt_program (ops : KitFormOps K Kt letters bank Gen)
    (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q) (hdet : ∀ t ws w, (K.detached t ws w).src = [K.wire w])
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r r' : Record} {d : ℕ}
    (h : shadedLeafOpAt ops test scale r d = some r') : ∃ more, r'.program = r.slProgram d ++ more := by
  set rf₀ : Record × BVForm := (({ r with program := r.slProgram d } : Record),
    r.slFormOf ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).2.2))
  unfold shadedLeafOpAt at h
  simp only at h
  split at h
  · cases h
  by_cases hfin : r.graph.slFinal d = true
  · rw [if_pos hfin] at h
    split at h
    · cases h
    rw [Option.some.injEq] at h
    subst h
    exact ((((Section14Composite.pGrow_slRotItems (K := K) ops hrot _ rf₀).trans
      (Section14Composite.pGrow_slRotItems ops hrot _ _)).trans
        ((Section14Composite.pGrow_slRetire ops hrot hdet scale _ _ _ _ _ _ _ _ _).trans
          (Section14Composite.pGrow_slRetire ops hrot hdet scale _ _ _ _ _ _ _ _ _))).ext.program)
  · rw [if_neg hfin, Option.some.injEq] at h
    subst h
    exact (((((Section14Composite.pGrow_slRotItems (K := K) ops hrot _ rf₀).trans
      (Section14Composite.pGrow_slRotItems ops hrot _ _)).trans
        ((Section14Composite.pGrow_slRetire ops hrot hdet scale _ _ _ _ _ _ _ _ _).trans
          (Section14Composite.pGrow_slRotItems ops hrot _ _))).trans
            (Section14Composite.pGrow_slStubCloses _ _ _)).ext.program)

end Steps

/-! ## The detached trees fit the decoder -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The detached trees of a record fit the decoder**: the closed tree of every node `detached t w` fits its strings
at the side of the bank wire `w`, on the program of the record, and its readout depths are at most the length of the
program. -/
def Record.DetReady (r : Record) : Prop :=
  ∀ e ∈ r.exprs, ∀ (t : RTree) (w : ℕ), e = .detached t w →
    ctreeFits (routeBlocks X) ((plusCatalogue X (routeBlocks X) (routeBanks X)).side (w, false))
        (t.toCTree r.program nm0) ∧
      ∀ y ∈ t.readoutLeaves, y.2.2.2 ≤ r.program.length

variable {X}

/-- A record without detached trees has them fitting. -/
theorem Record.DetReady.of_none {r : Record} (h : ∀ e ∈ r.exprs, e.isDet = false) : Record.DetReady X r := by
  intro e he t w hE
  have := h e he
  rw [hE] at this
  cases this

/-- **A move that grows the program keeps the detached trees fitting**, when its new detached trees fit on the new
program. -/
theorem Record.DetReady.of_progExt {K : RecordKit} {r r' : Record} (hI : RunInv K r) (hP : r.ProgExt r')
    (hr : Record.DetReady X r)
    (hnew : ∀ e ∈ r'.exprs, ∀ (t : RTree) (w : ℕ), e = .detached t w → e ∈ r.exprs ∨
      (ctreeFits (routeBlocks X) ((plusCatalogue X (routeBlocks X) (routeBanks X)).side (w, false))
          (t.toCTree r'.program nm0) ∧ ∀ y ∈ t.readoutLeaves, y.2.2.2 ≤ r'.program.length)) :
    Record.DetReady X r' := by
  intro e he t w hE
  rcases hnew e he t w hE with hold | hn
  · obtain ⟨hf, hd⟩ := hr e hold t w hE
    obtain ⟨more, hm⟩ := hP
    have hb : t.NodesBelow r.program.length := by
      have := hI.exprsBelow e hold
      rw [hE] at this
      exact this
    refine ⟨?_, fun y hy => ?_⟩
    · rw [hm]
      exact ctreeFits_toCTree_append _ _ t r.program more hI.backward hb hf
    · have := hd y hy
      rw [hm, List.length_append]
      omega
  · exact hn

/-- A move that grows the program and writes no detached tree keeps the detached trees fitting. -/
theorem Record.DetReady.of_noNew {K : RecordKit} {r r' : Record} (hI : RunInv K r) (hP : r.ProgExt r')
    (hN : r.NoNewDetached r') (hr : Record.DetReady X r) : Record.DetReady X r' :=
  hr.of_progExt hI hP fun e he t w hE => .inl (hN e he (by rw [hE]; rfl))

section Moves

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (Dd : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The contraction keeps the detached trees fitting.** -/
theorem m2_moveSpecKeeps_detReady {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {Kf : RecordKit} {Ktf : OpenKit}
    {lettersf : List ℕ} (ops : KitFormOps Kf Ktf lettersf bank Gen) :
    MoveSpecKeeps Dd K Kt letters decs PM (Record.DetReady X) .contraction (m2Op ops) := by
  intro x r d hH _ hr r' hop
  exact hr.of_noNew hH.1 (progExt_m2Op ops hop) (noNewDetached_m2Op ops r d r' hop)

/-- **The shaded bigon keeps the detached trees fitting.** -/
theorem sbF_moveSpecKeeps_detReady {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {Kf : RecordKit} {Ktf : OpenKit}
    {lettersf : List ℕ} (ops : KitFormOps Kf Ktf lettersf bank Gen) :
    MoveSpecKeeps Dd K Kt letters decs PM (Record.DetReady X) .shadedBigon (fun r₀ d => some (r₀.sbF d ops)) := by
  intro x r d hH _ hr r' hop
  simp only [Option.some.injEq] at hop
  subst hop
  obtain ⟨m, hm, -⟩ := Record.sbF_program r d ops
  exact hr.of_noNew hH.1 (Record.ProgExt.trans (Record.sb_extends hH.1 d).program ⟨m, hm⟩)
    (Record.noNewDetached_sbF r d ops)

/-- **The unshaded bigon keeps the detached trees fitting.** -/
theorem ub_moveSpecKeeps_detReady {Kf : RecordKit} {Ktf : OpenKit} {lettersf : List ℕ}
    (ops : KitFormOps Kf Ktf lettersf (fun s b => Kf.bank s (Kf.wire b)) (fun v => Kf.gen v.src v.tgt v.f)) :
    MoveSpecKeeps Dd K Kt letters decs PM (Record.DetReady X) .unshadedBigon
      (ubOp (Record.wbClearRec ops)
        (fun r₀ i => let v := Record.vacRec ops r₀ i
          (Record.visitRec ops v i).mergeCloseRoot ops i (v.hasQ i)) normRec) := by
  intro x r d hH _ hr r' hop
  refine hr.of_noNew hH.1 (progExt_ubOp ops hop) ?_
  have hvis : ∀ (r₁ : Record) (i : ℕ), r₁.NoNewDetached (Record.visitRec ops r₁ i) := by
    intro r₁ i
    unfold Record.visitRec
    split
    · exact WBVisitKeys.noNewDetached_visitRecord r₁ _ ops
    · exact Record.NoNewDetached.refl r₁
  exact ubOp_noNewDetached (noNewDetached_wbClearRec ops)
    (fun r₀ i => ((Record.noNewDetached_vacRec ops r₀ i).trans (hvis _ i)).trans (noNewDetached_mergeCloseRoot ops _ i _))
    r d r' hop

/-- **The unshaded doubled leaf keeps the detached trees fitting**, for an emitted vector that writes no detached
tree. -/
theorem wlp_moveSpecKeeps_detReady {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {Kf : RecordKit} {Ktf : OpenKit}
    {lettersf : List ℕ} (ops : KitFormOps Kf Ktf lettersf bank Gen) {lk : LeafEmission} (hlk : lk.NoDetached) :
    MoveSpecKeeps Dd K Kt letters decs PM (Record.DetReady X) .unshadedLeaf (wlpOp ops lk normRec) := by
  intro x r d hH _ hr r' hop
  exact hr.of_noNew hH.1 (progExt_wlpOp ops hop) (wlpOp_noNewDetached ops hlk noNewDetached_normRec r d r' hop)

end Moves

section Leaf

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (Dd : FramedProductData P R)
  (K : RecordKit) (PM : SymPlGH.Decision.Even.PlaneMaps (kit (routeBlocks X)).dim ℂ)

/-- **The shaded doubled leaf keeps the detached trees fitting** (Lemma 14.22, proof of Lemma 14.23), for a kit whose
open laws hold, whose maps of the rotations and of the detached trees go from their wires, and a box test that returns
on a fitting tree only bank wires of its side, and only when the readout depths of the tree are at most the length of
the program. -/
theorem sl_moveSpecKeeps_detReady {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (laws : KitLaws (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs)
    (ops : KitFormOps K (kit (routeBlocks X)) (routeBlocks X).letters bank Gen)
    (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q) (hdet : ∀ t ws w, (K.detached t ws w).src = [K.wire w])
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)
    (htest : ∀ (s : Bool) (t : RTree) (ws : WordProgram) (N : ℕ), test (s, t, ws) = some N →
      ctreeFits (routeBlocks X) s (t.toCTree ws nm0) →
      (plusCatalogue X (routeBlocks X) (routeBanks X)).side (N, false) = s ∧
        ∀ y ∈ t.readoutLeaves, y.2.2.2 ≤ ws.length) :
    MoveSpecKeeps Dd K (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs PM (Record.DetReady X)
      .shadedLeaf (shadedLeafOp ops test scale) := by
  intro x r d hH hA hr r' hop
  have hI := hH.1
  have hH' := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH'
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨ha', -, -, hside'⟩ := sl_applies_slDart hde hu hA
  have hop' : shadedLeafOpAt ops test scale r (r.graph.slDart d) = some r' := hop
  set d' := r.graph.slDart d with hd'
  have hB : Backward (r.slProgram d') := (Record.sl_norm_y hI d' shadedKit₀ false).backward
  obtain ⟨more, hmore⟩ := shadedLeafOpAt_program ops hrot hdet test scale hop'
  have hPx : r.ProgExt r' := by
    obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d'
    exact ⟨m₀ ++ more, by rw [hmore, hm₀, List.append_assoc]⟩
  -- a new tree ready for its box at the side `s`, on the program of the normal forms
  have hready : ∀ (s : Bool) (t : RTree) (w : ℕ) (nm' : Naming),
      SLTreeOK (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs s t (r.slProgram d') nm' →
      test (s, t, r.slProgram d') = some w →
      ctreeFits (routeBlocks X) ((plusCatalogue X (routeBlocks X) (routeBanks X)).side (w, false))
          (t.toCTree r'.program nm0) ∧ ∀ y ∈ t.readoutLeaves, y.2.2.2 ≤ r'.program.length := by
    intro s t w nm' hok hw
    have hfit := ctreeFits_of_ok (routeBlocks X) s (routeBlocks X).letters t (r.slProgram d') nm' hok.wf hok.decs
      hok.leaves
    obtain ⟨hs, hdep⟩ := htest s t _ w hw hfit
    rw [hs, hmore]
    refine ⟨ctreeFits_toCTree_append _ _ t _ more hB hok.below hfit, fun y hy => ?_⟩
    have := hdep y hy
    rw [List.length_append]
    omega
  obtain ⟨es, hex, hT⟩ := detP_shadedLeafOpAt ops test scale hop'
  refine hr.of_progExt hI hPx fun e he t w hE => ?_
  rw [hex] at he
  rcases List.mem_append.mp he with he | he
  · exact .inl he
  · subst hE
    refine .inr ?_
    rcases hT t w he with ⟨rfl, hw⟩ | ⟨hfin, rfl, hw⟩
    · have hcase : r.graph.slFinal d' = false ∨ r.graph.slSide d' = true := by
        cases hf : r.graph.slFinal d'
        · exact .inl rfl
        · exact .inr (hside' hf)
      obtain ⟨nm', hok⟩ := sl_leaf_ok_of_holds laws hH ha' hcase
      exact hready _ _ w nm' hok hw
    · have hs := hside' hfin
      obtain ⟨nm', hok⟩ := sl_hub_ok_of_holds laws hH ha' hs hfin
      rw [hs] at hw
      exact hready false _ w nm' hok hw

end Leaf

/-! ## The test of Lemma 14.22 on fitting trees -/

/-- **The test of Lemma 14.22 returns a bank wire of the side.** -/
theorem detachedTest_side {s : Bool} {t : RTree} {ws : WordProgram} {N : ℕ} (hN : detachedTest X (s, t, ws) = some N) :
    (plusCatalogue X (routeBlocks X) (routeBanks X)).side (N, false) = s := by
  obtain ⟨ω, hω, rfl⟩ := detachedTest_bank hN
  exact side_bankBlock X s hω

end Route

end SymPlGH.Paper.Section14Record
