module

public import SymPlGH.Paper.Section14RecordDetachedReadyMoves
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafReadouts
public import SymPlGH.Paper.Section14CompositeRegroupGuard

/-!
# The readout leaves of the detached trees stay split along the run (Section 14.10, Lemma 14.40; Lemma 14.43)

`Record.DetSplit r`: the readout leaves of the tree of every node `detached t w` of the expressions of `r` are split
over the program of `r` (`RTree.ReadoutsSplit`: their nodes on the program, with the shape of their absorbed crossings).
It holds for a record without detached trees, and a move that grows the program and writes no detached tree keeps it
(`Record.DetSplit.of_noNew`): the contraction, the shaded bigon, the unshaded bigon and the unshaded doubled leaf. The
shaded doubled leaf writes the closed trees of the leaf and of the hub in normal form, whose readout leaves are split
when those of the trees of the record are (`Record.slLeafTree_readoutsSplit`, `Record.slHubTree_readoutsSplit`); the
invariant of the run carries the split readout leaves of the trees (`RunStateCoverN`), and a property kept along the
run, given them, holds at every record (`runMoves_keepsR`, `Section14Pieces.keeps_recordsR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-! ## The invariant -/

/-- **The readout leaves of the detached trees of a record are split** over its program. -/
def Record.DetSplit (r : Record) : Prop :=
  ∀ e ∈ r.exprs, ∀ (t : RTree) (w : ℕ), e = .detached t w → t.ReadoutsSplit r.program

theorem Record.DetSplit.detachedShapes {r : Record} (h : Record.DetSplit r) : Record.DetachedShapes r :=
  fun e he t w hE o ho => (h e he t w hE o ho).2

/-- **A move that grows the program and writes no detached tree keeps the readout leaves of the detached trees
split.** -/
theorem Record.DetSplit.of_noNew {r r' : Record} (hP : r.ProgExt r') (hN : r.NoNewDetached r')
    (hr : Record.DetSplit r) : Record.DetSplit r' := by
  intro e he t w hE
  obtain ⟨more, hm⟩ := hP
  have hold := hN e he (by rw [hE]; rfl)
  rw [hm]
  exact RTree.readoutsSplit_append more (hr e hold t w hE)

/-! ## A property kept along the run, given the split readout leaves of the trees -/

section Specs

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **A move keeps a property of records, given the split readout leaves of the trees**: at a record of the run with
the property and with split readout leaves, where the configuration of the move applies, the record that the move
produces has the property. -/
def MoveSpecKeepsR (Q : Record → Prop) (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d → r.ReadoutsSplit → Q r →
    ∀ r', op r d = some r' → Q r'

theorem moveSpecKeepsR_shapedOp (Q : Record → Prop) (kind : MoveKind) (op : Record → ℕ → Option Record)
    (h : MoveSpecKeepsR D K Kt letters decs PM Q kind op) :
    MoveSpecKeepsR D K Kt letters decs PM Q kind (shapedOp op) := by
  intro x r d hr ha hR hs r' h'
  rw [hr.shapedOp op d] at h'
  exact h x r d hr ha hR hs r' h'

theorem moveSpecKeepsR_of_keeps (Q : Record → Prop) (kind : MoveKind) (op : Record → ℕ → Option Record)
    (h : MoveSpecKeeps D K Kt letters decs PM Q kind op) : MoveSpecKeepsR D K Kt letters decs PM Q kind op :=
  fun x r d hr ha _ hs r' h' => h x r d hr ha hs r' h'

end Specs

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Pd : PlusData} {Cat : PlusCatalogue Pd}

/-- **The moves keep a property along the run, given the split readout leaves of the trees**: from a record of the
run with the property, every record written and the last record have it. -/
theorem runMoves_keepsR (Q : Record → Prop) {select : Record → Option (ℕ × ℕ)}
    {ops : MoveKind → Record → ℕ → Option Record}
    (hsel : SelectSpec D K Kt letters decs PM select)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hTg : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind))
    (hc : MovesClose D K Kt letters decs PM ops)
    (hmr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecKeepsR D K Kt letters decs PM Q kind (ops kind)) (x : Input D) :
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
          have hds' := hd kind x r d hs.1.1 ha hs.2.2.1 hds r' hop
          obtain ⟨i1, i2⟩ := ih (k + 1) r' hs' hds'
          simp only [runMoves, hselr, hkind, hop]
          refine ⟨fun r'' hr'' => ?_, i2⟩
          rcases List.mem_cons.1 hr'' with rfl | hr''
          · exact hds'
          · exact i1 r'' hr''

end Run

/-- **A property of the entrance kept by every move, given the split readout leaves of the trees, holds at every
record of the run.** -/
theorem Section14Pieces.keeps_recordsR {n : ℕ} {P : Presentation n n} {R : ResiduePalette P}
    {D : FramedProductData P R} (S : Section14Pieces D) (Q : Record → Prop) (hE : ∀ x, Q (S.entrance x))
    (hM : ∀ kind, MoveSpecKeepsR D S.K S.Kt S.letters S.decs S.PM Q kind (S.ops kind)) (x : Input D) :
    ∀ r ∈ (S.run x).records, Q r := by
  have h := runMoves_keepsR Q (selectMove_spec D S.K S.Kt S.letters S.decs S.PM) S.moves S.movesPlus
    S.movesTgtShape S.close S.movesRotSides hM x (edges D x / 2) 0 (S.entrance x) (S.runState_entrance x) (hE x)
  intro r hr
  simp only [Section14Pieces.run, recordRun] at hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact hE x
  · exact h.1 r hr

/-! ## The moves -/

section Moves

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (Dd : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The contraction keeps the readout leaves of the detached trees split.** -/
theorem m2_moveSpecKeeps_detSplit {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {Kf : RecordKit} {Ktf : OpenKit}
    {lettersf : List ℕ} (ops : KitFormOps Kf Ktf lettersf bank Gen) :
    MoveSpecKeeps Dd K Kt letters decs PM Record.DetSplit .contraction (m2Op ops) := by
  intro x r d _ _ hr r' hop
  exact hr.of_noNew (progExt_m2Op ops hop) (noNewDetached_m2Op ops r d r' hop)

/-- **The shaded bigon keeps the readout leaves of the detached trees split.** -/
theorem sbF_moveSpecKeeps_detSplit {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {Kf : RecordKit} {Ktf : OpenKit}
    {lettersf : List ℕ} (ops : KitFormOps Kf Ktf lettersf bank Gen) :
    MoveSpecKeeps Dd K Kt letters decs PM Record.DetSplit .shadedBigon (fun r₀ d => some (r₀.sbF d ops)) := by
  intro x r d hH _ hr r' hop
  simp only [Option.some.injEq] at hop
  subst hop
  obtain ⟨m, hm, -⟩ := Record.sbF_program r d ops
  exact hr.of_noNew (Record.ProgExt.trans (Record.sb_extends hH.1 d).program ⟨m, hm⟩)
    (Record.noNewDetached_sbF r d ops)

/-- **The unshaded bigon keeps the readout leaves of the detached trees split.** -/
theorem ub_moveSpecKeeps_detSplit {Kf : RecordKit} {Ktf : OpenKit} {lettersf : List ℕ}
    (ops : KitFormOps Kf Ktf lettersf (fun s b => Kf.bank s (Kf.wire b)) (fun v => Kf.gen v.src v.tgt v.f)) :
    MoveSpecKeeps Dd K Kt letters decs PM Record.DetSplit .unshadedBigon
      (ubOp (Record.wbClearRec ops)
        (fun r₀ i => let v := Record.vacRec ops r₀ i
          (Record.visitRec ops v i).mergeCloseRoot ops i (v.hasQ i)) normRec) := by
  intro x r d _ _ hr r' hop
  refine hr.of_noNew (progExt_ubOp ops hop) ?_
  have hvis : ∀ (r₁ : Record) (i : ℕ), r₁.NoNewDetached (Record.visitRec ops r₁ i) := by
    intro r₁ i
    unfold Record.visitRec
    split
    · exact WBVisitKeys.noNewDetached_visitRecord r₁ _ ops
    · exact Record.NoNewDetached.refl r₁
  exact ubOp_noNewDetached (noNewDetached_wbClearRec ops)
    (fun r₀ i => ((Record.noNewDetached_vacRec ops r₀ i).trans (hvis _ i)).trans (noNewDetached_mergeCloseRoot ops _ i _))
    r d r' hop

/-- **The unshaded doubled leaf keeps the readout leaves of the detached trees split**, for an emitted vector that
writes no detached tree. -/
theorem wlp_moveSpecKeeps_detSplit {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {Kf : RecordKit} {Ktf : OpenKit}
    {lettersf : List ℕ} (ops : KitFormOps Kf Ktf lettersf bank Gen) {lk : LeafEmission} (hlk : lk.NoDetached) :
    MoveSpecKeeps Dd K Kt letters decs PM Record.DetSplit .unshadedLeaf (wlpOp ops lk normRec) := by
  intro x r d _ _ hr r' hop
  exact hr.of_noNew (progExt_wlpOp ops hop) (wlpOp_noNewDetached ops hlk noNewDetached_normRec r d r' hop)

/-- **The shaded doubled leaf keeps the readout leaves of the detached trees split**, at a record whose trees have
split readout leaves: the trees it writes are the closed trees of the leaf and of the hub in normal form. -/
theorem sl_moveSpecKeepsR_detSplit {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen)
    (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q) (hdet : ∀ t ws w, (K.detached t ws w).src = [K.wire w])
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) :
    MoveSpecKeepsR Dd K Kt letters decs PM Record.DetSplit .shadedLeaf (shadedLeafOp ops test scale) := by
  intro x r d hH _ hR hr r' hop
  have hI := hH.1
  have hop' : shadedLeafOpAt ops test scale r (r.graph.slDart d) = some r' := hop
  obtain ⟨more, hmore⟩ := shadedLeafOpAt_program ops hrot hdet test scale hop'
  obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI (r.graph.slDart d)
  obtain ⟨es, hex, hes⟩ := detP_shadedLeafOpAt ops test scale hop'
  intro e he t w hE
  rw [hex] at he
  rcases List.mem_append.mp he with he | he
  · rw [hmore, hm₀, List.append_assoc]
    exact RTree.readoutsSplit_append _ (hr e he t w hE)
  · subst hE
    rcases hes t w he with ⟨rfl, -⟩ | ⟨-, rfl, -⟩
    · exact Record.slLeafTree_readoutsSplit hI hR (r.graph.slDart d) ⟨more, hmore⟩
    · exact Record.slHubTree_readoutsSplit hI hR (r.graph.slDart d) ⟨more, hmore⟩

end Moves

end SymPlGH.Paper.Section14Composite
