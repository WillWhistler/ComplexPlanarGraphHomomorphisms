module

public import SymPlGH.Paper.Section14RecordMoveDetachedSmallWB
public import SymPlGH.Paper.Section14RecordRotSidesStageWBVac
public import SymPlGH.Paper.Section14RecordRotSidesStageWBMerge
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRootClose
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitOp
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvChain
public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesEntries
public import SymPlGH.Paper.Section14RecordRotSidesStageWBClearSteps
public import SymPlGH.Paper.Section14RecordMoveClearVertexCounts
public import SymPlGH.Paper.Section14RecordMoveWBBareMain
public import SymPlGH.Paper.Section14CompositeSourcesWLP
public import SymPlGH.Paper.Section14RecordMoveM2InvProgram
public import SymPlGH.Paper.Section14RecordMoveSizeNorm
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvTrees
public import SymPlGH.Paper.Section14RecordMoveWLPDeadLeaf
public import SymPlGH.Paper.Section14RecordMoveWLPResidual
public import SymPlGH.Paper.Section14RecordMoveWLPAssembly
public import SymPlGH.Paper.Section14RecordMoveShadedFormsCount
public import SymPlGH.Paper.Section14RecordMoveShadedExtends
public import SymPlGH.Paper.Section14RecordMoveM2Op

/-!
# The moves grow the program (Section 14.10)

`Record.ProgExt r r'`: the program of `r'` is that of `r` with nodes appended. The contraction (`m2Op`), the
shaded bigon with its forms (`sbF`, at a record of the run), the unshaded bigon from its clearing, vacuum step, host
visit and merge, and the unshaded doubled leaf grow the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The program grows**: the program of `r'` is that of `r` with nodes appended. -/
def Record.ProgExt (r r' : Record) : Prop := ∃ more, r'.program = r.program ++ more

namespace Record.ProgExt

theorem refl (r : Record) : r.ProgExt r := ⟨[], by simp⟩

theorem trans {r r' r'' : Record} (h : r.ProgExt r') (h' : r'.ProgExt r'') : r.ProgExt r'' := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨m', hm'⟩ := h'
  exact ⟨m ++ m', by rw [hm', hm, List.append_assoc]⟩

theorem of_eq {r r' : Record} (h : r'.program = r.program) : r.ProgExt r' := ⟨[], by simp [h]⟩

theorem length_le {r r' : Record} (h : r.ProgExt r') : r.program.length ≤ r'.program.length := by
  obtain ⟨m, hm⟩ := h
  rw [hm, List.length_append]; omega

end Record.ProgExt

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem progExt_rotFace (r : Record) (fi p k : ℕ) : r.ProgExt (r.rotFace ops fi p k) :=
  Record.ProgExt.of_eq (Record.program_rotFace r ops fi p k)

theorem progExt_pushWord (r : Record) (n : WordNode ℕ ℕ) : r.ProgExt (r.pushWord n) :=
  (Record.pushWord_rotGrow r n).1

theorem progExt_rotItemFace (r : Record) (fi : ℕ) (it : Item) : r.ProgExt (r.rotItemFace ops fi it) := by
  cases it with
  | node p b =>
    cases b
    · exact (progExt_pushWord r _).trans (progExt_rotFace ops _ _ _ _)
    · exact progExt_rotFace ops r _ _ _
  | wire a => exact (progExt_pushWord r _).trans (progExt_rotFace ops _ _ _ _)

theorem progExt_rotItems (fi : ℕ) (its : List Item) (r : Record) : r.ProgExt (Record.rotItems ops fi its r) :=
  Record.rotItems_program ops fi its r

theorem progExt_cupsAt (P fi : ℕ) (ps : List ℕ) (r : Record) : r.ProgExt (Record.cupsAt P fi ps r) :=
  (Record.cupsAt_rotGrow P fi ps r).1

/-! ## The contraction -/

theorem progExt_m2RotStage (r : Record) (d : ℕ) : r.ProgExt (m2RotStage ops r d) := by
  unfold m2RotStage
  split
  · obtain ⟨m, hm⟩ := Section14Composite.pushAll_extends r.program
      ((r.m2RotItems d).reverse.map fun x => (x.1, !x.2))
    refine Record.ProgExt.trans (r' := ({ r with program := (r.m2RotDual d).2 } : Record)) ⟨m, hm⟩ ?_
    exact progExt_rotFace ops _ _ _ _
  · exact Record.ProgExt.refl r

theorem progExt_m2CloseStage (dead : Bool) (top pos y : ℕ) (r : Record) :
    r.ProgExt (m2CloseStage dead top pos y r) := by
  unfold m2CloseStage
  split
  · exact ⟨[.dual y], rfl⟩
  · exact Record.ProgExt.refl r

/-- **The contraction grows the program.** -/
theorem progExt_m2Op {r r' : Record} {d : ℕ} (h : m2Op ops r d = some r') : r.ProgExt r' := by
  unfold m2Op at h
  obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ((progExt_m2RotStage ops r d).trans (m2Core_program h₂)).trans (progExt_m2CloseStage _ _ _ _ _)

/-! ## The vacuum step -/

theorem progExt_vacRotStep (r₀ : Record) (Y : List RItem) (rf : Record × BVForm) :
    rf.1.ProgExt (vacRotStep ops r₀ Y rf).1 := by
  by_cases hY0 : Y = []
  · subst hY0; exact ⟨[], by simp [vacRotStep]⟩
  · rw [vacRotStep_eq ops r₀ hY0 rf]
    exact ⟨_, by rw [Record.pushExprs_program]; rfl⟩

theorem progExt_vacBeyondStep (r₀ : Record) (N pA fj : ℕ) (fm : BVForm) (Y₁ Y₂ : List RItem) (r : Record) :
    r.ProgExt (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r) := by
  unfold vacBeyondStep
  dsimp only
  refine Record.ProgExt.trans ?_ (Record.ProgExt.of_eq (by rw [vacSetForm_program, vacSetContent_program]))
  exact ((progExt_vacRotStep ops r₀ Y₁ (r, fm)).trans (vacJuxtStep_rotGrow ops N pA _).1).trans
    (progExt_vacRotStep ops r₀ Y₂ _)

theorem progExt_vacFull (r : Record) (i : ℕ) : r.ProgExt (r.vacFull ops i) := by
  unfold Record.vacFull
  dsimp only
  split
  · exact Record.ProgExt.refl r
  · split
    · exact Record.ProgExt.refl r
    · have g₁ : ∀ M, r.ProgExt (r.vacTrees i M) := fun M => ⟨_, vacTrees_program r i M⟩
      split
      · exact (g₁ _).trans (vacDiskStep_rotGrow ops _ _ _ _ _).1
      · exact ((g₁ _).trans (vacDiskStep_rotGrow ops _ _ _ _ _).1).trans (progExt_vacBeyondStep ops _ _ _ _ _ _ _ _)

/-! ## The merge -/

theorem progExt_rotBy (r : Record) (fi : ℕ) (l : List (ℕ × Bool)) : r.ProgExt (r.rotBy ops fi l) := by
  unfold Record.rotBy
  split
  · rename_i p ws h
    obtain ⟨m, hm⟩ := Section14Composite.pushAll_extends r.program (Record.dualPairs l)
    rw [h] at hm
    exact Record.ProgExt.trans (r' := ({ r with program := ws } : Record)) ⟨m, hm⟩ (progExt_rotFace ops _ _ _ _)
  · exact Record.ProgExt.refl r

theorem progExt_mgJuxt (r : Record) (fB fD : ℕ) : r.ProgExt (r.mgJuxt ops fB fD) := by
  unfold Record.mgJuxt
  split
  · exact ⟨_, by simp [Record.pushExprs_program]; rfl⟩
  · exact Record.ProgExt.refl r

theorem progExt_mgContent (r : Record) (i : ℕ) (vis : Bool) : r.ProgExt (r.mgContent i vis ops) := by
  unfold Record.mgContent
  dsimp only
  refine Record.ProgExt.trans ?_ (progExt_rotBy ops _ _ _)
  split
  · exact (((progExt_rotBy ops r _ _).trans (progExt_rotBy ops _ _ _)).trans (progExt_mgJuxt ops _ _ _)).trans
      (Record.mgClose_rotGrow _ _ _ _ _).1
  · exact ((progExt_rotBy ops r _ _).trans (progExt_rotBy ops _ _ _)).trans (progExt_mgJuxt ops _ _ _)

theorem progExt_mergeOp (r : Record) (i : ℕ) (vis : Bool) : r.ProgExt (r.mergeOp i vis ops) :=
  (progExt_mgContent ops r i vis).trans (Record.ProgExt.of_eq rfl)

theorem progExt_mergeCloseRoot (r : Record) (i : ℕ) (vis : Bool) : r.ProgExt (r.mergeCloseRoot ops i vis) := by
  unfold Record.mergeCloseRoot
  split
  · split
    · exact (progExt_mergeOp ops r i vis).trans (Record.rootCloseOp_rotGrow _ _ _ _ _).1
    · exact progExt_mergeOp ops r i vis
  · exact progExt_mergeOp ops r i vis

/-! ## The host visit -/

theorem progExt_contentStep (r : Record) (V : WBVisitKeys) (fi : ℕ) (s : Record) :
    s.ProgExt (V.contentStep (K := K) r ops fi s) := by
  unfold WBVisitKeys.contentStep
  dsimp only
  split
  · exact ((progExt_rotItems ops fi _ s).trans (progExt_cupsAt V.PQ fi _ _)).trans (progExt_rotItemFace ops _ fi _)
  · exact (progExt_rotItems ops fi _ s).trans (progExt_cupsAt V.PQ fi _ _)

theorem progExt_contentSteps (r : Record) (V : WBVisitKeys) :
    ∀ (l : List ℕ) (s : Record), s.ProgExt (l.foldl (fun s fi => V.contentStep (K := K) r ops fi s) s)
  | [], s => Record.ProgExt.refl s
  | fi :: l, s => (progExt_contentStep ops r V fi s).trans (progExt_contentSteps r V l _)

theorem progExt_visitRecord (r : Record) (V : WBVisitKeys) : r.ProgExt (V.visitRecord r ops) :=
  (Record.ProgExt.of_eq rfl).trans (progExt_contentSteps ops r V _ _)

end Steps

/-! ## The clearing of a vertex and the clearing of the unshaded bigon -/

theorem pushNode_progGrow (ws : WordProgram) (acc : Option ℕ) (p : ℕ) (inv : Bool) :
    ∃ more, (pushNode ws acc p inv).2 = ws ++ more := by
  rcases acc with _ | P <;> cases inv
  · exact ⟨[], by simp [pushNode]⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

mutual
/-- **The bare chains of a tree grow the program.** -/
theorem RTree.bare_progExt : ∀ (t : RTree) (acc : Option ℕ) (s : BState), ∃ more, (t.bare acc s).2.1 = s.1 ++ more
  | .equality .nil, none, s => ⟨[], by simp [RTree.bare]⟩
  | .equality .nil, some P, s => ⟨[], by simp [RTree.bare]⟩
  | .equality (.cons t rest), acc, s => by
    rw [RTree.bare_equality_cons]; exact RForest.bare_progExt (.cons t rest) acc s
  | .crossing _ p inv c, acc, s => by
    rw [RTree.bare_crossing]
    obtain ⟨m₁, h₁⟩ := pushNode_progGrow s.1 acc p inv
    obtain ⟨m₂, h₂⟩ := RTree.bare_progExt c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2)
    exact ⟨m₁ ++ m₂, by rw [h₂]; show (pushNode s.1 acc p inv).2 ++ m₂ = _; rw [h₁, List.append_assoc]⟩
  | .readout _ _ _ _, none, s => ⟨[], by simp [RTree.bare]⟩
  | .readout _ k z _, some P, s => ⟨absorbNodes s.1 P z false, rfl⟩
  | .corner _, none, s => ⟨[], by simp [RTree.bare]⟩
  | .corner _, some P, s => ⟨[], by simp [RTree.bare]⟩

/-- The bare chains of a forest grow the program. -/
theorem RForest.bare_progExt : ∀ (cs : RForest) (acc : Option ℕ) (s : BState),
    ∃ more, (cs.bare acc s).2.1 = s.1 ++ more
  | .nil, _, s => ⟨[], by simp [RForest.bare]⟩
  | .cons t rest, acc, s => by
    rw [RForest.bare_cons]
    obtain ⟨m₁, h₁⟩ := RTree.bare_progExt t acc s
    obtain ⟨m₂, h₂⟩ := RForest.bare_progExt rest acc (t.bare acc s).2
    exact ⟨m₁ ++ m₂, by rw [h₂, h₁, List.append_assoc]⟩
end

/-- **The clearing of a vertex grows the program.** -/
theorem progExt_clearVertex (r : Record) (x : ℕ) : r.ProgExt (r.clearVertex x) := by
  cases hd : r.clearData x with
  | none =>
    have e : r.clearVertex x = r := by unfold Record.clearVertex; rw [hd]
    rw [e]; exact Record.ProgExt.refl r
  | some v =>
    obtain ⟨ρ, ch, gp, ws⟩ := v
    obtain ⟨hi, -, -, hws⟩ := Record.clearData_some hd
    have hp : (r.clearVertex x).program = ws := by unfold Record.clearVertex; rw [hd]
    rw [Record.ProgExt, hp, hws]
    exact RTree.bare_progExt _ _ _

section ClearOps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

theorem progExt_wrapFix (s : Record) (fm : BVForm) (n p : ℕ) : s.ProgExt (s.wrapFix ops fm n p) :=
  ⟨[], by simp [Record.wrapFix]⟩

theorem progExt_wrapPassRec (r : Record) (k fi : ℕ) : r.ProgExt (r.wrapPassRec k fi ops) := by
  unfold Record.wrapPassRec
  have g₁ : r.ProgExt (r.wrapMid k fi) :=
    Record.ProgExt.trans (Record.relistPlain_rotGrow r fi (r.wrapJ fi)).1 (Record.passRec_rotGrow _ k).1
  exact (g₁.trans (Record.pushWords_rotGrow _ _).1).trans (progExt_wrapFix ops _ _ _ _)

theorem progExt_passAuto (r : Record) (k i : ℕ) : r.ProgExt (r.passAuto ops k i) := by
  unfold Record.passAuto
  split
  · exact (Record.passRec_rotGrow r k).1
  · exact progExt_wrapPassRec ops r k _

theorem progExt_relistAuto (r : Record) (fi j : ℕ) : r.ProgExt (r.relistAuto ops fi j) := by
  unfold Record.relistAuto
  split
  · exact Record.ProgExt.of_eq rfl
  · unfold Record.relistFix
    exact (Record.ProgExt.trans (Record.relistPlain_rotGrow r fi j).1 (Record.pushWords_rotGrow _ _).1).trans
      (progExt_wrapFix ops _ _ _ _)

theorem progExt_wbPassFirst (s : Record) (k i : ℕ) : s.ProgExt (s.wbPassFirst ops k i) := by
  unfold Record.wbPassFirst
  split
  · exact Record.ProgExt.refl s
  · exact progExt_passAuto ops s k i

theorem progExt_wbPassLast (s : Record) (k i : ℕ) : s.ProgExt (s.wbPassLast ops k i) := by
  unfold Record.wbPassLast
  split
  · split
    · exact Record.ProgExt.refl s
    · exact progExt_relistAuto ops s _ _
  · exact progExt_passAuto ops s k i

/-- **The clearing of the unshaded bigon grows the program.** -/
theorem progExt_wbClearRec (r : Record) (i : ℕ) : r.ProgExt (Record.wbClearRec ops r i) := by
  unfold Record.wbClearRec
  exact ((((progExt_clearVertex r i).trans (progExt_clearVertex _ _)).trans (progExt_wbPassFirst ops _ _ _)).trans
    (progExt_wbPassLast ops _ _ _)).trans (Record.flipStem_rotGrow _ _).1

end ClearOps

section Stages

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

theorem progExt_vacRec (r : Record) (i : ℕ) : r.ProgExt (Record.vacRec ops r i) := progExt_vacFull ops r i

theorem progExt_visitRec (r : Record) (i : ℕ) : r.ProgExt (Record.visitRec ops r i) := by
  unfold Record.visitRec
  split
  · exact progExt_visitRecord ops r _
  · exact Record.ProgExt.refl r

/-- **The unshaded bigon grows the program**: its clearing, vacuum step, host visit, merge and normal form do. -/
theorem progExt_ubOp {r r' : Record} {d : ℕ}
    (h : ubOp (Record.wbClearRec ops)
      (fun r₀ i => let v := Record.vacRec ops r₀ i
        (Record.visitRec ops v i).mergeCloseRoot ops i (v.hasQ i)) normRec r d = some r') : r.ProgExt r' := by
  simp only [ubOp, Option.some.injEq] at h
  subst h
  exact ((((progExt_wbClearRec ops r _).trans (progExt_vacRec ops _ _)).trans (progExt_visitRec ops _ _)).trans
    (progExt_mergeCloseRoot ops _ _ _)).trans (normRec_program_ext _)

end Stages

/-! ## The shaded bigon and the unshaded doubled leaf -/

section Others

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The shaded bigon with its forms grows the program**, at a record of the run. -/
theorem progExt_sbF {r : Record} (hI : RunInv K r) (d : ℕ) : r.ProgExt (r.sbF d ops) := by
  obtain ⟨m, hm, -⟩ := Record.sbF_program r d ops
  exact Record.ProgExt.trans (Record.sb_extends hI d).program ⟨m, hm⟩

theorem progExt_wlpStep {lk : LeafEmission} {r r' : Record} {d : ℕ} (h : wlpStep ops lk r d = some r') :
    r.ProgExt r' := by
  obtain ⟨-, -, -, -, -, -, -, hp, -⟩ := wlpStep_parts h
  exact hp

theorem progExt_wlpClear (r : Record) (d : ℕ) : r.ProgExt (wlpClear r d) :=
  progExt_clearVertex r _

/-- **The unshaded doubled leaf grows the program.** -/
theorem progExt_wlpOp {lk : LeafEmission} {r r' : Record} {d : ℕ} (h : wlpOp ops lk normRec r d = some r') :
    r.ProgExt r' := by
  unfold wlpOp at h
  split at h
  · obtain ⟨r₄, h₄, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold wlpResidualOp at h₄
    cases hs : wlpStep ops lk ((wlpClear r d).wlpSub d) d with
    | none => rw [hs] at h₄; exact absurd h₄ (by simp)
    | some r₂ =>
      rw [hs, Option.map_some, Option.bind_some] at h₄
      have hsub : (wlpClear r d).ProgExt ((wlpClear r d).wlpSub d) := Record.ProgExt.of_eq rfl
      have hdead : r₂.ProgExt (wlpDead ((wlpClear r d).wlpSub d) d r₂) :=
        Record.ProgExt.of_eq (wlpDead_fields (r := (wlpClear r d).wlpSub d) (d := d) (r' := r₂)).2.2.1
      exact (((((progExt_wlpClear r d).trans hsub).trans (progExt_wlpStep ops hs)).trans hdead).trans
        (Record.ProgExt.trans (normRec_program_ext _) (progExt_m2Op ops h₄))).trans (normRec_program_ext _)
  · cases hs : wlpStep ops lk (wlpClear r d) d with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some r₂ =>
      rw [hs, Option.map_some, Option.map_some, Option.some.injEq] at h
      subst h
      have hdead : r₂.ProgExt (wlpDead (wlpClear r d) d r₂) :=
        Record.ProgExt.of_eq (wlpDead_fields (r := wlpClear r d) (d := d) (r' := r₂)).2.2.1
      exact (((progExt_wlpClear r d).trans (progExt_wlpStep ops hs)).trans hdead).trans (normRec_program_ext _)

end Others

end SymPlGH.Paper.Section14Record
