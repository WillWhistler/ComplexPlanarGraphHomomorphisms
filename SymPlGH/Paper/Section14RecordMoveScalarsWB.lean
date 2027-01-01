module

public import SymPlGH.Paper.Section14RecordMoveScalarsClear
public import SymPlGH.Paper.Section14RecordMoveWBAssembly
public import SymPlGH.Paper.Section14RecordMoveWBClearRec
public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentRecord
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitOp
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRootClose
public import SymPlGH.Paper.Section14RecordNormRec

/-!
# The fixed scalars written by the unshaded bigon (proof of Lemma 14.23)

The stages of the unshaded bigon grow the expressions below a bound of the fixed scalars of the operations of the kit
on forms: the clearing (`Record.wbClearRec`: the clearings of the two vertices, which write cups, and the passes of
the deleted corners, which write cups, a rotation node and the four nodes of a rotation, `wbClearRec_grow`), the
vacuum step (`Record.vacRec`: the emitted vector, the rotations and the juxtaposition with the base vector,
`vacRec_grow`), the host visit (`Record.visitRec`: rotations and cups, `visitRec_grow`) and the merge with the dead
root closed (`Record.mergeCloseRoot`: rotations, the juxtaposition and closings, `mergeCloseRoot_grow`); the normal
form of the trees keeps the expressions. So the unshaded bigon writes no new fixed scalar beyond such a bound
(`ubOp_scalars`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem ScalarsBelow.take {m : ℕ} {l : List ENode} (h : ScalarsBelow m l) (k : ℕ) : ScalarsBelow m (l.take k) :=
  fun e he => h e (List.mem_of_mem_take he)

theorem ExprsGrow.pushExpr {m : ℕ} (r : Record) {e : ENode} (h : ∀ c a, e = .scalar c a → c < m) :
    ExprsGrow m r (r.pushExpr e) :=
  ExprsGrow.pushExprs r (l := [e]) (scalarsBelow_cons.2 ⟨h, scalarsBelow_nil m⟩)

theorem foldl_grow {α : Type} {m : ℕ} (f : Record → α → Record) (hf : ∀ s a, ExprsGrow m s (f s a)) :
    ∀ (l : List α) (s : Record), ExprsGrow m s (l.foldl f s)
  | [], s => ExprsGrow.refl m s
  | a :: l, s => (hf s a).trans (foldl_grow f hf l _)

/-! ## The clearing -/

section Clear

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) {m : ℕ}

theorem passRec_grow (r : Record) (k : ℕ) : ExprsGrow m r (r.passRec k) := by
  unfold Record.passRec
  dsimp only
  split
  · exact ExprsGrow.refl m r
  · refine ⟨_, List.append_assoc _ _ _, scalarsBelow_append.2 ⟨?_, ?_⟩⟩ <;> exact cupChain_scalarsBelow m _ _ _ _ _

theorem relistPlain_grow (r : Record) (fi j : ℕ) : ExprsGrow m r (r.relistPlain fi j) :=
  ⟨_, rfl, by simp [Record.relistNode, scalarsBelow_cons]⟩

theorem wrapFix_grow (hm : ∀ R L Q, ops.rotConst R L Q < m) (s : Record) (fm : BVForm) (n p : ℕ) :
    ExprsGrow m s (s.wrapFix ops fm n p) :=
  ⟨_, rfl, (rotateNodes_scalarsBelow ops hm _ _ _ _).take 4⟩

theorem wrapPassRec_grow (hm : ∀ R L Q, ops.rotConst R L Q < m) (r : Record) (k fi : ℕ) :
    ExprsGrow m r (r.wrapPassRec k fi ops) :=
  (((relistPlain_grow r fi _).trans (passRec_grow _ k)).congr_right rfl).trans (wrapFix_grow ops hm _ _ _ _)

theorem passAuto_grow (hm : ∀ R L Q, ops.rotConst R L Q < m) (r : Record) (k i : ℕ) :
    ExprsGrow m r (r.passAuto ops k i) := by
  unfold Record.passAuto
  split
  · exact passRec_grow r k
  · exact wrapPassRec_grow ops hm r k _

theorem relistAuto_grow (hm : ∀ R L Q, ops.rotConst R L Q < m) (r : Record) (fi j : ℕ) :
    ExprsGrow m r (r.relistAuto ops fi j) := by
  unfold Record.relistAuto
  split
  · exact ExprsGrow.of_exprs rfl
  · exact ((relistPlain_grow r fi j).congr_right rfl).trans (wrapFix_grow ops hm _ _ _ _)

/-- **The clearing of the white bigon grows the expressions** below a bound of the fixed scalars of the rotations. -/
theorem wbClearRec_grow (hm : ∀ R L Q, ops.rotConst R L Q < m) (r : Record) (i : ℕ) :
    ExprsGrow m r (r.wbClearRec ops i) := by
  unfold Record.wbClearRec
  have h₂ := (clearVertex_grow m r i).trans (clearVertex_grow m _ (r.graph.F i))
  have hF : ∀ s k, ExprsGrow m s (Record.wbPassFirst ops s k i) := by
    intro s k
    unfold Record.wbPassFirst
    split
    · exact ExprsGrow.refl m _
    · exact passAuto_grow ops hm _ _ _
  have hL : ∀ s k, ExprsGrow m s (Record.wbPassLast ops s k i) := by
    intro s k
    unfold Record.wbPassLast
    split
    · split
      · exact ExprsGrow.refl m _
      · exact relistAuto_grow ops hm _ _ _
    · exact passAuto_grow ops hm _ _ _
  have hflip : ∀ (u : Record) (j : ℕ), ExprsGrow m u (u.flipStem j) := by
    intro u j
    apply ExprsGrow.of_exprs
    unfold Record.flipStem
    split <;> rfl
  exact ((h₂.trans (hF _ _)).trans (hL _ _)).trans (hflip _ _)

end Clear

/-! ## The term: vacuum step, visit and merge -/

section Term

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {m : ℕ}

theorem vacDiskStep_grow (uTag pA fi : ℕ) (fm : BVForm) (r : Record) :
    ExprsGrow m r (vacDiskStep ops uTag pA fi fm r) := by
  unfold vacDiskStep
  refine ExprsGrow.congr_right rfl (ExprsGrow.congr_left (r₂ := r.vacPushWords _) rfl (ExprsGrow.pushExprs _ ?_))
  cases fm.right <;> simp [vacDiskNodes, scalarsBelow_cons]

theorem vacRotStep_grow (hm : ∀ R L Q, ops.rotConst R L Q < m) (r₀ : Record) (Y : List RItem)
    (rf : Record × BVForm) : ExprsGrow m rf.1 (vacRotStep ops r₀ Y rf).1 := by
  unfold vacRotStep
  split
  · exact ExprsGrow.refl m _
  · exact ExprsGrow.congr_left rfl (ExprsGrow.pushExprs _ (rotateNodes_scalarsBelow ops hm _ _ _ _))

theorem vacJuxtStep_grow (hg : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ < m) (N pA : ℕ) (rf : Record × BVForm) :
    ExprsGrow m rf.1 (vacJuxtStep ops N pA rf).1 := by
  unfold vacJuxtStep
  dsimp only
  refine ExprsGrow.back (ExprsGrow.pushExprs _ (juxtNodes_scalarsBelow _ _ _ _ _ (hg _ _ _ _))) ?_
  refine ExprsGrow.back (ExprsGrow.pushExpr _ (by simp)) ?_
  refine ExprsGrow.congr_right rfl ?_
  exact ExprsGrow.pushExprs _ (by simp [scalarsBelow_cons])

theorem vacBeyondStep_grow (hc : ops.ConstsBelow m) (r₀ : Record) (N pA fj : ℕ) (fm : BVForm)
    (Y₁ Y₂ : List RItem) (r : Record) : ExprsGrow m r (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r) := by
  unfold vacBeyondStep
  dsimp only
  refine ExprsGrow.congr_right rfl ?_
  refine ExprsGrow.back (vacRotStep_grow ops hc.rot _ _ _) ?_
  refine ExprsGrow.back (vacJuxtStep_grow ops hc.gather _ _ _) ?_
  exact vacRotStep_grow ops hc.rot _ _ (r, fm)

theorem vacFull_grow (hc : ops.ConstsBelow m) (r : Record) (i : ℕ) : ExprsGrow m r (r.vacFull ops i) := by
  unfold Record.vacFull
  dsimp only
  split
  · exact ExprsGrow.refl m r
  · split
    · exact ExprsGrow.refl m r
    · split
      · exact ExprsGrow.back (vacDiskStep_grow ops _ _ _ _ _) (ExprsGrow.of_exprs rfl)
      · exact ExprsGrow.back (vacBeyondStep_grow ops hc _ _ _ _ _ _ _ _)
          (ExprsGrow.back (vacDiskStep_grow ops _ _ _ _ _) (ExprsGrow.of_exprs rfl))

theorem rotBy_grow (hm : ∀ R L Q, ops.rotConst R L Q < m) (r : Record) (fi : ℕ) (l : List (ℕ × Bool)) :
    ExprsGrow m r (r.rotBy ops fi l) := by
  unfold Record.rotBy
  split
  · exact ExprsGrow.congr_left rfl (rotFace_grow ops hm _ _ _ _)
  · exact ExprsGrow.refl m r

theorem mgJuxt_grow (hg : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ < m) (r : Record) (fB fD : ℕ) :
    ExprsGrow m r (r.mgJuxt ops fB fD) := by
  unfold Record.mgJuxt
  split
  · refine ExprsGrow.congr_right rfl (ExprsGrow.congr_left rfl (ExprsGrow.pushExprs _ ?_))
    refine scalarsBelow_append.2 ⟨?_, juxtNodes_scalarsBelow _ _ _ _ _ (hg _ _ _ _)⟩
    simp [scalarsBelow_cons]
  · exact ExprsGrow.refl m r

theorem mgClose_grow (r : Record) (fi pos p : ℕ) (inv : Bool) : ExprsGrow m r (r.mgClose fi pos p inv) := by
  have h₀ : ExprsGrow m r (if inv then ({ r with program := r.program ++ [.dual p] } : Record) else r) := by
    split <;> exact ExprsGrow.of_exprs rfl
  unfold Record.mgClose
  dsimp only
  split
  · refine h₀.trans (ExprsGrow.congr_right rfl (ExprsGrow.pushExprs _ ?_))
    simp [scalarsBelow_cons]
  · exact h₀

theorem mergeOp_grow (hc : ops.ConstsBelow m) (r : Record) (i : ℕ) (vis : Bool) :
    ExprsGrow m r (r.mergeOp i vis ops) := by
  unfold Record.mergeOp Record.mgContent
  dsimp only
  refine ExprsGrow.congr_right rfl ?_
  refine ExprsGrow.back (rotBy_grow ops hc.rot _ _ _) ?_
  have h₃ : ∀ l₁ l₂, ExprsGrow m r (((r.rotBy ops (r.faceIdx (r.graph.mgKz i)) l₁).rotBy ops (r.faceIdx i)
      l₂).mgJuxt ops (r.faceIdx (r.graph.mgKz i)) (r.faceIdx i)) := fun l₁ l₂ =>
    ((rotBy_grow ops hc.rot r _ l₁).trans (rotBy_grow ops hc.rot _ _ l₂)).trans (mgJuxt_grow ops hc.gather _ _ _)
  split
  · exact ExprsGrow.back (mgClose_grow _ _ _ _ _) (h₃ _ _)
  · exact h₃ _ _

theorem rootCloseOp_grow (r : Record) (fi pos v : ℕ) (ρ : ℕ × ℕ × Bool) :
    ExprsGrow m r (r.rootCloseOp fi pos v ρ) :=
  ExprsGrow.congr_right rfl (mgClose_grow r fi pos _ _)

/-- **The merge with the dead root closed grows the expressions.** -/
theorem mergeCloseRoot_grow (hc : ops.ConstsBelow m) (r : Record) (i : ℕ) (vis : Bool) :
    ExprsGrow m r (r.mergeCloseRoot ops i vis) := by
  unfold Record.mergeCloseRoot
  split
  · split
    · exact (mergeOp_grow ops hc r i vis).trans (rootCloseOp_grow _ _ _ _ _)
    · exact mergeOp_grow ops hc r i vis
  · exact mergeOp_grow ops hc r i vis

theorem contentStep_grow (hm : ∀ R L Q, ops.rotConst R L Q < m) (V : WBVisitKeys) (r : Record) (fi : ℕ)
    (s : Record) : ExprsGrow m s (V.contentStep r ops fi s) := by
  unfold WBVisitKeys.contentStep
  dsimp only
  have h₂ : ∀ its ps, ExprsGrow m s (Record.cupsAt V.PQ fi ps (Record.rotItems ops fi its s)) := fun its ps =>
    (rotItems_grow ops hm fi its s).trans (cupsAt_grow V.PQ fi ps _)
  split
  · exact ExprsGrow.back (rotItemFace_grow ops hm _ fi _) (h₂ _ _)
  · exact h₂ _ _

theorem visitRecord_grow (hm : ∀ R L Q, ops.rotConst R L Q < m) (V : WBVisitKeys) (r : Record) :
    ExprsGrow m r (V.visitRecord r ops) := by
  unfold WBVisitKeys.visitRecord
  exact ExprsGrow.congr_left rfl (foldl_grow _ (fun s fi => contentStep_grow ops hm V r fi s) _ _)

end Term

section Stages

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) {m : ℕ}

/-- **The vacuum step on records grows the expressions.** -/
theorem vacRec_grow (hc : ops.ConstsBelow m) (r : Record) (i : ℕ) : ExprsGrow m r (Record.vacRec ops r i) :=
  vacFull_grow ops hc r i

/-- **The host visit on records grows the expressions.** -/
theorem visitRec_grow (hm : ∀ R L Q, ops.rotConst R L Q < m) (r : Record) (i : ℕ) :
    ExprsGrow m r (Record.visitRec ops r i) := by
  unfold Record.visitRec
  split
  · exact visitRecord_grow ops hm _ r
  · exact ExprsGrow.refl m r

end Stages

/-! ## The move -/

/-- **The unshaded bigon grows the expressions** when its clearing and its term do and the normal form keeps them. -/
theorem ubOp_grow {m : ℕ} {clear term : Record → ℕ → Record} {nr : Record → Record}
    (hcl : ∀ r i, ExprsGrow m r (clear r i)) (htm : ∀ r i, ExprsGrow m r (term r i))
    (hn : ∀ r, (nr r).exprs = r.exprs) {r r' : Record} {d : ℕ} (h : ubOp clear term nr r d = some r') :
    ExprsGrow m r r' := by
  simp only [ubOp, Option.some.injEq] at h
  subst h
  exact ExprsGrow.congr_right (hn _) ((hcl r _).trans (htm _ _))

section Clauses

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt'.dim ℂ}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The unshaded bigon writes no new fixed scalar beyond `m`** (proof of Lemma 14.23): the clearing, the vacuum step,
the host visit and the merge with the dead root closed with the operations `ops` of the kit on forms, and the normal
form of the trees, when the fixed scalars of `ops` lie below `m`. -/
theorem ubOp_scalars
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) {m : ℕ}
    (hc : ops.ConstsBelow m) :
    MoveSpecScalars D K' Kt' letters' decs PM .unshadedBigon
      (ubOp (Record.wbClearRec ops)
        (fun r₀ i => let v := Record.vacRec ops r₀ i; (Record.visitRec ops v i).mergeCloseRoot ops i (v.hasQ i))
        normRec) m :=
  moveSpecScalars_of_grow fun _ _ _ hop =>
    ubOp_grow (nr := normRec) (fun r i => wbClearRec_grow ops hc.rot r i)
      (fun r i => ((vacRec_grow ops hc r i).trans (visitRec_grow ops hc.rot _ i)).trans
        (mergeCloseRoot_grow ops hc _ i _))
      (fun _ => rfl) hop

end Clauses

end SymPlGH.Paper.Section14Record
