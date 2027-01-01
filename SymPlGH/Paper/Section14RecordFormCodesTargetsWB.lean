module

public import SymPlGH.Paper.Section14RecordFormCodesTargetsGrow
public import SymPlGH.Paper.Section14RecordMoveScalarsWB

/-!
# The shape of the expressions for their targets at the unshaded bigon (Theorem 14.10 on records)

The stages of the unshaded bigon grow the expressions with the shape for their targets: the clearing
(`Record.wbClearRec`: the clearings of the two vertices, the passes of the deleted corners with their cups, the
relisted contents and the first four nodes of a rotation, whose transports are read by the map of the rotated form,
`wbClearRec_tgtGrow`), the vacuum step (`Record.vacRec`: the emitted vector, whose application applies the composite
written just before it, the rotations and the juxtaposition with the base vector, `vacRec_tgtGrow`), the host visit
(`Record.visitRec`: rotations and cups, `visitRec_tgtGrow`) and the merge with the dead root closed
(`Record.mergeCloseRoot`: rotations, the juxtaposition and closings, `mergeCloseRoot_tgtGrow`); the normal form of
the trees keeps the expressions. So the unshaded bigon keeps the shape (`ubOp_moveSpecTgtShape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **A block without transports and bent maps whose applications apply nodes of the block that are no transports**
has the shape for its targets. -/
theorem ExprsTgtBlock.of_applies (n : ℕ) {xs : List ENode} (hb : ∀ a k, ENode.bend a k ∉ xs)
    (ht : ∀ e ∈ xs, e.isTransport = false)
    (ha : ∀ m a, ENode.apply m a ∈ xs → ∃ d e, m = n + d ∧ xs[d]? = some e ∧ e.isTransport = false) :
    ExprsTgtBlock n xs where
  noBend := hb
  transports j e h hte := by
    rw [ht e (List.mem_of_getElem? h)] at hte; cases hte
  applies := ha

theorem TgtGrow.pushExpr (r : Record) {e : ENode} (h : e.isPlain = true) : TgtGrow r (r.pushExpr e) :=
  TgtGrow.pushPlain r (l := [e]) (by simpa using h)

/-! ## The clearing -/

section Clear

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

theorem passRec_tgtGrow (r : Record) (k : ℕ) : TgtGrow r (r.passRec k) := by
  unfold Record.passRec
  dsimp only
  split
  · exact TgtGrow.refl r
  · refine TgtGrow.of_append (List.append_assoc _ _ _) fun e he => ?_
    rcases List.mem_append.1 he with he | he
    · exact cupChain_isPlain _ _ _ _ _ e he
    · exact cupChain_isPlain _ _ _ _ _ e he

theorem relistPlain_tgtGrow (r : Record) (fi j : ℕ) : TgtGrow r (r.relistPlain fi j) :=
  TgtGrow.of_append rfl (by simp [Record.relistNode, ENode.isPlain])

theorem wrapFix_tgtGrow (s : Record) (fm : BVForm) (n p : ℕ) : TgtGrow s (s.wrapFix ops fm n p) :=
  ⟨_, rfl, rotateNodes_take_tgtBlock ops _ _ _ _ 4 (by omega)⟩

theorem wrapPassRec_tgtGrow (r : Record) (k fi : ℕ) : TgtGrow r (r.wrapPassRec k fi ops) :=
  (((relistPlain_tgtGrow r fi _).trans (passRec_tgtGrow _ k)).congr_right rfl).trans (wrapFix_tgtGrow ops _ _ _ _)

theorem passAuto_tgtGrow (r : Record) (k i : ℕ) : TgtGrow r (r.passAuto ops k i) := by
  unfold Record.passAuto
  split
  · exact passRec_tgtGrow r k
  · exact wrapPassRec_tgtGrow ops r k _

theorem relistAuto_tgtGrow (r : Record) (fi j : ℕ) : TgtGrow r (r.relistAuto ops fi j) := by
  unfold Record.relistAuto
  split
  · exact TgtGrow.of_exprs rfl
  · exact ((relistPlain_tgtGrow r fi j).congr_right rfl).trans (wrapFix_tgtGrow ops _ _ _ _)

/-- **The clearing of the white bigon grows the expressions with the shape for their targets.** -/
theorem wbClearRec_tgtGrow (r : Record) (i : ℕ) : TgtGrow r (r.wbClearRec ops i) := by
  unfold Record.wbClearRec
  have h₂ := (clearVertex_tgtGrow r i).trans (clearVertex_tgtGrow _ (r.graph.F i))
  have hF : ∀ s k, TgtGrow s (Record.wbPassFirst ops s k i) := by
    intro s k
    unfold Record.wbPassFirst
    split
    · exact TgtGrow.refl _
    · exact passAuto_tgtGrow ops _ _ _
  have hL : ∀ s k, TgtGrow s (Record.wbPassLast ops s k i) := by
    intro s k
    unfold Record.wbPassLast
    split
    · split
      · exact TgtGrow.refl _
      · exact relistAuto_tgtGrow ops _ _ _
    · exact passAuto_tgtGrow ops _ _ _
  have hflip : ∀ (u : Record) (j : ℕ), TgtGrow u (u.flipStem j) := by
    intro u j
    apply TgtGrow.of_exprs
    unfold Record.flipStem
    split <;> rfl
  exact ((h₂.trans (hF _ _)).trans (hL _ _)).trans (hflip _ _)

end Clear

/-! ## The term: vacuum step, visit and merge -/

section Term

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The nodes of the emitted vector of the disk have the shape for their targets**: the application applies the
composite written just before the base vector. -/
theorem vacDiskNodes_tgtBlock (uTag n j pA pAd pB : ℕ) (o : Option ℕ) :
    ExprsTgtBlock n (vacDiskNodes ops uTag n j pA pAd pB o) := by
  cases o with
  | some b =>
    refine ExprsTgtBlock.of_applies n (by simp [vacDiskNodes]) (by simp [vacDiskNodes, ENode.isTransport])
      fun m a h => ?_
    simp only [vacDiskNodes, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, ENode.apply.injEq,
      false_or] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨5, _, rfl, rfl, rfl⟩
  | none =>
    refine ExprsTgtBlock.of_applies n (by simp [vacDiskNodes]) (by simp [vacDiskNodes, ENode.isTransport])
      fun m a h => ?_
    simp only [vacDiskNodes, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, ENode.apply.injEq,
      false_or] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨3, _, rfl, rfl, rfl⟩

theorem vacDiskStep_tgtGrow (uTag pA fi : ℕ) (fm : BVForm) (r : Record) :
    TgtGrow r (vacDiskStep ops uTag pA fi fm r) := by
  unfold vacDiskStep
  exact TgtGrow.congr_right rfl (TgtGrow.congr_left (r₂ := r.vacPushWords _) rfl
    (TgtGrow.pushExprs _ (vacDiskNodes_tgtBlock ops _ _ _ _ _ _ _)))

theorem vacRotStep_tgtGrow (r₀ : Record) (Y : List RItem) (rf : Record × BVForm) :
    TgtGrow rf.1 (vacRotStep ops r₀ Y rf).1 := by
  unfold vacRotStep
  split
  · exact TgtGrow.refl _
  · exact TgtGrow.congr_left rfl (TgtGrow.pushExprs _ (rotateNodes_tgtBlock ops _ _ _ _))

theorem vacJuxtStep_tgtGrow (N pA : ℕ) (rf : Record × BVForm) : TgtGrow rf.1 (vacJuxtStep ops N pA rf).1 := by
  unfold vacJuxtStep
  dsimp only
  refine TgtGrow.back (TgtGrow.pushPlain _ (juxtNodes_isPlain _ _ _ _ _)) ?_
  refine TgtGrow.back (TgtGrow.pushExpr _ (by rfl)) ?_
  refine TgtGrow.congr_right rfl ?_
  exact TgtGrow.pushPlain _ (by simp [ENode.isPlain])

theorem vacBeyondStep_tgtGrow (r₀ : Record) (N pA fj : ℕ) (fm : BVForm) (Y₁ Y₂ : List RItem) (r : Record) :
    TgtGrow r (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r) := by
  unfold vacBeyondStep
  dsimp only
  refine TgtGrow.congr_right rfl ?_
  refine TgtGrow.back (vacRotStep_tgtGrow ops _ _ _) ?_
  refine TgtGrow.back (vacJuxtStep_tgtGrow ops _ _ _) ?_
  exact vacRotStep_tgtGrow ops _ _ (r, fm)

theorem vacFull_tgtGrow (r : Record) (i : ℕ) : TgtGrow r (r.vacFull ops i) := by
  unfold Record.vacFull
  dsimp only
  split
  · exact TgtGrow.refl r
  · split
    · exact TgtGrow.refl r
    · split
      · exact TgtGrow.back (vacDiskStep_tgtGrow ops _ _ _ _ _) (TgtGrow.of_exprs rfl)
      · exact TgtGrow.back (vacBeyondStep_tgtGrow ops _ _ _ _ _ _ _ _)
          (TgtGrow.back (vacDiskStep_tgtGrow ops _ _ _ _ _) (TgtGrow.of_exprs rfl))

theorem rotBy_tgtGrow (r : Record) (fi : ℕ) (l : List (ℕ × Bool)) : TgtGrow r (r.rotBy ops fi l) := by
  unfold Record.rotBy
  split
  · exact TgtGrow.congr_left rfl (rotFace_tgtGrow ops _ _ _ _)
  · exact TgtGrow.refl r

theorem mgJuxt_tgtGrow (r : Record) (fB fD : ℕ) : TgtGrow r (r.mgJuxt ops fB fD) := by
  unfold Record.mgJuxt
  split
  · refine TgtGrow.congr_right rfl (TgtGrow.congr_left rfl (TgtGrow.pushPlain _ ?_))
    intro e he
    rcases List.mem_append.mp he with he | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; rfl
    · exact juxtNodes_isPlain _ _ _ _ _ e he
  · exact TgtGrow.refl r

theorem mgClose_tgtGrow (r : Record) (fi pos p : ℕ) (inv : Bool) : TgtGrow r (r.mgClose fi pos p inv) := by
  have h₀ : TgtGrow r (if inv then ({ r with program := r.program ++ [.dual p] } : Record) else r) := by
    split <;> exact TgtGrow.of_exprs rfl
  unfold Record.mgClose
  dsimp only
  split
  · exact h₀.trans (TgtGrow.congr_right rfl (TgtGrow.pushPlain _ (by simp [ENode.isPlain])))
  · exact h₀

theorem mergeOp_tgtGrow (r : Record) (i : ℕ) (vis : Bool) : TgtGrow r (r.mergeOp i vis ops) := by
  unfold Record.mergeOp Record.mgContent
  dsimp only
  refine TgtGrow.congr_right rfl ?_
  refine TgtGrow.back (rotBy_tgtGrow ops _ _ _) ?_
  have h₃ : ∀ l₁ l₂, TgtGrow r (((r.rotBy ops (r.faceIdx (r.graph.mgKz i)) l₁).rotBy ops (r.faceIdx i)
      l₂).mgJuxt ops (r.faceIdx (r.graph.mgKz i)) (r.faceIdx i)) := fun l₁ l₂ =>
    ((rotBy_tgtGrow ops r _ l₁).trans (rotBy_tgtGrow ops _ _ l₂)).trans (mgJuxt_tgtGrow ops _ _ _)
  split
  · exact TgtGrow.back (mgClose_tgtGrow _ _ _ _ _) (h₃ _ _)
  · exact h₃ _ _

theorem rootCloseOp_tgtGrow (r : Record) (fi pos v : ℕ) (ρ : ℕ × ℕ × Bool) :
    TgtGrow r (r.rootCloseOp fi pos v ρ) :=
  TgtGrow.congr_right rfl (mgClose_tgtGrow r fi pos _ _)

/-- **The merge with the dead root closed grows the expressions with the shape for their targets.** -/
theorem mergeCloseRoot_tgtGrow (r : Record) (i : ℕ) (vis : Bool) : TgtGrow r (r.mergeCloseRoot ops i vis) := by
  unfold Record.mergeCloseRoot
  split
  · split
    · exact (mergeOp_tgtGrow ops r i vis).trans (rootCloseOp_tgtGrow _ _ _ _ _)
    · exact mergeOp_tgtGrow ops r i vis
  · exact mergeOp_tgtGrow ops r i vis

theorem contentStep_tgtGrow (V : WBVisitKeys) (r : Record) (fi : ℕ) (s : Record) :
    TgtGrow s (V.contentStep r ops fi s) := by
  unfold WBVisitKeys.contentStep
  dsimp only
  have h₂ : ∀ its ps, TgtGrow s (Record.cupsAt V.PQ fi ps (Record.rotItems ops fi its s)) := fun its ps =>
    (rotItems_tgtGrow ops fi its s).trans (cupsAt_tgtGrow V.PQ fi ps _)
  split
  · exact TgtGrow.back (rotItemFace_tgtGrow ops _ fi _) (h₂ _ _)
  · exact h₂ _ _

theorem visitRecord_tgtGrow (V : WBVisitKeys) (r : Record) : TgtGrow r (V.visitRecord r ops) := by
  unfold WBVisitKeys.visitRecord
  exact TgtGrow.congr_left rfl (foldl_tgtGrow _ (fun s fi => contentStep_tgtGrow ops V r fi s) _ _)

end Term

section Stages

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The vacuum step on records grows the expressions with the shape for their targets.** -/
theorem vacRec_tgtGrow (r : Record) (i : ℕ) : TgtGrow r (Record.vacRec ops r i) := vacFull_tgtGrow ops r i

/-- **The host visit on records grows the expressions with the shape for their targets.** -/
theorem visitRec_tgtGrow (r : Record) (i : ℕ) : TgtGrow r (Record.visitRec ops r i) := by
  unfold Record.visitRec
  split
  · exact visitRecord_tgtGrow ops _ r
  · exact TgtGrow.refl r

end Stages

/-! ## The move -/

/-- **The unshaded bigon grows the expressions with the shape for their targets** when its clearing and its term do
and the normal form keeps them. -/
theorem ubOp_tgtGrow {clear term : Record → ℕ → Record} {nr : Record → Record}
    (hcl : ∀ r i, TgtGrow r (clear r i)) (htm : ∀ r i, TgtGrow r (term r i))
    (hn : ∀ r, (nr r).exprs = r.exprs) {r r' : Record} {d : ℕ} (h : ubOp clear term nr r d = some r') :
    TgtGrow r r' := by
  simp only [ubOp, Option.some.injEq] at h
  subst h
  exact TgtGrow.congr_right (hn _) ((hcl r _).trans (htm _ _))

section Clauses

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt'.dim ℂ}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The unshaded bigon keeps the shape of the expressions for their targets** (Theorem 14.10 on records): the
clearing, the vacuum step, the host visit and the merge with the dead root closed with the operations `ops` of the
kit on forms, and the normal form of the trees. -/
theorem ubOp_moveSpecTgtShape
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) :
    MoveSpecTgtShape D K' Kt' letters' decs PM .unshadedBigon
      (ubOp (Record.wbClearRec ops)
        (fun r₀ i => let v := Record.vacRec ops r₀ i; (Record.visitRec ops v i).mergeCloseRoot ops i (v.hasQ i))
        normRec) :=
  moveSpecTgtShape_of_grow fun _ _ _ hop =>
    ubOp_tgtGrow (nr := normRec) (fun r i => wbClearRec_tgtGrow ops r i)
      (fun r i => ((vacRec_tgtGrow ops r i).trans (visitRec_tgtGrow ops _ i)).trans
        (mergeCloseRoot_tgtGrow ops _ i _))
      (fun _ => rfl) hop

end Clauses

end SymPlGH.Paper.Section14Record
