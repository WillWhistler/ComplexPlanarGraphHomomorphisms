module

public import SymPlGH.Paper.Section14PlusDiscFamilyMapsPlain
public import SymPlGH.Paper.Section14RecordMoveScalarsWB

/-!
# Map costs for an unshaded bigon

The disk applies the newly composed map to its base vector. In both
branches the composition uses the old form's map once. Its remaining
references are local to the block of the disk.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem MapsGrow.pushExpr (r : Record) {e : ENode} (h : e.isPlain = true) : MapsGrow r (r.pushExpr e) :=
  MapsGrow.pushPlain r (l := [e]) (by simpa using h)

/-! ## The clearing -/

section Clear

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

theorem passRec_mapsGrow (r : Record) (k : ℕ) : MapsGrow r (r.passRec k) := by
  unfold Record.passRec
  dsimp only
  split
  · exact MapsGrow.refl r
  · refine MapsGrow.of_plain_append (List.append_assoc _ _ _) fun e he => ?_
    rcases List.mem_append.1 he with he | he
    · exact cupChain_isPlain _ _ _ _ _ e he
    · exact cupChain_isPlain _ _ _ _ _ e he

theorem relistPlain_mapsGrow (r : Record) (fi j : ℕ) : MapsGrow r (r.relistPlain fi j) :=
  MapsGrow.of_plain_append rfl (by simp [Record.relistNode, ENode.isPlain])

theorem wrapFix_mapsGrow (s : Record) (fm : BVForm) (n p : ℕ) : MapsGrow s (s.wrapFix ops fm n p) :=
  MapsGrow.of_append rfl (rotateNodes_take_noApply ops _ _ _ _ 4)

theorem wrapPassRec_mapsGrow (r : Record) (k fi : ℕ) : MapsGrow r (r.wrapPassRec k fi ops) :=
  (((relistPlain_mapsGrow r fi _).trans (passRec_mapsGrow _ k)).congr_right rfl).trans (wrapFix_mapsGrow ops _ _ _ _)

theorem passAuto_mapsGrow (r : Record) (k i : ℕ) : MapsGrow r (r.passAuto ops k i) := by
  unfold Record.passAuto
  split
  · exact passRec_mapsGrow r k
  · exact wrapPassRec_mapsGrow ops r k _

theorem relistAuto_mapsGrow (r : Record) (fi j : ℕ) : MapsGrow r (r.relistAuto ops fi j) := by
  unfold Record.relistAuto
  split
  · exact MapsGrow.of_exprs rfl
  · exact ((relistPlain_mapsGrow r fi j).congr_right rfl).trans (wrapFix_mapsGrow ops _ _ _ _)

/-- Clearing both vertices and passing the deleted corners adds no applications. -/
theorem wbClearRec_mapsGrow (r : Record) (i : ℕ) : MapsGrow r (r.wbClearRec ops i) := by
  unfold Record.wbClearRec
  have h₂ := (clearVertex_mapsGrow r i).trans (clearVertex_mapsGrow _ (r.graph.F i))
  have hF : ∀ s k, MapsGrow s (Record.wbPassFirst ops s k i) := by
    intro s k
    unfold Record.wbPassFirst
    split
    · exact MapsGrow.refl _
    · exact passAuto_mapsGrow ops _ _ _
  have hL : ∀ s k, MapsGrow s (Record.wbPassLast ops s k i) := by
    intro s k
    unfold Record.wbPassLast
    split
    · split
      · exact MapsGrow.refl _
      · exact relistAuto_mapsGrow ops _ _ _
    · exact passAuto_mapsGrow ops _ _ _
  have hflip : ∀ (u : Record) (j : ℕ), MapsGrow u (u.flipStem j) := by
    intro u j
    apply MapsGrow.of_exprs
    unfold Record.flipStem
    split <;> rfl
  exact ((h₂.trans (hF _ _)).trans (hL _ _)).trans (hflip _ _)

end Clear

/-! ## The term: vacuum step, visit and merge -/

section Term

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- The composite charged by a disk application uses at most six local
allowances with a right wire and four without one. -/
theorem vacDiskNodes_mapCost (uTag j pA pAd pB : ℕ) (o : Option ℕ)
    (es : List ENode) (μ : ℕ → ℕ) (B : ℕ)
    (h : DiscNodeCost (es ++ vacDiskNodes ops uTag es.length j pA pAd pB o) μ B)
    (m a : ℕ) (ha : ENode.apply m a ∈ vacDiskNodes ops uTag es.length j pA pAd pB o) :
    μ m ≤ μ j + (if o.isSome then 6 else 4) * B := by
  cases o with
  | some b =>
    simp only [vacDiskNodes, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, ENode.apply.injEq,
      false_or] at ha
    obtain ⟨rfl, -⟩ := ha
    have hc := h.at_new (xs := es)
      (ys := vacDiskNodes ops uTag es.length j pA pAd pB (some b)) rfl
    have h₀ := hc 0 (.fixedMap (ops.holdTag true b) [pB] [pB]) rfl
    have h₁ := hc 1 (.cup pA) rfl
    have h₂ := hc 2 (.mtensor es.length (es.length + 1)) rfl
    have h₃ := hc 3 (.ident pAd) rfl
    have h₄ := hc 4 (.mtensor j (es.length + 3)) rfl
    have h₅ := hc 5 (.mcomp (es.length + 2) (es.length + 4)) rfl
    simp [ENode.refs] at h₀ h₁ h₂ h₃ h₄ h₅ ⊢
    omega
  | none =>
    simp only [vacDiskNodes, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, ENode.apply.injEq,
      false_or] at ha
    obtain ⟨rfl, -⟩ := ha
    have hc := h.at_new (xs := es)
      (ys := vacDiskNodes ops uTag es.length j pA pAd pB none) rfl
    have h₀ := hc 0 (.cup pA) rfl
    have h₁ := hc 1 (.ident pAd) rfl
    have h₂ := hc 2 (.mtensor j (es.length + 1)) rfl
    have h₃ := hc 3 (.mcomp es.length (es.length + 2)) rfl
    simp [ENode.refs] at h₀ h₁ h₂ h₃ ⊢
    omega

theorem vacDiskStep_mapsGrow (uTag pA fi : ℕ) (fm : BVForm) (r : Record)
    (hf : ∀ μ B, DiscNodeCost r.exprs μ B → μ fm.map ≤ r.exprs.length * B) :
    MapsGrow r (vacDiskStep ops uTag pA fi fm r) := by
  have he : (vacDiskStep ops uTag pA fi fm r).exprs =
      r.exprs ++ vacDiskNodes ops uTag r.exprs.length fm.map pA r.program.length
        (r.program.length + 1) fm.right := by
    simp [vacDiskStep, Record.vacSetForm, Record.vacSetContent, Record.pushExprs_eq, Record.vacPushWords]
  refine ⟨_, he, ?_⟩
  intro μ B h m a ha
  rw [he] at h ⊢
  have hc := vacDiskNodes_mapCost ops uTag fm.map pA r.program.length (r.program.length + 1)
    fm.right r.exprs μ B h m a ha
  rw [List.length_append, Nat.add_mul]
  refine hc.trans (Nat.add_le_add (hf μ B h.left) (Nat.mul_le_mul_right B ?_))
  cases fm.right <;> simp [vacDiskNodes]

theorem vacRotStep_mapsGrow (r₀ : Record) (Y : List RItem) (rf : Record × BVForm) :
    MapsGrow rf.1 (vacRotStep ops r₀ Y rf).1 := by
  unfold vacRotStep
  split
  · exact MapsGrow.refl _
  · exact MapsGrow.congr_left rfl (MapsGrow.pushExprs _ (rotateNodes_noApply ops _ _ _ _))

theorem vacJuxtStep_mapsGrow (N pA : ℕ) (rf : Record × BVForm) : MapsGrow rf.1 (vacJuxtStep ops N pA rf).1 := by
  unfold vacJuxtStep
  dsimp only
  refine MapsGrow.back (MapsGrow.pushPlain _ (juxtNodes_isPlain _ _ _ _ _)) ?_
  refine MapsGrow.back (MapsGrow.pushExpr _ (by rfl)) ?_
  refine MapsGrow.congr_right rfl ?_
  exact MapsGrow.pushPlain _ (by simp [ENode.isPlain])

theorem vacBeyondStep_mapsGrow (r₀ : Record) (N pA fj : ℕ) (fm : BVForm) (Y₁ Y₂ : List RItem) (r : Record) :
    MapsGrow r (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r) := by
  unfold vacBeyondStep
  dsimp only
  refine MapsGrow.congr_right rfl ?_
  refine MapsGrow.back (vacRotStep_mapsGrow ops _ _ _) ?_
  refine MapsGrow.back (vacJuxtStep_mapsGrow ops _ _ _) ?_
  exact vacRotStep_mapsGrow ops _ _ (r, fm)

/-- Only the disk uses the map of the form found at the starting face. -/
theorem vacFull_mapsGrow (r : Record) (i : ℕ)
    (hf : ∀ μ B, DiscNodeCost r.exprs μ B → ∀ fm ∈ r.forms, μ fm.map ≤ r.exprs.length * B) :
    MapsGrow r (r.vacFull ops i) := by
  unfold Record.vacFull
  dsimp only
  split
  · exact MapsGrow.refl r
  · next fm hfm =>
    unfold Record.formOfNode at hfm
    have hmap := fun μ B (h : DiscNodeCost r.exprs μ B) => hf μ B h fm (List.mem_of_find?_eq_some hfm)
    split
    · exact MapsGrow.refl r
    · split
      · exact MapsGrow.back (vacDiskStep_mapsGrow ops _ _ _ _ _ hmap) (MapsGrow.of_exprs rfl)
      · exact MapsGrow.back (vacBeyondStep_mapsGrow ops _ _ _ _ _ _ _ _)
          (MapsGrow.back (vacDiskStep_mapsGrow ops _ _ _ _ _ hmap) (MapsGrow.of_exprs rfl))

theorem rotBy_mapsGrow (r : Record) (fi : ℕ) (l : List (ℕ × Bool)) : MapsGrow r (r.rotBy ops fi l) := by
  unfold Record.rotBy
  split
  · exact MapsGrow.congr_left rfl (rotFace_mapsGrow ops _ _ _ _)
  · exact MapsGrow.refl r

theorem mgJuxt_mapsGrow (r : Record) (fB fD : ℕ) : MapsGrow r (r.mgJuxt ops fB fD) := by
  unfold Record.mgJuxt
  split
  · refine MapsGrow.congr_right rfl (MapsGrow.congr_left rfl (MapsGrow.pushPlain _ ?_))
    intro e he
    rcases List.mem_append.mp he with he | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; rfl
    · exact juxtNodes_isPlain _ _ _ _ _ e he
  · exact MapsGrow.refl r

theorem mgClose_mapsGrow (r : Record) (fi pos p : ℕ) (inv : Bool) : MapsGrow r (r.mgClose fi pos p inv) := by
  have h₀ : MapsGrow r (if inv then ({ r with program := r.program ++ [.dual p] } : Record) else r) := by
    split <;> exact MapsGrow.of_exprs rfl
  unfold Record.mgClose
  dsimp only
  split
  · exact h₀.trans (MapsGrow.congr_right rfl (MapsGrow.pushPlain _ (by simp [ENode.isPlain])))
  · exact h₀

theorem mergeOp_mapsGrow (r : Record) (i : ℕ) (vis : Bool) : MapsGrow r (r.mergeOp i vis ops) := by
  unfold Record.mergeOp Record.mgContent
  dsimp only
  refine MapsGrow.congr_right rfl ?_
  refine MapsGrow.back (rotBy_mapsGrow ops _ _ _) ?_
  have h₃ : ∀ l₁ l₂, MapsGrow r (((r.rotBy ops (r.faceIdx (r.graph.mgKz i)) l₁).rotBy ops (r.faceIdx i)
      l₂).mgJuxt ops (r.faceIdx (r.graph.mgKz i)) (r.faceIdx i)) := fun l₁ l₂ =>
    ((rotBy_mapsGrow ops r _ l₁).trans (rotBy_mapsGrow ops _ _ l₂)).trans (mgJuxt_mapsGrow ops _ _ _)
  split
  · exact MapsGrow.back (mgClose_mapsGrow _ _ _ _ _) (h₃ _ _)
  · exact h₃ _ _

theorem rootCloseOp_mapsGrow (r : Record) (fi pos v : ℕ) (ρ : ℕ × ℕ × Bool) :
    MapsGrow r (r.rootCloseOp fi pos v ρ) :=
  MapsGrow.congr_right rfl (mgClose_mapsGrow r fi pos _ _)

/-- The merge with the dead root closed adds no applications. -/
theorem mergeCloseRoot_mapsGrow (r : Record) (i : ℕ) (vis : Bool) : MapsGrow r (r.mergeCloseRoot ops i vis) := by
  unfold Record.mergeCloseRoot
  split
  · split
    · exact (mergeOp_mapsGrow ops r i vis).trans (rootCloseOp_mapsGrow _ _ _ _ _)
    · exact mergeOp_mapsGrow ops r i vis
  · exact mergeOp_mapsGrow ops r i vis

theorem contentStep_mapsGrow (V : WBVisitKeys) (r : Record) (fi : ℕ) (s : Record) :
    MapsGrow s (V.contentStep r ops fi s) := by
  unfold WBVisitKeys.contentStep
  dsimp only
  have h₂ : ∀ its ps, MapsGrow s (Record.cupsAt V.PQ fi ps (Record.rotItems ops fi its s)) := fun its ps =>
    (rotItems_mapsGrow ops fi its s).trans (cupsAt_mapsGrow V.PQ fi ps _)
  split
  · exact MapsGrow.back (rotItemFace_mapsGrow ops _ fi _) (h₂ _ _)
  · exact h₂ _ _

theorem visitRecord_mapsGrow (V : WBVisitKeys) (r : Record) : MapsGrow r (V.visitRecord r ops) := by
  unfold WBVisitKeys.visitRecord
  exact MapsGrow.congr_left rfl (foldl_mapsGrow _ (fun s fi => contentStep_mapsGrow ops V r fi s) _ _)

end Term

section Stages

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

theorem vacRec_mapsGrow (r : Record) (i : ℕ)
    (hf : ∀ μ B, DiscNodeCost r.exprs μ B → ∀ fm ∈ r.forms, μ fm.map ≤ r.exprs.length * B) :
    MapsGrow r (Record.vacRec ops r i) := vacFull_mapsGrow ops r i hf

theorem visitRec_mapsGrow (r : Record) (i : ℕ) : MapsGrow r (Record.visitRec ops r i) := by
  unfold Record.visitRec
  split
  · exact visitRecord_mapsGrow ops _ r
  · exact MapsGrow.refl r

private theorem wb_norm_mapsGrow (r : Record) : MapsGrow r (normRec r) :=
  MapsGrow.of_exprs rfl

/-- The whole unshaded bigon, with the bound on form maps required
at the end of clearing, immediately before the vacuum step. -/
theorem ubOp_mapsGrow {r r' : Record} {d : ℕ}
    (hf : let s := r.wbClearRec ops (ubDart r.graph d)
          ∀ μ B, DiscNodeCost s.exprs μ B → ∀ fm ∈ s.forms, μ fm.map ≤ s.exprs.length * B)
    (hop : ubOp (Record.wbClearRec ops)
      (fun s i => let v := Record.vacRec ops s i; (Record.visitRec ops v i).mergeCloseRoot ops i (v.hasQ i))
      normRec r d = some r') : MapsGrow r r' := by
  simp only [ubOp, Option.some.injEq] at hop
  subst r'
  refine MapsGrow.back (wb_norm_mapsGrow _) ?_
  refine MapsGrow.back (mergeCloseRoot_mapsGrow ops _ _ _) ?_
  refine MapsGrow.back (visitRec_mapsGrow ops _ _) ?_
  exact (wbClearRec_mapsGrow ops r _).trans (vacRec_mapsGrow ops _ _ hf)

end Stages

end SymPlGH.Paper.Section14Record
