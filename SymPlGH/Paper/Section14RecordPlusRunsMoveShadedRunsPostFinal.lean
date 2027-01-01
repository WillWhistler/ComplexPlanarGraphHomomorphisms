module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPostRun
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPostItems
public import SymPlGH.Paper.Section14RecordPlusRunsSameDiagramM
public import SymPlGH.Paper.Section14RecordPlusRunsSharedLeaf
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapLStart

/-!
# From the record after the merge to the record after the shaded bigon (Lemma 14.40)

The normal forms without their removals take the record after the merge to a record with the crossings and readout
leaves of the trees after the move (`Record.sbPost_fold`). Its faces have the readings and the contents of the faces
of the record after the move: away from the bigon no item has the key of a removed crossing, so the removals change
nothing there (`NormStep.applyAll_drop_stubs`); on the merged face, taking out the items of the removed crossings
before the steps gives the items after all the steps with those items taken out (`NormStep.applyAll_filter_stubs`).
So the two records have the same diagram (`Record.sbPost_same`), and the runs of the diagram go over from the record
after the merge to the record after the move (`Record.sbPost_plusRunInvW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## The steps on items without the keys of the removed crossings -/

theorem NormStep.applyAll_keys (S : List ℕ) : ∀ (steps : List NormStep),
    (∀ x ∈ steps, ∀ κ ∈ x.keysOf, κ ∉ S) → ∀ l : List RItem, (∀ it ∈ l, it.key ∉ S) →
    ∀ it ∈ NormStep.applyAll steps l, it.key ∉ S
  | [], _, l, hl => hl
  | x :: xs, hk, l, hl => by
    show ∀ it ∈ NormStep.applyAll xs (x.applyItems l), it.key ∉ S
    refine NormStep.applyAll_keys S xs (fun y hy => hk y (List.mem_cons_of_mem _ hy)) _ ?_
    intro it hit
    have hkx := hk x List.mem_cons_self
    cases x with
    | stub key p inv => exact hl it (List.mem_filter.mp hit).1
    | merge key k₁ k₂ n₁ n₂ P =>
      simp only [NormStep.applyItems, List.mem_filterMap] at hit
      obtain ⟨a, ha, hae⟩ := hit
      by_cases e₁ : a.key = k₁ ∧ a.side.isSome = true
      · simp only [e₁] at hae
        obtain rfl := Option.some.inj hae
        exact hkx key (by simp [NormStep.keysOf])
      · simp only [e₁] at hae
        by_cases e₂ : a.key = k₂ ∧ a.side.isSome = true
        · simp only [e₂] at hae; cases hae
        · simp only [e₂] at hae; obtain rfl := Option.some.inj hae; exact hl _ ha
    | absorb key kc kr n m P =>
      simp only [NormStep.applyItems, List.mem_filterMap] at hit
      obtain ⟨a, ha, hae⟩ := hit
      by_cases e₁ : a.key = kc ∧ a.side = some false
      · simp only [e₁] at hae
        obtain rfl := Option.some.inj hae
        exact hkx key (by simp [NormStep.keysOf])
      · simp only [e₁] at hae
        by_cases e₂ : (a.key = kc ∧ a.side = some true) ∨ (a.key = kr ∧ a.side = none)
        · simp only [e₂] at hae; cases hae
        · simp only [e₂] at hae; obtain rfl := Option.some.inj hae; exact hl _ ha

/-- **The removals change nothing on items without their keys.** -/
theorem NormStep.applyAll_drop_stubs (S : List ℕ) (steps : List NormStep)
    (hk : ∀ x ∈ steps, ∀ κ ∈ x.keysOf, κ ∉ S) (hs : ∀ key p inv, NormStep.stub key p inv ∈ steps → key ∈ S)
    (l : List RItem) (hl : ∀ it ∈ l, it.key ∉ S) :
    NormStep.applyAll steps l = NormStep.applyAll (steps.filter fun x => !x.isStubB) l := by
  have e := NormStep.applyAll_filter_stubs S steps hk hs l (fun it hit h => absurd h (hl it hit))
  have h₁ : (NormStep.applyAll steps l).filter (fun it => decide (it.key ∉ S)) = NormStep.applyAll steps l :=
    List.filter_eq_self.mpr fun it hit => by simpa using NormStep.applyAll_keys S steps hk l hl it hit
  have h₂ : l.filter (fun it => decide (it.key ∉ S)) = l :=
    List.filter_eq_self.mpr fun it hit => by simpa using hl it hit
  rw [h₁, h₂] at e
  exact e

theorem modify_append_last {α : Type} (g : α → α) (a : α) : ∀ L : List α,
    (L ++ [a]).modify L.length g = L ++ [g a]
  | [] => by simp
  | b :: L => by
    rw [List.cons_append, List.length_cons, List.modify_succ_cons, modify_append_last g a L]; rfl

/-! ## The faces after the normal forms -/

namespace Record

variable {r : Record} {d : ℕ} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- The reading and the content of a face. -/
def faceRC (f : List ℕ × List (List RItem) × ℕ) : List RItem × ℕ := (Record.faceReading f, f.2.2)

/-- **The faces after the normal forms without the removals have the readings and the contents of the faces after
the move.** -/
theorem sbPost_faces (hI : RunInv K r) (h : SBShape r d) (hFS : SBFaceShape r d)
    (hkT : ∀ x ∈ r.sbStepsT d, ∀ κ ∈ x.keysOf, κ ∉ r.sbStubKeysM d)
    (hmS : ∀ it ∈ r.sbMergedRot d, it.key ∈ r.sbStubKeysM d → it.side.isSome)
    (hpS : ∀ f ∈ r.sbPreFaces d, ∀ its ∈ f.2.1, ∀ it ∈ its, it.key ∉ r.sbStubKeysM d) :
    (r.sbF d ops).faces.map faceRC =
      (facesAfter (((r.sbStepsT d).filter fun x => !x.isStub).map TStep.step) (r.sbPostMergeFaces d ops)).map faceRC := by
  set S := r.sbStubKeysM d with hS
  set steps := (r.sbParts d).steps with hsteps
  have hst' : ((r.sbStepsT d).filter fun x => !x.isStub).map TStep.step = steps.filter fun x => !x.isStubB := by
    rw [hsteps, ← sbStepsT_step, List.filter_map]
    congr 1
    refine List.filter_congr fun x _ => ?_
    simp only [Function.comp, TStep.isStub_step]
  have hk : ∀ x ∈ steps, ∀ κ ∈ x.keysOf, κ ∉ S := by
    intro x hx
    rw [hsteps, ← sbStepsT_step] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [TStep.keysOf_step]
    exact hkT y hy
  have hs : ∀ key p inv, NormStep.stub key p inv ∈ steps → key ∈ S := fun key p inv hm => by
    have hm' : (key, p, inv) ∈ NormStep.stubs steps := List.mem_filterMap.mpr ⟨_, hm, rfl⟩
    exact List.mem_map_of_mem (f := Prod.fst) hm'
  rw [hst']
  -- the faces away from the bigon
  have hothers : (r.sbOthers d).map faceRC =
      ((r.sbPreFaces d).map fun f => (f.1, f.2.1.map (NormStep.applyAll (steps.filter fun x => !x.isStubB)),
        f.2.2)).map faceRC := by
    unfold sbOthers sbPreFaces
    simp only [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    simp only [Function.comp, faceRC, renumberFace, Record.faceReading, List.map_map]
    congr 3
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp]
    refine NormStep.applyAll_drop_stubs S steps hk hs _ fun it hit => ?_
    have hf : ((r.faces.getD i ([], [], 0)).1, (r.faces.getD i ([], [], 0)).2.1.map (List.map (r.sbRR d)),
        (r.faces.getD i ([], [], 0)).2.2) ∈ r.sbPreFaces d := List.mem_map.mpr ⟨i, hi, rfl⟩
    exact hpS _ hf _ (List.mem_map.mpr ⟨e, he, rfl⟩) it hit
  -- the merged face
  have hmerged : faceRC ((r.sbMerged d).1, (r.sbMerged d).2.1, (r.sbPipe d ops).contentOf 0) =
      faceRC ((r.sbPostFace d ops).1, (r.sbPostFace d ops).2.1.map
        (NormStep.applyAll (steps.filter fun x => !x.isStubB)), (r.sbPostFace d ops).2.2) := by
    simp only [faceRC, sbPostFace, Prod.mk.injEq, and_true]
    simp only [Record.faceReading, List.map_cons, List.map_nil, List.reverse_singleton, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    rw [stubsFilter_eq, sbMergedRot_eq hI d h hFS]
    unfold sbReading₀
    simp only [Record.faceReading]
    rw [List.filter_flatten, NormStep.applyAll_flatten]
    show ((r.sbMents d).map fun e => e.filter fun it => decide (it.key ∉ S)).reverse.flatten = _
    unfold sbMents
    simp only [List.map_reverse, List.map_map]
    congr 2
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp]
    refine NormStep.applyAll_filter_stubs S steps hk hs _ fun it hit hkS => hmS it ?_ hkS
    rw [sbMergedRot_eq hI d h hFS]
    unfold sbReading₀
    simp only [Record.faceReading, List.mem_flatten, List.mem_reverse]
    exact ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, hit⟩
  show ((r.sb d).faces.modify (if r.sbI₁ d = 0 ∨ r.sbI₂ d = 0 then 0 else (r.sb d).faces.length - 1)
    fun f => (f.1, f.2.1, (r.sbPipe d ops).contentOf 0)).map faceRC = _
  unfold sbPostMergeFaces facesAfter
  rw [sb_faces]
  by_cases hc : r.sbI₁ d = 0 ∨ r.sbI₂ d = 0
  · simp only [hc, ite_true, List.modify_zero_cons, List.map_cons]
    rw [hmerged, hothers]
  · simp only [hc, ite_false, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rw [modify_append_last]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [hmerged, hothers]

theorem faceRC_getD (L : List (List ℕ × List (List RItem) × ℕ)) (f : ℕ) :
    faceRC (L.getD f ([], [], 0)) = (L.map faceRC).getD f (faceRC ([], [], 0)) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[f]? <;> rfl

/-- **The record after the normal forms without the removals has the diagram of the record after the move.** -/
theorem sbPost_same (hI : RunInv K r) (h : SBShape r d) (hFS : SBFaceShape r d) {σ' : NState}
    (hEq : σ'.Eqv ((treesState (r.sb d).rtrees (r.sbParts d).ny.2.1).dropKeys (r.sbStubKeysM d)))
    (hcS : ∀ c ∈ (treesState (r.sb d).rtrees (r.sbParts d).ny.2.1).cross, c.1 ∉ r.sbStubKeysM d)
    (hkT : ∀ x ∈ r.sbStepsT d, ∀ κ ∈ x.keysOf, κ ∉ r.sbStubKeysM d)
    (hmS : ∀ it ∈ r.sbMergedRot d, it.key ∈ r.sbStubKeysM d → it.side.isSome)
    (hpS : ∀ f ∈ r.sbPreFaces d, ∀ its ∈ f.2.1, ∀ it ∈ its, it.key ∉ r.sbStubKeysM d) :
    Record.SameDiagramM Cat K ((r.sbRX d ops).withState σ'
      (facesAfter (((r.sbStepsT d).filter fun x => !x.isStub).map TStep.step) (r.sbPostMergeFaces d ops)))
      (r.sbF d ops) := by
  set W₁ := (r.sbRX d ops).withState σ'
    (facesAfter (((r.sbStepsT d).filter fun x => !x.isStub).map TStep.step) (r.sbPostMergeFaces d ops)) with hW₁
  have hF : (r.sbF d ops).faces.map faceRC = W₁.faces.map faceRC := sbPost_faces ops hI h hFS hkT hmS hpS
  have hRC : ∀ f, faceRC ((r.sbF d ops).faces.getD f ([], [], 0)) = faceRC (W₁.faces.getD f ([], [], 0)) := by
    intro f; rw [faceRC_getD, faceRC_getD, hF]
  have hlen : (r.sbF d ops).faces.length = W₁.faces.length := by
    have := congrArg List.length hF; simpa using this
  have hread : ∀ f, Record.faceReading ((r.sbF d ops).faces.getD f ([], [], 0)) =
      Record.faceReading (W₁.faces.getD f ([], [], 0)) := fun f => congrArg Prod.fst (hRC f)
  have hcont : ∀ f, Record.faceContent (r.sbF d ops) f = Record.faceContent W₁ f := fun f => by
    have e := congrArg Prod.snd (hRC f); exact e
  have hp' : (r.sbF d ops).program = W₁.program := by
    show _ = (r.sbRX d ops).program; exact (sbRX_program r d ops).symm
  have he' : (r.sbF d ops).exprs = W₁.exprs := by
    show _ = (r.sbRX d ops).exprs; rfl
  have hil : Record.itemLen Cat (r.sbF d ops) = Record.itemLen Cat W₁ := by
    funext q; unfold Record.itemLen; rw [hp']
  have hwords : Record.legWords Cat K (r.sbF d ops) = Record.legWords Cat K W₁ := by
    funext i j; unfold Record.legWords; rw [hp', he']
  have eTW : Record.nodeTagged Cat K W₁ = Record.nodeTagged Cat K (r.sbF d ops) := by
    funext i; unfold Record.nodeTagged Record.exprLegs; rfl
  have hnd : (((r.sb d).rtrees.flatMap RTree.crossT).map Prod.fst).Nodup :=
    (List.nodup_append.mp ((keys_perm_flat _).nodup_iff.mp (Record.sb_keysNodup hI h))).1
  have hcr : ∀ x, x ∈ Record.crossingItems (r.sbF d ops) ↔ x ∈ Record.crossingItems W₁ := by
    intro x
    rw [hW₁, Record.withState_cross]
    show x ∈ (r.sb d).trees.flatMap RTree.crossingsKN ↔ _
    rw [← crossT_kn_flat]
    simp only [List.mem_map]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c, (hEq.1 c).mpr (List.mem_filter.mpr ⟨hc, by simpa using hcS c hc⟩), rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c, (List.mem_filter.mp ((hEq.1 c).mp hc)).1, rfl⟩
  have hrd : ∀ x, x ∈ Record.readoutItems (r.sbF d ops) ↔ x ∈ Record.readoutItems W₁ := by
    intro x
    rw [hW₁, Record.withState_reads]
    exact (hEq.2.1 x).symm
  have hinv : ∀ κ, (Record.crossingInvs (r.sbF d ops)).lookup κ = (Record.crossingInvs W₁).lookup κ := by
    intro κ
    rw [hW₁, Record.withState_invs]
    show ((r.sb d).trees.flatMap RTree.crossingsKI).lookup κ = _
    rw [← crossT_ki_flat]
    exact (lookup_ki_eq hnd κ (fun c hc => (List.mem_filter.mp ((hEq.1 c).mp hc)).1)
      (fun c hc _ => (hEq.1 c).mpr (List.mem_filter.mpr ⟨hc, by simpa using hcS c hc⟩))).symm
  have hAll : ∀ it, it ∈ (r.sbF d ops).allItems ↔ it ∈ W₁.allItems := by
    intro it
    rw [mem_allItems_faces, mem_allItems_faces, hlen]
    simp only [hread]
  have hn : ∀ p, p ∈ Record.itemNodes (r.sbF d ops) ↔ p ∈ Record.itemNodes W₁ := by
    intro p
    unfold Record.itemNodes
    simp only [List.mem_append, List.mem_map, hAll, hcr, hrd]
  refine ⟨hp', hlen, fun f => ?_, fun f => ?_, fun κ p => hcr _, fun κ p d' => hrd _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcont, eTW]
  · unfold Record.readingSlots
    rw [hread, hil]
  · funext κ c
    unfold Record.sideDual
    rw [hinv]
  · intro f _ e _
    unfold Record.markerLeaf Record.legLeaf; rw [hp', he']
  · intro f _ e _
    unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter; rw [hwords]
  · intro f _ e _
    unfold Record.markerAux Record.legAux Record.legLetter; rw [hwords]
  · intro q hq
    exact (sharedLeaf_congr (K := K) (r := W₁) (r' := r.sbF d ops) hp' he' hn q).mp hq

/-- **The runs of the diagram go over from the record after the merge to the record after the shaded bigon.** -/
theorem sbPost_plusRunInvW (hI : RunInv K r) (h : SBShape r d) (hFS : SBFaceShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hcov : r.Covered Cat K) (hRB : Backward (r.sbF d ops).program)
    (hpre : PiecesOK (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits (r.sbPreFaces d))
    (hmerged : ∀ l ∈ r.sbMPreE d, ∃ ps : List (List RItem), l.map (r.sbRR d) = ps.flatten ∧
      ∀ g ∈ ps, g ∈ contourRuns (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits)
    (hsu : StubsUnread (r.sbStepsT d) (r.sbS₀ d).2 (r.sbPreFaces d))
    (hab : Record.AbsentAbove (Cat := Cat) (K := K) (r.sbRX d ops) (r.sbPostMergeFaces d ops)
      (r.sbParts d).sLL.2.length (r.sb d).program.length)
    (hR : PlusRunInvW Cat K (r.sbPostMerge d ops)) : PlusRunInvW Cat K (r.sbF d ops) := by
  obtain ⟨rs, σ', hch, hEq, hl, hkT, hcS, hmS, hpS⟩ :=
    Record.sbPost_fold ops hI h hFS hCat hNew hK hF hcov hRB hpre hmerged hsu hab
  have hW := plusRunInvW_of_links hR hch
  rw [hl] at hW
  exact (sbPost_same ops hI h hFS hEq hcS hkT hmS hpS).plusRunInvWM hW

end Record

end SymPlGH.Paper.Section14Record
