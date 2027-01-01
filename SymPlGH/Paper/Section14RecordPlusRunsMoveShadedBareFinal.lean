module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBareCover

/-!
# The faces after the shaded bigon are covered (Lemma 14.23)

The merged reading after the normal forms is the reading of the merged face after the move
(`Record.sbPost_reading`, `Record.sbF_merged_reading`); since the normal forms keep the letters of the readings, the
merged reading before them has the letters of the ports of the merged content (`Record.sbWX_total`). With the cover of
the merged face before the normal forms (`Record.sbWX_mergedCover`), the normal forms carry the cover of all faces to
the record with the crossings and readout leaves after the move, whose merged face is the merged face after the move
(`Record.sbF_mergedBareCover`). So the record after the move is covered (`Record.sbF_faceCover`), and the cover of the
faces goes over to the record after the shaded bigon (`sbCoverPlus_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record

variable {r : Record} {d : ℕ} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-! ## The merged reading after the normal forms -/

theorem sb_faces_getD_mi : (r.sb d).faces.getD (r.sbMi d) ([], [], 0) = r.sbMerged d := by
  unfold sbMi
  rw [sb_faces]
  by_cases hc : r.sbI₁ d = 0 ∨ r.sbI₂ d = 0
  · have hc' : SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbQ d) = 0 ∨
        SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbP d) = 0 := hc
    simp only [hc', ite_true]
    rfl
  · have hc' : ¬ (SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbQ d) = 0 ∨
        SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbP d) = 0) := hc
    simp only [hc', ite_false, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl

/-- **The reading of the merged face after the move**, when no crossing is removed. -/
theorem sbF_merged_reading (hst : NormStep.stubs (r.sbParts d).steps = []) :
    ((r.sbF d ops).faces.getD (r.sbMi d) ([], [], 0)).2.1 = r.sbMents d := by
  have hlt : r.sbMi d < (r.sb d).faces.length := by have := r.sbMi_lt ops d; rwa [sbF_faces_length] at this
  show (((r.sb d).faces.modify (if r.sbI₁ d = 0 ∨ r.sbI₂ d = 0 then 0 else (r.sb d).faces.length - 1)
    fun f => (f.1, f.2.1, (r.sbPipe d ops).contentOf 0)).getD (r.sbMi d) ([], [], 0)).2.1 = _
  rw [List.getD_eq_getElem _ _ (by rw [List.length_modify]; exact hlt), List.getElem_modify]
  have e : (if r.sbI₁ d = 0 ∨ r.sbI₂ d = 0 then 0 else (r.sb d).faces.length - 1) = r.sbMi d := rfl
  rw [e, if_pos rfl]
  simp only []
  rw [← List.getD_eq_getElem _ ([], [], 0) hlt, sb_faces_getD_mi]
  show (r.sbMents d).map (fun e => e.filter fun it =>
    decide (it.key ∉ (NormStep.stubs (r.sbParts d).steps).map Prod.fst)) = _
  rw [hst]
  simp

/-- **The merged reading after the normal forms.** -/
theorem sbPost_reading :
    ((facesAfter ((r.sbStepsT d).map TStep.step) (r.sbL₀ d ops)).getD (r.sbOtherIdx d).length
      ([], [], 0)).2.1 = r.sbMents d := by
  have hlt : (r.sbOtherIdx d).length < (r.sbL₀ d ops).length := by rw [sbL₀_length]; omega
  unfold facesAfter
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map,
    ← List.getD_eq_getElem _ ([], [], 0) hlt, sbL₀_getD_m, sbStepsT_step]
  simp only [sbMPre, sbMents, List.map_map]
  rfl

/-! ## The letters of the merged reading -/

section Fold

variable {nm : Naming} {D : Type} [Fintype D] [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D}
  {ds : List D} {c e₀ : D} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

theorem sbRX_pre :
    ∃ more, (r.sbRX d ops).program = (treesState (r.sb d).rtrees (r.sbParts d).ny.2.1).ws ++ more := by
  obtain ⟨cc, hcc, -⟩ := sbF_program r d ops
  exact ⟨cc, by rw [sbRX_program, hcc, sb_program]; rfl⟩

/-- **The merged reading before the normal forms has the letters of the ports of the merged content.** -/
theorem sbWX_total (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) (hF : Cat.FlatCat)
    (hS' : StageInv K letters (r.sbF d ops)) (hst : NormStep.stubs (r.sbParts d).steps = [])
    (hab : Record.AbsentAbove (Cat := Cat) (K := K) (r.sbRX d ops) (r.sbL₀ d ops) r.program.length
      (r.sbRX d ops).program.length)
    (hI₀ : Record.StepInvB Cat K (r.sbRX d ops) (treesState (r.sbPreTrees d) (r.sbS₀ d)) (r.sbL₀ d ops)
      (r.sbRX d ops).program.length)
    (hpc : PiecesOK (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits (r.sbL₀ d ops))
    (hu : StubsUnread (r.sbStepsT d) (treesState (r.sbPreTrees d) (r.sbS₀ d)).b (r.sbL₀ d ops))
    {t : List Item} (ht : (r.sbF d ops).exprLegs K ((r.sbPipe d ops).contentOf 0) = some ([], t)) :
    (slotsOf Cat (r.sbWX d ops) (r.sbReading₀ d)).length =
      Cat.pLen (r.sbF d ops).program (Cat.ports (r.sbF d ops).program t) := by
  have hpre := sbRX_pre (r := r) (d := d) ops
  have hl := slotsLength_foldDB hF (r.sbStepsT d) _ _ (r.sbL₀ d ops) (Record.sb_runD h.shape h.run) hpre
    (len_le_of_pre hpre) hab hI₀ (Record.sb_le_sLL h.run) hpc hu (r.sbOtherIdx d).length
  have e₁ : Record.readingSlots Cat ((r.sbRX d ops).withState (treesState (r.sbPreTrees d) (r.sbS₀ d))
      (r.sbL₀ d ops)) (r.sbOtherIdx d).length = slotsOf Cat (r.sbWX d ops) (r.sbReading₀ d) :=
    Record.readingSlots_sbWX_m ops
  have eI : Record.itemLen Cat ((r.sbRX d ops).withState (treesState (r.sbPreTrees d) (r.sbS₀ d))
      (facesAfter ((r.sbStepsT d).map TStep.step) (r.sbL₀ d ops))) = Record.itemLen Cat (r.sbF d ops) := by
    funext q; unfold Record.itemLen; rw [show ((r.sbRX d ops).withState (treesState (r.sbPreTrees d) (r.sbS₀ d))
      (facesAfter ((r.sbStepsT d).map TStep.step) (r.sbL₀ d ops))).program = (r.sbF d ops).program from
      sbRX_program r d ops]
  have e₂ : Record.readingSlots Cat ((r.sbRX d ops).withState (treesState (r.sbPreTrees d) (r.sbS₀ d))
      (facesAfter ((r.sbStepsT d).map TStep.step) (r.sbL₀ d ops))) (r.sbOtherIdx d).length =
      Record.readingSlots Cat (r.sbF d ops) (r.sbMi d) := by
    rw [readingSlots_eq, readingSlots_eq]
    unfold Record.faceReading slotsOf
    rw [eI]
    have hr₁ : ((facesAfter ((r.sbStepsT d).map TStep.step) (r.sbL₀ d ops)).getD (r.sbOtherIdx d).length
      ([], [], 0)).2.1 = r.sbMents d := sbPost_reading ops
    have hr₂ := sbF_merged_reading ops hst
    show (((facesAfter ((r.sbStepsT d).map TStep.step) (r.sbL₀ d ops)).getD (r.sbOtherIdx d).length
      ([], [], 0)).2.1.reverse.flatten.flatMap _) = (((r.sbF d ops).faces.getD (r.sbMi d) ([], [], 0)).2.1.reverse.flatten.flatMap _)
    rw [hr₁, hr₂]
  rw [e₁, e₂] at hl
  rw [← hl]
  exact (Record.pLen_faceTarget (Cat := Cat) hS' (r.sbMi_lt ops d) (by rw [sbF_faceContent_mi]; exact ht)).symm

end Fold

/-! ## The bare merged face -/

section Bare

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {nm : Naming} {D : Type} [Fintype D] [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D}
  {ds : List D} {c e₀ : D}

/-- **The merged face after the shaded bigon is covered when one old content is taken by no step and no last step is
made.** -/
theorem sbF_mergedBareCover (h : SbAt Kt K letters decs PM r d nm e st ds c e₀)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r)
    (hb : Record.SbMergedBare Cat K r d (r.sbF d ops) ((r.sbPipe d ops).contentOf 0)) :
    FaceCoverAt (Cat := Cat) (K := K) (r.sbF d ops) (r.sbMi d) := by
  obtain ⟨hI', -, hG⟩ := h.runInv hK hdim PL ops hrot M hbl
  have hS' : StageInv K letters (r.sbF d ops) := hI'.stageInv hG.on
  have hI := h.run
  have hFS := h.faceShape
  have hsh := h.shape
  have hRB : Backward (r.sbF d ops).program := hI'.backward
  obtain ⟨hst, hsI, hr₂, x₁, x₂, a₁, a₂, t₁, t₂, b₁, b₂, X₁, X₂, sa₁, sa₂, hz', r₁, r₂, hk⟩ :=
    Record.sbBare_unstepped (Cat := Cat) ops hCat hK hI h.on h.forms hFS hP.covered (hWL _) (hOW _) hS'.typed hb
  have hrot₁ : (a₁, b₁) = (x₁, t₁) → r.sbRot₁ d = [] := fun e => List.map_eq_nil_iff.mp (r₁ e)
  have hrot₂ : (a₂, b₂) = (x₂, t₂) → r.sbRot₂ d = [] := fun e => List.map_eq_nil_iff.mp (r₂ e)
  have hL : (r.sbParts d).sLL.1 = none := by
    rcases hk with ⟨-, hL⟩ | e
    · exact hL
    · exact sb_sLL_none_bare (sb_J_items hI hFS h.R₂ (hrot₂ e)) hsI
  have hz := hz' hL
  have hxg := sb_xg_nil hsI hL
  have hparts := sbReading₀_parts hI hFS
  -- the two parts of the merged reading
  obtain ⟨X, Y, hsplit, hX, hY⟩ : ∃ X Y : List RItem, r.sbReading₀ d = X ++ Y ∧
      ((a₂, b₂) = (x₂, t₂) → X = (Record.faceReading (r.sbF₂ d)).map (r.sbRR d)) ∧
      ((a₁, b₁) = (x₁, t₁) → Y = (Record.faceReading (r.sbF₁ d)).map (r.sbRR d)) := by
    by_cases e₂ : (a₂, b₂) = (x₂, t₂)
    · refine ⟨(Record.faceReading (r.sbF₂ d)).map (r.sbRR d), (r.sbParts d).yg.ritems.map (r.sbRR d) ++
        ((r.sbPart₁ d).map (r.sbRR d) ++ ((r.sbParts d).xg.ritems.map (r.sbRR d) ++ (r.sbRest₂ d).map (r.sbRR d))),
        ?_, fun _ => rfl, fun e₁ => ?_⟩
      · rw [hparts, sbPart₂_eq hI hFS (hrot₂ e₂) hr₂]
      · have hyg := sb_yg_nil (sb_J_items hI hFS h.R₂ (hrot₂ e₂)) (sb_I_items hI hFS h.R₁ (hrot₁ e₁))
        rw [hyg, hxg, hr₂, sbPart₁_eq hI hFS (hrot₁ e₁)]
        simp
    · have e₁ : (a₁, b₁) = (x₁, t₁) := by
        rcases hk with ⟨e, -⟩ | e
        · exact e
        · exact absurd e e₂
      refine ⟨(r.sbPart₂ d).map (r.sbRR d) ++ (r.sbParts d).yg.ritems.map (r.sbRR d),
        (Record.faceReading (r.sbF₁ d)).map (r.sbRR d), ?_, fun e => absurd e e₂, fun _ => rfl⟩
      rw [hparts, hxg, hr₂, sbPart₁_eq hI hFS (hrot₁ e₁)]
      simp
  have hone : (a₁, b₁) = (x₁, t₁) ∨ (a₂, b₂) = (x₂, t₂) := by
    rcases hk with ⟨e, -⟩ | e
    · exact .inl e
    · exact .inr e
  -- the leaves of the merged content read renamed old ports
  have hext : r.Extends (r.sbF d ops) := Record.sb_extends_sbF (Cat := Cat) ops hI h.forms hFS
  have hgrow : Record.ProgGrow r (r.sbR d ops) := ⟨hext.program, rfl, rfl, rfl, rfl, rfl⟩
  have hextR : r.Extends (r.sbR d ops) := hgrow.extends
  have E : Record.ExtOK Cat K r (r.sbR d ops) := ⟨hCat, hNew, hK, hI.growInv, hP.covered, hgrow⟩
  have hpRF := sbR_program_eq r d ops
  have hon := itemsOn_of_wellTyped hI.typed
  have hPE : Cat.ProgExt r.program (r.sbF d ops).program := progExt_of_extends Cat hCat hI.backward hext
  have eσ : extRen Cat r (r.sbF d ops) = extRen Cat r (r.sbR d ops) := by unfold extRen; rw [hpRF]
  have hE : ∃ a, Cat.emptyAddr (r.sbF d ops).program = extRen Cat r (r.sbR d ops) a :=
    ⟨Cat.emptyAddr r.program, by rw [← eσ]; exact (PlusCatalogue.plusRen_emptyAddr Cat hPE.flat).symm⟩
  have lv : ∀ (cc : ℕ) (x a : CExpr P.R.signature) (t b : List Item), cc < r.exprs.length →
      Record.ExpAt Cat K (r.sbF d ops) cc x t →
      Relation.ReflTransGen (SbRot Cat (r.sbF d ops).program) (x, t) (a, b) →
      LeavesIn (Cat.plusProgram (r.sbF d ops).program) (extRen Cat r (r.sbR d ops)) a := by
    intro cc x a t b hcc hx hs
    have hxR : Record.nodeTagged Cat K (r.sbR d ops) cc = x := by
      rw [nodeTagged_extend hCat hK hI hP.covered hextR hcc, ← eσ, ← nodeTagged_extend hCat hK hI hP.covered hext hcc]
      exact nodeTagged_of_expAt hx
    have hx₀ : LeavesIn (r.sbF d ops).program (extRen Cat r (r.sbR d ops)) x := by
      rw [← hxR, nodeTagged_extend hCat hK hI hP.covered hextR hcc]
      exact (leavesIn_renameP E.ren _).congr_ws
    have hl : r.exprLegs K cc = some ([], t) := by
      rw [← exprLegs_extend hK hext hI.backward hI.exprsBelow hon cc hcc]; exact hx.2
    have hin : ∀ it ∈ t, it.InProgram r.program := fun it hit =>
      Record.exprLegs_inProgram K r hI.typed cc ([], t) hl it (List.mem_append_right _ hit)
    have ht₀ : wordPortsIn (extRen Cat r (r.sbR d ops)) (Cat.ports (r.sbF d ops).program t) := by
      intro p hp
      rw [PlusCatalogue.ports_ren hPE t hin] at hp
      obtain ⟨p₀, -, rfl⟩ := List.mem_map.mp hp
      exact ⟨p₀.1, by rw [← eσ]; rfl⟩
    exact (SbRots.leavesIn hE hs hx₀ ht₀).1.congr_ws
  have hm₁ := sbF₁_mem hFS
  have hm₂ := sbF₂_mem hFS
  have lt₁ : (r.sbF₁ d).2.2 < r.exprs.length := by
    obtain ⟨g, hg, hgn⟩ := h.forms.2 _ hm₁; rw [← hgn]; exact (h.forms.1 g hg).1
  have lt₂ : (r.sbF₂ d).2.2 < r.exprs.length := by
    obtain ⟨g, hg, hgn⟩ := h.forms.2 _ hm₂; rw [← hgn]; exact (h.forms.1 g hg).1
  have hab := sbWX_absentAbove ops hI h.forms hFS hCat hNew hK hF hP.covered hRB (nodeTagged_of_expAt hz)
    (lv _ x₁ a₁ t₁ b₁ lt₁ X₁ sa₁) (lv _ x₂ a₂ t₂ b₂ lt₂ X₂ sa₂)
  have hI₀ := sbWX_stepInv ops hI hsh hFS hCat hNew hK hF hP.covered hRB hab
  have hpc : PiecesOK (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits (r.sbL₀ d ops) := by
    intro f hf its hits
    rcases List.mem_append.mp hf with hf | hf
    · exact h.preFaces_pieces f hf its hits
    · rw [List.mem_singleton] at hf
      subst hf
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hits
      obtain ⟨ps, hps, hg⟩ := h.merged_pieces l hl
      exact ⟨ps, hps, hg⟩
  have hu : StubsUnread (r.sbStepsT d) (treesState (r.sbPreTrees d) (r.sbS₀ d)).b (r.sbL₀ d ops) := by
    intro key p inv hmem
    exfalso
    have h₁ : NormStep.stub key p inv ∈ (r.sbParts d).steps := by
      rw [← sbStepsT_step]; exact List.mem_map_of_mem (f := TStep.step) hmem
    have h₂ : (key, p, inv) ∈ NormStep.stubs (r.sbParts d).steps := List.mem_filterMap.mpr ⟨_, h₁, rfl⟩
    rw [hst] at h₂; cases h₂
  have htot := sbWX_total ops h hF hS' hst hab hI₀ hpc hu hz.2
  have hcov₀ : FaceCover Cat K (r.sbWX d ops) := by
    refine (faceCover_iff_at _).mpr fun f hf => ?_
    have hf' : f < (r.sbOtherIdx d).length + 1 := by rw [← sbL₀_length r d ops]; exact hf
    by_cases hfm : f < (r.sbOtherIdx d).length
    · exact sbWX_preCover ops hI hsh h.forms hFS hCat hNew hK hP hFC f hfm
    · obtain rfl : f = (r.sbOtherIdx d).length := by omega
      exact sbWX_mergedCover ops hI hsh h.forms hFS hCat hNew hK hP hFC X₁ X₂ sa₁ sa₂ hz hone hsplit hX hY htot
  -- the normal forms
  have hpre := sbRX_pre (r := r) (d := d) ops
  obtain ⟨σ', hEq, -, hcovE⟩ := faceCover_foldDB hF (r.sbStepsT d) _ _ (r.sbL₀ d ops) (Record.sb_runD hsh hI) hpre
    (len_le_of_pre hpre) hab hI₀ (Record.sb_le_sLL hI) hpc hu hcov₀
  set W₁ := (r.sbRX d ops).withState σ' (facesAfter ((r.sbStepsT d).map TStep.step) (r.sbL₀ d ops)) with hW₁
  -- the trees after the move
  have hnd : (((r.sb d).rtrees.flatMap RTree.crossT).map Prod.fst).Nodup :=
    (List.nodup_append.mp ((keys_perm_flat _).nodup_iff.mp (Record.sb_keysNodup hI hsh))).1
  have hcr : ∀ x, x ∈ Record.crossingItems W₁ ↔ x ∈ Record.crossingItems (r.sbF d ops) := by
    intro x
    rw [hW₁, Record.withState_cross]
    show _ ↔ x ∈ (r.sb d).trees.flatMap RTree.crossingsKN
    rw [← crossT_kn_flat]
    simp only [List.mem_map]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨c, (hEq.1 c).mp hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩; exact ⟨c, (hEq.1 c).mpr hc, rfl⟩
  have hrd : ∀ x, x ∈ Record.readoutItems W₁ ↔ x ∈ Record.readoutItems (r.sbF d ops) := by
    intro x
    rw [hW₁, Record.withState_reads]
    exact hEq.2.1 x
  have hinv : ∀ κ, (Record.crossingInvs (r.sbF d ops)).lookup κ = (Record.crossingInvs W₁).lookup κ := by
    intro κ
    rw [hW₁, Record.withState_invs]
    show ((r.sb d).trees.flatMap RTree.crossingsKI).lookup κ = _
    rw [← crossT_ki_flat]
    exact (lookup_ki_eq hnd κ (fun c hc => (hEq.1 c).mp hc) (fun c hc _ => (hEq.1 c).mpr hc)).symm
  have hsd : ∀ κ c, Record.sideDual (r.sbF d ops) κ c = Record.sideDual W₁ κ c := by
    intro κ c; unfold Record.sideDual; rw [hinv]
  have hlt : (r.sbOtherIdx d).length < W₁.faces.length := by
    show (r.sbOtherIdx d).length < (facesAfter _ (r.sbL₀ d ops)).length
    unfold facesAfter; rw [List.length_map, sbL₀_length]; omega
  have hcW : Record.faceContent W₁ (r.sbOtherIdx d).length = (r.sbPipe d ops).contentOf 0 := by
    have hlt' : (r.sbOtherIdx d).length < (r.sbL₀ d ops).length := by rw [sbL₀_length]; omega
    unfold Record.faceContent
    show ((facesAfter ((r.sbStepsT d).map TStep.step) (r.sbL₀ d ops)).getD (r.sbOtherIdx d).length
      ([], [], 0)).2.2 = _
    unfold facesAfter
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt'), List.getElem_map,
      ← List.getD_eq_getElem _ ([], [], 0) hlt', sbL₀_getD_m]
    rfl
  have eTW : Record.nodeTagged Cat K W₁ = Record.nodeTagged Cat K (r.sbF d ops) := by
    funext i; unfold Record.nodeTagged Record.exprLegs; rfl
  have eLW : W₁.exprLegs K = (r.sbF d ops).exprLegs K := by
    funext i; unfold Record.exprLegs; rfl
  refine faceCoverAt_ofFace (r := W₁) (r' := r.sbF d ops) (sbRX_program r d ops).symm (r.sbMi_lt ops d) hlt ?_ ?_ ?_
    ?_ hcovE
  · rw [sbF_merged_reading ops hst]
    exact (sbPost_reading ops).symm
  · rw [hcW, eTW, sbF_faceContent_mi]
  · rw [hcW, eLW, sbF_faceContent_mi]
  · intro q κ c' sd hs _
    obtain ⟨h1, p', h2, h3⟩ := hs
    refine ⟨?_, p', ?_, ?_⟩
    · rcases h1 with ⟨p'', hm, hlt⟩ | ⟨p'', dd, hm, hd⟩
      · exact .inl ⟨p'', (hcr _).mp hm, hlt⟩
      · exact .inr ⟨p'', dd, (hrd _).mp hm, hd⟩
    · rcases h2 with hm | ⟨dd, hm⟩
      · exact .inl ((hcr _).mp hm)
      · exact .inr ⟨dd, (hrd _).mp hm⟩
    · rw [hsd]; exact h3

/-- **The record after the shaded bigon is covered** (Lemma 14.23). -/
theorem sbF_faceCover (h : SbAt Kt K letters decs PM r d nm e st ds c e₀)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) (hP' : PlusInv Cat K (r.sbF d ops)) :
    FaceCover Cat K (r.sbF d ops) :=
  Record.sbF_faceCover_of h ops hrot hdim PL M hbl hCat hNew hK hF hWL hOW hP hFC hP'
    (fun hb => sbF_mergedBareCover h ops hrot hdim PL M hbl hCat hNew hK hF hWL hOW hP hFC hb)

end Bare

end Record

/-- **The cover of the faces goes over to the record after the shaded bigon** (Lemma 14.23). -/
theorem sbCoverPlus_holds {Pd : PlusData} (Cat : PlusCatalogue Pd) (Kt : OpenKit) (K : RecordKit) (letters : List ℕ)
    (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) :
    SbCoverPlus Cat Kt K letters decs PM ops := by
  intro hrot _ hdim PL MC hbank Dt _ _ st r nm d facts hA hF hCat hNew hK hWL hOW _ hP hFC hP'
  obtain ⟨e, ds, c, e₀, h⟩ := sbAt_of_sbFacts facts hA
  exact Record.sbF_faceCover h ops hrot hdim PL MC hbank hCat hNew hK hF hWL hOW hP hFC hP'

end SymPlGH.Paper.Section14Record
