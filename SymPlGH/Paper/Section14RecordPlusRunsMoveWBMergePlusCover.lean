module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFaceCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCovered
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeShapes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMoveCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCloseForms
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageKeyed
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvForms
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeOp
public import SymPlGH.Paper.Section14RecordFormCodesTargets
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeExpOK
public import SymPlGH.Paper.Section14RecordRotSidesStageWBMerge
public import SymPlGH.Paper.Section14RecordPlusRunsFormRotateAt

/-!
# The merge keeps the invariant of the expansion and the cover of the faces (Theorem 14.10, Lemma 14.23)

`Record.mergeCloseRoot_plusCover`: the merge with the dead root closed keeps the invariant of the expansion
(`PlusInv`: the runs, the cover by the catalogue, the runs of the stored forms) and the cover of the faces
(`FaceCover`), from the runs and the forms after it, the cover (`Record.mergeCloseRoot_covered`) and the faces
(`faceCover_mergeCloseRoot`). The runs of the stored forms after the merge pass through the closing of a dead root
(`Record.formsRun_mergeCloseRoot`), the items after the merge naming its trees (`Record.mergeOp_itemsOfTrees`).
`wbMergePlusCover_mergeCloseRoot`: so the merge of a term on records keeps both
(`WBMergePlusCover`), the shapes of the merge holding after the visit (`wbMerge_shapes`) and its record keeping the
invariants of the stages (`wbMergeSpec_mergeCloseRoot`). `wbMergePlusCover_mergeCloseRoot_forms`: the same with the
runs of the stored forms after the merge obtained (`Record.formsRun_mergeOp`), from the runs through the rotation maps
and the gathering maps at the record after the merge.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The merge with the dead root closed keeps the invariant of the expansion and the cover of the faces**, given
its runs and the runs of its stored forms. -/
theorem Record.mergeCloseRoot_plusCover (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r₀ : Record} {i : ℕ} {vis : Bool}
    (hl : Cat.WordsListed r₀.program) (hold : Cat.OldWords r₀.program) (hFc : Cat.FlatCat) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hrc : Cat.RotCovered K ops) (hgc : Cat.GatherCovered K ops)
    (hS : StageInv K letters r₀) (hFs : r₀.FormsSound K Kt) (hsh : MergeContentShape r₀ i vis)
    (ht : MergeTreeShape r₀ i vis) (hSR : StageInv K letters (r₀.mergeCloseRoot ops i vis))
    (hP : PlusInv Cat K r₀ ∧ FaceCover Cat K r₀)
    (hruns : PlusRunInvW Cat K (r₀.mergeCloseRoot ops i vis))
    (hforms : Record.FormsRun Cat K (r₀.mergeCloseRoot ops i vis)) :
    PlusInv Cat K (r₀.mergeCloseRoot ops i vis) ∧ FaceCover Cat K (r₀.mergeCloseRoot ops i vis) :=
  ⟨⟨hruns, Record.mergeCloseRoot_covered ops hCat hK hrc hgc hbl hS hsh hP.1.covered, hforms⟩,
    faceCover_mergeCloseRoot hdim PL ops M hbl hl hold hFc hCat hNew hK hS hFs hP.1.covered hsh ht hSR hP.2⟩


/-- **The runs of the stored forms after the merge with the dead root closed**, from those after the merge: at a dead
root the closing of the root keeps them (`Record.formsRun_rootCloseOp`), the content of the merged face standing
at no occurrence of a shared leaf. -/
theorem Record.formsRun_mergeCloseRoot (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r₀ : Record} {i : ℕ} {vis : Bool}
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hrc : Cat.RotCovered K ops) (hgc : Cat.GatherCovered K ops)
    (hS : StageInv K letters r₀) (hFs : r₀.FormsSound K Kt) (hsh : MergeContentShape r₀ i vis)
    (ht : MergeTreeShape r₀ i vis) (hSR : StageInv K letters (r₀.mergeCloseRoot ops i vis))
    (hcov : r₀.Covered Cat K) (hruns : PlusRunInvW Cat K (r₀.mergeCloseRoot ops i vis))
    (hfM : Record.FormsRun Cat K (r₀.mergeOp i vis ops)) :
    Record.FormsRun Cat K (r₀.mergeCloseRoot ops i vis) := by
  by_cases hdead : ∃ ρ, r₀.mgRoot i vis = some ρ ∧ ((r₀.mgTreeX i).dropAt true (r₀.mgKzN i)).leaves = 0
  · obtain ⟨ρ, hρ, hd⟩ := hdead
    have hZ := Record.mergeCloseRoot_dead r₀ ops i vis hρ hd
    obtain ⟨g, -⟩ := Record.mergeOp_gstate hK hdim PL ops hrot M hbl hS hFs hsh
    obtain ⟨fm, hfr, -, -, -, -⟩ := Record.mergeOp_faceRot hK hdim PL ops M hbl hS hFs hsh
    obtain ⟨hIT, hsubr⟩ := Record.mergeOp_itemsOfTrees hK hdim PL ops M hbl hS hFs hsh ht
    obtain ⟨hTb, -, hkM, -⟩ := Record.mergeOp_stageTrees hK hdim PL ops M hbl hS hFs hsh ht
    obtain ⟨hvm, hvt⟩ := Record.mergeOp_vertex_kz hK hdim PL ops M hbl hS hFs hsh ht
    set Mr := r₀.mergeOp i vis ops with hMr
    set jB := (if r₀.faceIdx i < r₀.faceIdx (r₀.graph.mgKz i) then r₀.faceIdx (r₀.graph.mgKz i) - 1
      else r₀.faceIdx (r₀.graph.mgKz i)) with hjB
    set v := rankBelow (ubKeep r₀.graph i) (r₀.graph.mgKz i) with hv
    set ρ' : ℕ × ℕ × Bool := (ρ.1, ρ.2.1, r₀.itemInv ⟨ρ.1, some true, ρ.2.1⟩) with hρ'
    set pos := (itemsString r₀.program ((r₀.mgU i).map r₀.itemPair)).length with hpos
    have hlen : r₀.program.length ≤ Mr.program.length := by
      obtain ⟨more, hm⟩ := (mergeOp_extends K ops hS i vis).1
      rw [hm, List.length_append]; omega
    have hkeys : ((r₀.mgTreeX i).dropAt (r₀.mgRoot i vis).isSome (r₀.mgKzN i)).keys = [ρ.1] := by
      rw [hρ]; exact (ht.dead ρ hρ hd).1
    have hvk : ∀ w ∈ Mr.vertexTrees, w.1 = v → ∀ k ∈ w.2.keys, k = ρ'.1 := by
      intro w hw hw1 k hk'
      rw [hvt w hw hw1, hkeys] at hk'
      exact List.mem_singleton.mp hk'
    -- the near side of the root names its crossing after the merge
    have hjBl : jB < Mr.faces.length := hfr.face
    have hrB := (Record.mergeOp_face_at hK hdim PL ops M hbl hS hFs hsh hjBl).1 rfl
    have hroot : rootItems (r₀.mgRoot i vis) = [(RItem.mk ρ.1 (some false) ρ.2.1)] := by rw [hρ]; rfl
    have hitem : (RItem.mk ρ.1 (some false) ρ.2.1) ∈ Mr.allItems := by
      refine mem_allItems_of_reading_mg (List.getElem_mem hjBl) ?_
      rw [hrB, hroot]; simp
    have hc : (ρ'.1, ρ'.2.1) ∈ Record.crossingItems Mr := by
      obtain ⟨u, hu, hiu⟩ := List.mem_flatMap.mp (hIT _ hitem)
      exact List.mem_flatMap.mpr ⟨u, hu, (RTree.ritems_node_mem u hiu).1 rfl⟩
    -- the contents after the merge
    have hcl : ∀ f ∈ Mr.faces, ∃ tgt, Mr.exprLegs K f.2.2 = some ([], tgt) := by
      intro f hf
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
      by_cases hjj : j = jB
      · subst hjj
        obtain ⟨src, tgt, hln, -⟩ := g.formItems fm hfr.mem
        have hfn : fm.node = Mr.contentOf jB := by simpa using List.find?_some hfr.form
        refine ⟨tgt, ?_⟩
        have e : (Mr.faces[jB]'hj).2.2 = Mr.contentOf jB := by
          unfold Record.contentOf; rw [List.getD_eq_getElem _ _ hj]
        rw [e, ← hfn]; exact hln
      · obtain ⟨hj', -, -, e2⟩ := Record.mergeOp_face_skip hK hdim PL ops M hbl hS hFs hsh hj hjj
        obtain ⟨its, hits, -⟩ := hS.contentItems _ (List.getElem_mem hj')
        refine ⟨its.flatten, ?_⟩
        have hextM : r₀.Extends Mr := ⟨(mergeOp_extends K ops hS i vis).1, (mergeOp_extends K ops hS i vis).2⟩
        rw [e2, exprLegs_extend hK hextM
          hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ (Record.exprLegs_lt hits), hits]
    have hcu : ∀ f < Mr.faces.length, f ≠ jB → Record.faceContent Mr f ≠ Record.faceContent Mr jB :=
      fun f hf hne => contents_ne g.contentsFree.1 hf hjBl hne
    have hTR : (Mr.rootCloseOp jB pos v ρ').WellTyped K := by rw [← hZ]; exact hSR.typed
    have hshNo : ∀ q, Record.SharedLeaf K (Mr.rootCloseOp jB pos v ρ') q → ∀ p' x,
        ¬ OccLetter (Cat.plusProgram (Mr.rootCloseOp jB pos v ρ').program)
          (Record.nodeTagged Cat K (Mr.rootCloseOp jB pos v ρ') (Mr.exprs.length + 1))
          (Cat.flatAddr (Mr.rootCloseOp jB pos v ρ').program q) p' x := by
      intro q hq p' x hx
      have hshape := Record.mgClose_eq Mr hfr.form pos ρ'.2.1 (!ρ'.2.2)
      have hql : q < (Mr.rootCloseOp jB pos v ρ').program.length := by
        obtain ⟨⟨c, o, hco, -⟩, -⟩ := hq
        by_contra hn
        rw [List.getD_eq_default _ _ (by omega)] at hco; cases hco
      have hfl : jB < (Mr.rootCloseOp jB pos v ρ').faces.length := by
        rw [rootCloseOp_faces_length]; exact hjBl
      have hfc : Record.faceContent (Mr.rootCloseOp jB pos v ρ') jB = Mr.exprs.length + 1 := by
        unfold Record.faceContent
        show (((Mr.mgClose jB pos ρ'.2.1 (!ρ'.2.2)).faces.map fun f =>
          (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ ρ'.1)), f.2.2)).getD jB ([], [], 0)).2.2 = _
        rw [hshape]
        simp only
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_modify,
          List.getElem?_eq_getElem hjBl]
        simp
      rw [hZ] at hruns
      exact hruns.sharedNoOcc q hql hq p' (.content jB x) ⟨hfl, by rw [hfc]; exact hx⟩
    rw [hZ]
    exact Record.formsRun_rootCloseOp (hWL _) (hOW _) hCat hK hNew g.old.backward g.old.typed g.old.below
      g.exprBackward (Record.mergeOp_covered ops hCat hK hrc hgc hbl hS hsh hcov) hTb
      (fun it h => lt_of_lt_of_le (allItems_node_lt_mg hS it (hsubr it h)) hlen) hIT g.formItems hcl hjBl hfr.form
      hvk hkM hc hcu hTR hshNo hfM
  · rw [Record.mergeCloseRoot_live r₀ ops i vis fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩]
    exact hfM

end Record


section Spec

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}

/-- **The merge of a term on records keeps the invariant of the expansion and the cover of the faces**, when the
merge with the dead root closed keeps the runs and the merge keeps the runs of the stored forms, at the shapes of the
merge. -/
theorem wbMergePlusCover_mergeCloseRoot
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot₀ : ops₀.rotInv = true) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hrc : Cat.RotCovered K ops₀) (hgc : Cat.GatherCovered K ops₀)
    (hruns : ∀ (r : Record) (i : ℕ) (vis : Bool), StageInv K letters r → r.FormsSound K Kt →
      MergeContentShape r i vis → MergeTreeShape r i vis → StageInv K letters (r.mergeCloseRoot ops₀ i vis) →
      PlusInv Cat K r ∧ FaceCover Cat K r → PlusRunInvW Cat K (r.mergeCloseRoot ops₀ i vis))
    (hforms : ∀ (r : Record) (i : ℕ) (vis : Bool), StageInv K letters r → r.FormsSound K Kt →
      MergeContentShape r i vis → MergeTreeShape r i vis →
      PlusInv Cat K r ∧ FaceCover Cat K r → Record.FormsRun Cat K (r.mergeOp i vis ops₀)) :
    WBMergePlusCover Cat Kt K letters decs PM vac (fun s => s.strip.clean₃ Kt) (wbVisitOutShape Kt vac)
      (fun vis r i => r.mergeCloseRoot ops₀ i vis) := by
  intro hF hCat hNew laws wl ops hrot hmc hK hbl Dt _ _ st r nm e ds c d τ hu hcl hp spot hoi h hexp hD hS hFs hT vis
    hvo hq _ hP
  obtain ⟨hsh, ht⟩ := wbMerge_shapes laws wl st r nm e ds c d τ hp hoi h hexp hD hS vis hvo
  obtain ⟨-, -, -, hSR, -⟩ := wbMergeSpec_mergeCloseRoot (decs := decs) (PM := PM) ops₀ hrot₀ laws wl ops hrot hmc
    hK hbl st r nm e ds c d τ hu hcl hp spot hoi h hexp hD hS hFs vis hvo hq
  exact Record.mergeCloseRoot_plusCover hD.1 ⟨laws.magic, laws.mate⟩ ops₀ hmc hbl (hWL _) (hOW _) hF hCat hNew hK
    hrc hgc hS hFs hsh ht hSR hP (hruns r _ vis hS hFs hsh ht hSR hP)
    (Record.formsRun_mergeCloseRoot hD.1 ⟨laws.magic, laws.mate⟩ ops₀ hrot₀ hmc hbl hWL hOW hCat hNew hK hrc hgc hS hFs
      hsh ht hSR hP.1.covered (hruns r _ vis hS hFs hsh ht hSR hP) (hforms r _ vis hS hFs hsh ht hP))

/-- **The target items of the maps of the stored forms are nodes of the program**, at a record between the stages of
a move whose expressions have the shape for their targets. -/
theorem Record.mapTgtNodes_of_stage {K : RecordKit} {letters : List ℕ} {r : Record} (hi : StageInv K letters r)
    (hs : ExprsTgtShape r.exprs) : Record.MapTgtNodes K r := by
  intro fm hfm src tgt hl
  have hnt : ∀ e, r.exprs[fm.map]? = some e → e.isTransport = false := by
    intro e he
    cases ht : e.isTransport
    · rfl
    · have h1 := hs.transports _ e he ht
      obtain ⟨e', he', hm⟩ := List.mem_flatMap.mp h1
      exact absurd (List.mem_flatMap.mpr ⟨e', he', ENode.mem_argRefs_of_sideRefs hm⟩) (hi.mapsFree fm hfm.1).1
  have hn := exprLegs_tgt_nodeItems hi.exprLinear hs fm.map hnt src tgt hl
  obtain ⟨src', tgt', hl', -, -, hin⟩ := hi.typed fm.map (Record.exprLegs_lt hl)
  rw [hl] at hl'
  simp only [Option.some.injEq, Prod.mk.injEq] at hl'
  obtain ⟨rfl, rfl⟩ := hl'
  intro it hit
  obtain ⟨p, b, rfl⟩ := hn it hit
  have := hin _ (List.mem_append_right _ hit)
  simpa [itemIsNode, Item.InProgram] using this

/-- **The merge of a term on records keeps the invariant of the expansion and the cover of the faces**, when the
merge with the dead root closed keeps the runs and, at the record after the merge, the runs pass through the
gathering maps (the target items of the maps of the stored forms are nodes of the program,
`Record.mapTgtNodes_of_stage`). The runs through the rotation maps after the merge hold there
(`Record.rotRunsAt_holds`, the merge keeping the sides of the rotation maps, `Record.mergeOp_rotSides`), so the runs of
the stored forms after the merge follow (`Record.formsRun_mergeOp`), no shared leaf occurring in the merged content
(`Record.noShOcc_mergeOp`). -/
theorem wbMergePlusCover_mergeCloseRoot_forms
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot₀ : ops₀.rotInv = true) (htr : Cat.TransColour) (hWL : ∀ ws, Cat.WordsListed ws)
    (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops₀) (hgc : Cat.GatherCovered K ops₀)
    (hruns : ∀ (r : Record) (i : ℕ) (vis : Bool), StageInv K letters r → r.FormsSound K Kt →
      MergeContentShape r i vis → MergeTreeShape r i vis → StageInv K letters (r.mergeCloseRoot ops₀ i vis) →
      PlusInv Cat K r ∧ FaceCover Cat K r → PlusRunInvW Cat K (r.mergeCloseRoot ops₀ i vis))
    (hLS : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    (hGA : ∀ (r : Record) (i : ℕ) (vis : Bool), StageInv K letters r → r.FormsSound K Kt →
      MergeContentShape r i vis → MergeTreeShape r i vis → PlusInv Cat K r ∧ FaceCover Cat K r →
      Record.GatherRunsAt Cat K (r.mergeOp i vis ops₀)) :
    WBMergePlusCover Cat Kt K letters decs PM vac (fun s => s.strip.clean₃ Kt) (wbVisitOutShape Kt vac)
      (fun vis r i => r.mergeCloseRoot ops₀ i vis) := by
  intro hF hCat hNew laws wl ops hrot hmc hK hbl Dt _ _ st r nm e ds c d τ hu hcl hp spot hoi h hexp hD hS hFs hT vis
    hvo hq hrs hP
  obtain ⟨hsh, ht⟩ := wbMerge_shapes laws wl st r nm e ds c d τ hp hoi h hexp hD hS vis hvo
  obtain ⟨-, -, -, hSR, -⟩ := wbMergeSpec_mergeCloseRoot (decs := decs) (PM := PM) ops₀ hrot₀ laws wl ops hrot hmc
    hK hbl st r nm e ds c d τ hu hcl hp spot hoi h hexp hD hS hFs vis hvo hq
  have hR := hruns r _ vis hS hFs hsh ht hSR hP
  have hRA : Record.RotRunsAt Cat K (r.mergeOp (e d).val vis ops₀) :=
    Record.rotRunsAt_holds
      ⟨Record.expOK_mergeOp hK hD.1 ⟨laws.magic, laws.mate⟩ ops₀ hrot₀ hmc hbl hWL hOW hCat hrc hgc hS hFs hsh
        hP.1.covered,
       fun q hq _ => Record.mergeOp_flatWord_pos hK hD.1 ⟨laws.magic, laws.mate⟩ ops₀ hrot₀ hmc hbl hLS hS hFs hsh q hq⟩
      htr (Record.mergeOp_rotSides ops₀ hrot₀ hS hrs _ vis) hnil happ
  have hNS := Record.noShOcc_mergeOp hD.1 ⟨laws.magic, laws.mate⟩ ops₀ hrot₀ hmc hbl hWL hOW hCat hK hrc hgc hS hFs
    hsh ht hSR hP.1.covered hR
  have hfM := Record.formsRun_mergeOp hD.1 ⟨laws.magic, laws.mate⟩ ops₀ hrot₀ hmc hbl htr hWL hOW hCat hNew hK hrc hgc
    hS hFs hsh ht hP (Record.mapTgtNodes_of_stage hS hT) hRA (hGA r _ vis hS hFs hsh ht hP) hNS
  exact Record.mergeCloseRoot_plusCover hD.1 ⟨laws.magic, laws.mate⟩ ops₀ hmc hbl (hWL _) (hOW _) hF hCat hNew hK
    hrc hgc hS hFs hsh ht hSR hP hR
    (Record.formsRun_mergeCloseRoot hD.1 ⟨laws.magic, laws.mate⟩ ops₀ hrot₀ hmc hbl hWL hOW hCat hNew hK hrc hgc hS hFs
      hsh ht hSR hP.1.covered hR hfM)

end Spec

end SymPlGH.Paper.Section14Record
