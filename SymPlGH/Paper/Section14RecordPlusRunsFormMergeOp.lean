module

public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeChain
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeOld
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCovered
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergePay
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFaceCover
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRootCloseValue
public import SymPlGH.Paper.Section14RecordPlusRunInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeShapes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMoveCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCloseForms
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageKeyed
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvForms
public import SymPlGH.Paper.Section14RecordPlusRunsInvW

/-!
# The runs of the stored forms after the merge (Theorem 14.10; proof of Lemma 14.23, the stored forms)

After the merge (`Record.mergeOp`) the stored forms of the contents are the old forms of the contents other than
those of the two merged faces, and the form of the merged content. The old forms keep their runs
(`Record.formRuns_lift_sep`). The form of the merged content has the runs of its map against its node
(`Record.formAtX_mgContent`); the codes of the markers of its map are those of the gathering map, which names a new
node, then those of the maps of the two old forms, which lie below disjoint lists of nodes; and the markers of the
map of every form carry no code of a marker of another content, since after the merge the maps and the contents still
lie below disjoint lists of nodes (`Record.formsRun_mergeOp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## The codes of the markers -/

theorem nodup_map_fst_filterMap {α β γ : Type} (f : α × β → Option (α × γ)) (hf : ∀ x y, f x = some y → y.1 = x.1) :
    ∀ l : List (α × β), (l.map Prod.fst).Nodup → ((l.filterMap f).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
      rw [List.map_cons, List.nodup_cons] at h
      simp only [List.filterMap_cons]
      cases hx : f x with
      | none => exact nodup_map_fst_filterMap f hf l h.2
      | some y =>
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => h.1 ?_, nodup_map_fst_filterMap f hf l h.2⟩
          obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hm
          obtain ⟨w, hw, hwz⟩ := List.mem_filterMap.mp hz
          rw [← hf x y hx, ← hzy, hf w z hwz]
          exact List.mem_map_of_mem hw

/-- **The markers of an expression are distinct**: they stand at distinct leaves. -/
theorem markers_nodup {n : ℕ} {S : CouponSignature n} (c : CExpr S) : (markers c).Nodup := by
  have h : ((markers c).map Prod.fst).Nodup := by
    unfold markers
    refine nodup_map_fst_filterMap _ (fun x y hxy => ?_) _ (leavesFrom_nodup c 0)
    rcases x with ⟨o, d⟩
    cases d <;> simp at hxy
    rw [← hxy.2]
  exact List.Nodup.of_map _ h

/-- **Markers with distinct codes**: the codes of the markers of an expression are distinct exactly when no two
markers carry the same code. -/
theorem codesAt_nodup_iff {n : ℕ} {S : CouponSignature n} (c : CExpr S) :
    (codesAt c 0).Nodup ↔ ∀ e ∈ markers c, ∀ e' ∈ markers c, e.2.1 = e'.2.1 → e = e' := by
  rw [← markers_codes]
  constructor
  · intro h e he e' he' hc
    exact List.inj_on_of_nodup_map h he he' hc
  · intro h
    exact List.Nodup.map_on (fun e he e' he' hc => h e he e' he' hc) (markers_nodup c)

/-- **The codes of the markers of an old node are kept** in an extended record. -/
theorem codesAt_lift (hCat : Cat.FlatRename) (hK : K.DetachedLocal) {r R : Record} (hI : Record.GrowInv K r)
    (hcov : r.Covered Cat K) (hext : r.Extends R) {a : ℕ} (ha : a < r.exprs.length) :
    codesAt (Record.nodeTagged Cat K R a) 0 = codesAt (Record.nodeTagged Cat K r a) 0 := by
  obtain ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩ := hext
  set r₁ : Record := { r with program := R.program }
  have hG : Record.ProgGrow r r₁ := ⟨⟨more, hmore⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hren := Record.ProgGrow.ren (Cat := Cat) hCat hI hG
  have eR : extRen Cat r r₁ = extRen Cat r R := rfl
  have ha' := nodeTagged_extendOf (Cat := Cat) (K := K) hCat hK hI.backward hI.typed hI.exprsBelow hI.exprBackward hcov
    ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩ ha
  rw [ha', ← markers_codes, ← markers_codes, ← eR, markers_progRename hren, List.map_map]
  rfl

theorem itemIsNode_mono {ws ws' : WordProgram} (h : ws.length ≤ ws'.length) {it : Item}
    (hi : itemIsNode ws it = true) : itemIsNode ws' it = true := by
  cases it with
  | node j b => simp only [itemIsNode, decide_eq_true_eq] at hi ⊢; omega
  | wire a => simp [itemIsNode] at hi

/-! ## The stored forms after the merge -/

variable {Kt : OpenKit} {letters : List ℕ}

/-- **The items after the merge name its trees**, and they are items before it. -/
theorem Record.mergeOp_itemsOfTrees (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis) :
    (∀ it ∈ (r.mergeOp i vis ops).allItems, it ∈ (r.mergeOp i vis ops).rtrees.flatMap RTree.ritems) ∧
      ∀ it ∈ (r.mergeOp i vis ops).allItems, it ∈ r.allItems := by
  obtain ⟨cL, hperm, hc_l⟩ := Record.mergeOp_allItems_perm hK hdim PL ops M hbl hS hF hsh
  obtain ⟨⟨A, hAp, hA⟩, -⟩ := Record.mergeOp_ritems_perm hK hdim PL ops M hbl hS hF hsh ht
  set Mr := r.mergeOp i vis ops with hMr
  have hndr := hS.keyed.1
  have hsubr : ∀ it ∈ Mr.allItems, it ∈ r.allItems := fun it h =>
    hperm.subset (List.mem_append_left _ (List.mem_append_left _ h))
  have hnotA : ∀ it ∈ Mr.allItems, it ∉ A := by
    intro it h hA'
    obtain ⟨κ, hκ, hk, hs⟩ := hA it hA'
    rcases hc_l with ⟨-, -, hn⟩ | ⟨κ', p, hκ', rfl, hS'⟩
    · rw [hκ] at hn; cases hn
    · rw [hκ] at hκ'; cases hκ'
      have hnd := (hperm.map fun i : RItem => (i.key, i.side)).nodup_iff.mpr hndr
      rw [hS'] at hnd
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append] at hnd
      rcases ho : it.side with _ | ⟨_ | _⟩
      · rw [ho] at hs; cases hs
      · have hm : (it.key, it.side) ∈ Mr.allItems.map fun i => (i.key, i.side) := List.mem_map.mpr ⟨it, h, rfl⟩
        rw [hk, ho] at hm
        have := List.nodup_append.mp hnd
        exact this.2.2 _ hm _ (by simp) rfl
      · have hm : (it.key, it.side) ∈ Mr.allItems.map fun i => (i.key, i.side) := List.mem_map.mpr ⟨it, h, rfl⟩
        rw [hk, ho] at hm
        have := List.nodup_append.mp hnd
        exact this.2.2 _ hm _ (by simp) rfl
  refine ⟨fun it h => ?_, hsubr⟩
  have h1 := hS.itemsOfTrees it (hsubr it h)
  have h2 := hAp.symm.subset h1
  rcases List.mem_append.mp h2 with h3 | h3
  · exact h3
  · exact absurd h3 (hnotA it h)


/-- **No shared leaf occurs in the merged content** after the merge, given the runs of the diagram after the merge with
the dead root closed: either no root is closed, or the closing keeps the shared leaves of the old program and the
merged content is the first factor of the closed one. -/
theorem Record.noShOcc_mergeOp (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) (hWL : ∀ ws, Cat.WordsListed ws)
    (hOW : ∀ ws, Cat.OldWords ws) (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hrc : Cat.RotCovered K ops)
    (hgc : Cat.GatherCovered K ops) {r₀ : Record} {i : ℕ} {vis : Bool} (hS : StageInv K letters r₀)
    (hFs : r₀.FormsSound K Kt) (hsh : MergeContentShape r₀ i vis) (ht : MergeTreeShape r₀ i vis)
    (hSR : StageInv K letters (r₀.mergeCloseRoot ops i vis)) (hcov : r₀.Covered Cat K)
    (hruns : PlusRunInvW Cat K (r₀.mergeCloseRoot ops i vis)) :
    Record.NoShOcc Cat K (r₀.mergeOp i vis ops) (Record.nodeTagged Cat K (r₀.mergeOp i vis ops)
      ((r₀.mgContent i vis ops).contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) := by
  obtain ⟨g, -⟩ := Record.mergeOp_gstate hK hdim PL ops hrot M hbl hS hFs hsh
  obtain ⟨fm, hfr, hfn, -, -, -⟩ := Record.mergeOp_faceRot hK hdim PL ops M hbl hS hFs hsh
  set Mr := r₀.mergeOp i vis ops with hMr
  set jB := (if r₀.faceIdx i < r₀.faceIdx (r₀.graph.mgKz i) then r₀.faceIdx (r₀.graph.mgKz i) - 1
    else r₀.faceIdx (r₀.graph.mgKz i)) with hjB
  have hjBl : jB < Mr.faces.length := hfr.face
  have hcJ : Record.faceContent Mr jB = fm.node := by
    rw [(hasForm_of_formOfNode hfr.form).2]; rfl
  rw [← hfn]
  intro q hq p x hx
  have hql : q < Mr.program.length := by
    obtain ⟨⟨c, o, hco, -⟩, -⟩ := hq
    by_contra hn
    rw [List.getD_eq_default _ _ (by omega)] at hco; cases hco
  by_cases hdead : ∃ ρ, r₀.mgRoot i vis = some ρ ∧ ((r₀.mgTreeX i).dropAt true (r₀.mgKzN i)).leaves = 0
  · obtain ⟨ρ, hρ, hd⟩ := hdead
    have hZ := Record.mergeCloseRoot_dead r₀ ops i vis hρ hd
    obtain ⟨hIT, hsubr⟩ := Record.mergeOp_itemsOfTrees hK hdim PL ops M hbl hS hFs hsh ht
    obtain ⟨hTb, -, hkM, -⟩ := Record.mergeOp_stageTrees hK hdim PL ops M hbl hS hFs hsh ht
    obtain ⟨hvm, hvt⟩ := Record.mergeOp_vertex_kz hK hdim PL ops M hbl hS hFs hsh ht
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
    have hrB := (Record.mergeOp_face_at hK hdim PL ops M hbl hS hFs hsh hjBl).1 rfl
    have hroot : rootItems (r₀.mgRoot i vis) = [(RItem.mk ρ.1 (some false) ρ.2.1)] := by rw [hρ]; rfl
    have hitem : (RItem.mk ρ.1 (some false) ρ.2.1) ∈ Mr.allItems := by
      refine mem_allItems_of_reading_mg (List.getElem_mem hjBl) ?_
      rw [hrB, hroot]; simp
    have hc : (ρ'.1, ρ'.2.1) ∈ Record.crossingItems Mr := by
      obtain ⟨u, hu, hiu⟩ := List.mem_flatMap.mp (hIT _ hitem)
      exact List.mem_flatMap.mpr ⟨u, hu, (RTree.ritems_node_mem u hiu).1 rfl⟩
    have hshZ : Record.SharedLeaf K (Mr.rootCloseOp jB pos v ρ') q :=
      (sharedLeaf_rootCloseOp K Mr jB pos v ρ' g.old.backward g.old.below hTb
        (fun it h => lt_of_lt_of_le (allItems_node_lt_mg hS it (hsubr it h)) hlen) hIT hvk hkM hc hfr.form hql).mpr hq
    set Z := Mr.rootCloseOp jB pos v ρ' with hZd
    have hextZ : Mr.Extends Z := by
      have h := mgClose_extends Mr jB pos ρ'.2.1 (!ρ'.2.2)
      exact ⟨h.program, h.exprs⟩
    have hshape := Record.mgClose_eq Mr hfr.form pos ρ'.2.1 (!ρ'.2.2)
    have hfl : jB < Z.faces.length := by rw [hZd, rootCloseOp_faces_length]; exact hjBl
    have hfc : Record.faceContent Z jB = Mr.exprs.length + 1 := by
      unfold Record.faceContent
      show (((Mr.mgClose jB pos ρ'.2.1 (!ρ'.2.2)).faces.map fun f =>
        (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ ρ'.1)), f.2.2)).getD jB ([], [], 0)).2.2 = _
      rw [hshape]
      simp only
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_modify,
        List.getElem?_eq_getElem hjBl]
      simp
    have hZe : Z.exprs[Mr.exprs.length + 1]? =
        some (.close fm.node pos (if !ρ'.2.2 then Mr.program.length else ρ'.2.1)) := by
      show (Mr.mgClose jB pos ρ'.2.1 (!ρ'.2.2)).exprs[Mr.exprs.length + 1]? = _
      rw [hshape]; simp
    have hEZ : Record.ExpOK Cat K Z := ⟨hWL _, hOW _, by rw [← hZ]; exact hSR.typed,
      by rw [← hZ]; exact Record.mergeCloseRoot_covered ops hCat hK hrc hgc hbl hS hsh hcov⟩
    have hcovM : Mr.Covered Cat K := Record.mergeOp_covered ops hCat hK hrc hgc hbl hS hsh hcov
    have hnl : fm.node < Mr.exprs.length := hfr.sound.1
    obtain ⟨s', t', hl', -⟩ := hEZ.typed fm.node (lt_of_lt_of_le hnl hextZ.length_le)
    obtain ⟨c₁, c₂, d₁, d₂, hs₁, hs₂, -⟩ := exprLegs_close_of hEZ.typed hZe (by omega) hl'
    have hcl := nodeTagged_close hEZ hZe (by omega) hl' hs₁ hs₂
    have hPE := progExt_of_extends Cat hCat g.old.backward hextZ
    have hren := PlusCatalogue.plusProgram_progRename Cat hPE.flat
    have haddr : extRen Cat Mr Z (Cat.flatAddr Mr.program q) = Cat.flatAddr Z.program q :=
      PlusCatalogue.plusRen_flatAddr Cat hPE.flat q hql
    have ha' := nodeTagged_extendOf (Cat := Cat) (K := K) hCat hK g.old.backward g.old.typed g.old.below
      g.exprBackward hcovM hextZ hnl
    rw [hZ] at hruns
    refine hruns.sharedNoOcc q (lt_of_lt_of_le hql hextZ.programLength_le) hshZ p (.content jB x) ⟨hfl, ?_⟩
    rw [hfc, hcl, ← haddr]
    apply occLetter_comp_left0
    rw [ha', occLetter_progRename hren]
    exact hx
  · rw [Record.mergeCloseRoot_live r₀ ops i vis fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩] at hruns
    exact hruns.sharedNoOcc q hql hq p (.content jB x) ⟨hjBl, by rw [hcJ]; exact hx⟩


/-- **The runs of the stored forms after the merge** (see the head of the file), given the runs through the rotation
maps and the gathering maps at the record after the merge, the target items of the maps of the stored forms nodes of
the program, and no shared leaf in the merged content. -/
theorem Record.formsRun_mergeOp (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) (htr : Cat.TransColour)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (hrc : Cat.RotCovered K ops) (hgc : Cat.GatherCovered K ops) {r : Record} {i : ℕ}
    {vis : Bool} (hS : StageInv K letters r) (hFs : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis) (hP : PlusInv Cat K r ∧ FaceCover Cat K r) (hTN : Record.MapTgtNodes K r)
    (RA : Record.RotRunsAt Cat K (r.mergeOp i vis ops)) (GA : Record.GatherRunsAt Cat K (r.mergeOp i vis ops))
    (hNS : Record.NoShOcc Cat K (r.mergeOp i vis ops) (Record.nodeTagged Cat K (r.mergeOp i vis ops)
      ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i))))) :
    Record.FormsRun Cat K (r.mergeOp i vis ops) := by
  set Mr := r.mergeOp i vis ops with hMr
  set fB := r.faceIdx (r.graph.mgKz i) with hfB
  set fD := r.faceIdx i with hfD
  obtain ⟨g, -⟩ := Record.mergeOp_gstate hK hdim PL ops hrot M hbl hS hFs hsh
  have hcovR : Mr.Covered Cat K := Record.mergeOp_covered ops hCat hK hrc hgc hbl hS hsh hP.1.covered
  have hE : Record.ExpOK Cat K Mr := ⟨hWL _, hOW _, g.old.typed, hcovR⟩
  have hext : r.Extends Mr := ⟨(mergeOp_extends K ops hS i vis).1, (mergeOp_extends K ops hS i vis).2⟩
  have hshL : ∀ q < r.program.length, Record.SharedLeaf K Mr q ↔ Record.SharedLeaf K r q :=
    fun q hq => sharedLeaf_mergeOp_shape K ops hS hFs hsh ht hq
  have hB' : Backward Mr.program := g.old.backward
  have hE' : ∀ e ∈ r.exprs, e.NodesBelow Mr.program.length := fun e he =>
    ENode.nodesBelow_mono hext.programLength_le e (hS.exprsBelow e he)
  have hFsl := ((formsSound_iff K Kt r).mp hFs).1
  have hlegs : ∀ j < r.exprs.length, Mr.exprLegs K j = r.exprLegs K j := fun j hj =>
    exprLegs_extend hK hext hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) j hj
  -- the forms after the merge
  obtain ⟨fm₀, -, -, -, -, -, -, hfr₀, hn₀, -, -, -, -, -, -, -, -, -, -, -, hforms, hnew, -, -⟩ :=
    Record.mgContent_spec hK hdim PL ops M hbl hS hFs hsh
  obtain ⟨fmJ, hfrJ, hnJ, -, -, -⟩ := Record.mergeOp_faceRot hK hdim PL ops M hbl hS hFs hsh
  -- the base forms of the two faces
  obtain ⟨fmB, hfrB⟩ := faceRot_of_stage hS hFs hsh.fB_lt
  obtain ⟨fmD, hfrD⟩ := faceRot_of_stage hS hFs hsh.fD_lt
  have base : ∀ {fi : ℕ} {fm : BVForm}, fi < r.faces.length → r.formOfNode (r.contentOf fi) = some fm →
      Record.FormAtX Cat K Mr fm.map fm.node ∧ Record.TgtNodesAt K Mr fm.node ∧
        (codesAt (Record.nodeTagged Cat K Mr fm.map) 0).Nodup := by
    intro fi fm hfi hfo
    have hm : fm ∈ r.forms := List.mem_of_find?_eq_some hfo
    obtain ⟨-, hn⟩ := hasForm_of_formOfNode hfo
    obtain ⟨hnl, hml, -⟩ := hFsl fm hm
    obtain ⟨src, tgt, hln, hlm⟩ := hS.formItems fm hm
    obtain ⟨b, f, bb, bf, nm, nc, H⟩ := hP.1.forms fm hm fi hfi hn.symm
    have X := formRunsX_lift_lt htr hCat hNew hK hS.growInv hP.1.covered hext hB' hE' hshL hml hnl
      (formRunsX_of_formRunsE H)
    refine ⟨⟨⟨src, tgt, by rw [hlegs _ hml, hlm], by rw [hlegs _ hnl, hln]⟩, _, _, _, _, _, _, X⟩, ?_, ?_⟩
    · intro sa ta h it hit
      rw [hlegs _ hnl, hln] at h
      cases h
      exact itemIsNode_mono hext.programLength_le (hTN fm ⟨hm, fi, hfi, hn.symm⟩ src tgt hlm it hit)
    · rw [codesAt_lift hCat hK hS.growInv hP.1.covered hext hml]
      exact (codesAt_nodup_iff _).mpr H.codes
  intro fm hfm f hf hc
  rw [show Mr.forms = (r.mgContent i vis ops).forms from rfl, hforms] at hfm
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hfm
  obtain ⟨hhm, hhD⟩ := List.mem_filter.mp hh
  split
  · -- the form of the merged content
    rename_i hhB
    obtain ⟨fm₁, hfo₁, H⟩ := Record.formAtX_mgContent ops hS hFs hsh hfrB.form hfrD.form
    have e₁ : fm₀ = fm₁ := Option.some.inj (hfr₀.form.symm.trans hfo₁)
    subst e₁
    obtain ⟨XB, TB, NB⟩ := base hsh.fB_lt hfrB.form
    obtain ⟨XD, TD, ND⟩ := base hsh.fD_lt hfrD.form
    have hextM : (r.mgContent i vis ops).Extends Mr := ⟨⟨[], by simp [hMr, Record.mergeOp_program]⟩,
      ⟨[], by simp [hMr, Record.mergeOp_exprs]⟩⟩
    obtain ⟨⟨-, b, f', bb, bf, nm, nc, X⟩, W, hcodes, hW, hWg⟩ :=
      H Mr hextM hE RA GA XB XD TB TD (by rw [hn₀]; exact hNS)
    refine ⟨b, f', bb, bf, nm, nc, formRunsE_of_formRunsX X rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) ?_
      (codesOther_of_belowSep htr hcovR g.belowSep (by
        rw [hMr, Record.mergeOp_forms, hforms]; exact List.mem_map.mpr ⟨h, hh, by rw [if_pos hhB]⟩))⟩
    refine (codesAt_nodup_iff _).mp ?_
    rw [hcodes]
    -- the codes of the two old maps
    have hmB := List.mem_of_find?_eq_some hfrB.form
    have hmD := List.mem_of_find?_eq_some hfrD.form
    have hmlB : fmB.map < r.exprs.length := (hFsl fmB hmB).2.1
    have hmlD : fmD.map < r.exprs.length := (hFsl fmD hmD).2.1
    have cB := codesAt_lift hCat hK hS.growInv hP.1.covered hext hmlB
    have cD := codesAt_lift hCat hK hS.growInv hP.1.covered hext hmlD
    have lowB : ∀ x ∈ codesAt (Record.nodeTagged Cat K Mr fmB.map) 0, (legOfCode x).1 < r.exprs.length := by
      intro x hx
      rw [cB, ← markers_codes] at hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact markers_code_lt htr hP.1.covered _ e he
    have lowD : ∀ x ∈ codesAt (Record.nodeTagged Cat K Mr fmD.map) 0, (legOfCode x).1 < r.exprs.length := by
      intro x hx
      rw [cD, ← markers_codes] at hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact markers_code_lt htr hP.1.covered _ e he
    -- the two old maps lie below disjoint lists of nodes
    have hneBD : fmB.map ≠ fmD.map := by
      intro heq
      have := List.inj_on_of_nodup_map hS.formsNodup.2 hmB hmD heq
      obtain ⟨-, hnB⟩ := hasForm_of_formOfNode hfrB.form
      obtain ⟨-, hnD⟩ := hasForm_of_formOfNode hfrD.form
      have hcont : ∀ j (hj : j < r.faces.length), r.contentOf j = (r.faces[j]'hj).2.2 := fun j hj => by
        simp only [Record.contentOf]; rw [List.getD_eq_getElem _ _ hj]
      apply hsh.fB_ne
      have h' : (r.faces.map fun f => f.2.2)[fB]'(by simpa using hsh.fB_lt) =
          (r.faces.map fun f => f.2.2)[fD]'(by simpa using hsh.fD_lt) := by
        simp only [List.getElem_map]
        rw [← hcont fB hsh.fB_lt, ← hcont fD hsh.fD_lt, ← hnB, ← hnD, this]
      exact (List.Nodup.getElem_inj_iff hS.contentsFree.1).mp h'
    have hp := (List.nodup_flatMap.mp hS.belowSep.2.1).2
    have : Std.Symm (Function.onFun List.Disjoint (r.below (r.exprs.length + 1))) :=
      ⟨fun _ _ h => List.Disjoint.symm h⟩
    have sepBD : ∀ x ∈ codesAt (Record.nodeTagged Cat K Mr fmB.map) 0,
        x ∉ codesAt (Record.nodeTagged Cat K Mr fmD.map) 0 := by
      intro x hx hx'
      rw [cB, ← markers_codes] at hx
      rw [cD, ← markers_codes] at hx'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e', he', he'e⟩ := List.mem_map.mp hx'
      have h₁ := markers_code_reach_len htr hP.1.covered fmB.map e he
      have h₂ := markers_code_reach_len htr hP.1.covered fmD.map e' he'
      rw [he'e] at h₂
      exact hp.forall (List.mem_map_of_mem hmB) (List.mem_map_of_mem hmD) hneBD h₁ h₂
    refine List.nodup_append.mpr ⟨hW, List.nodup_append.mpr ⟨NB, ND, fun a ha b hb hab => sepBD a ha (hab ▸ hb)⟩,
      fun a ha b hb hab => ?_⟩
    have h₁ := hWg a ha
    rcases List.mem_append.mp hb with hb | hb
    · have := lowB b hb; rw [← hab] at this; omega
    · have := lowD b hb; rw [← hab] at this; omega
  · -- an old form
    rename_i hhB
    rw [if_neg hhB] at hc
    have hnl : h.node < r.exprs.length := (hFsl h hhm).1
    have hml : h.map < r.exprs.length := (hFsl h hhm).2.1
    -- its content is the content of a face before the merge
    have hjB : f ≠ r.mgFaceIdx i := by
      intro hfe
      have hcJ : Record.faceContent Mr f = fmJ.node := by
        rw [(hasForm_of_formOfNode hfrJ.form).2, hfe]; rfl
      rw [hc, hnJ, ← hn₀] at hcJ
      omega
    obtain ⟨hj', -, -, e2⟩ := Record.mergeOp_face_skip hK hdim PL ops M hbl hS hFs hsh hf hjB
    have hc₀ : Record.faceContent r (skipIdx (r.faceIdx i) f) = h.node := by
      rw [← hc]
      unfold Record.faceContent
      rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hf, e2]
    exact Record.formRuns_lift_sep htr hCat hNew hK hS.growInv hP.1.covered hext hB' hE' hshL hcovR g.belowSep
      (by rw [hMr, Record.mergeOp_forms, hforms]; exact List.mem_map.mpr ⟨h, hh, by rw [if_neg hhB]⟩) hml hnl (hP.1.forms h hhm _ hj' hc₀)

end SymPlGH.Paper.Section14Record
