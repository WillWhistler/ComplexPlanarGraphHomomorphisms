module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRootClose
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeInvFaces

/-!
# The unshaded bigon on records: the merged content with the dead root closed (Theorem 14.10, `The diagram`)

When the tree of the vertex of `i` keeps no leaf below the root crossing `ρ` after the merge, the merged face reads
`U`, the near item of `ρ`, its far item, then the rest `V'` of `V`; the content after closing the dead root
(`Record.mergeCloseRoot`) is the merged content closed at the letters of `U` against the string of `ρ`, and it reads
`U V'` (`Record.mergeCloseRoot_content`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

theorem Record.mergeOp_program (r : Record) (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b))
    (fun v => K.gen v.src v.tgt v.f)) (i : ℕ) (vis : Bool) :
    (r.mergeOp i vis ops).program = (r.mgContent i vis ops).program := rfl

theorem Record.mergeOp_exprs (r : Record) (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b))
    (fun v => K.gen v.src v.tgt v.f)) (i : ℕ) (vis : Bool) :
    (r.mergeOp i vis ops).exprs = (r.mgContent i vis ops).exprs := rfl

theorem Record.mergeOp_forms (r : Record) (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b))
    (fun v => K.gen v.src v.tgt v.f)) (i : ℕ) (vis : Bool) :
    (r.mergeOp i vis ops).forms = (r.mgContent i vis ops).forms := rfl

theorem Record.mergeOp_nodeValue (r : Record) (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b))
    (fun v => K.gen v.src v.tgt v.f)) (i : ℕ) (vis : Bool) (j : ℕ) :
    nodeValue K (r.mergeOp i vis ops) j = nodeValue K (r.mgContent i vis ops) j :=
  nodeValue_eq_of K (Record.mergeOp_program r ops i vis) (Record.mergeOp_exprs r ops i vis) j

/-- **The content of the merged face after the merge, with its form.** -/
theorem Record.mergeOp_faceRot (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis) :
    ∃ fm : BVForm, FaceRot K Kt letters (fun s b => K.bank s (K.wire b)) (r.mergeOp i vis ops)
        (if r.faceIdx i < r.faceIdx (r.graph.mgKz i) then r.faceIdx (r.graph.mgKz i) - 1
          else r.faceIdx (r.graph.mgKz i)) fm ∧
      fm.node = (r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i)) ∧
      ((r.mergeOp i vis ops).forms.map BVForm.node).Nodup ∧
      (∀ p < (r.mergeOp i vis ops).program.length, (r.mergeOp i vis ops).program.word p ≠ []) ∧
      K.gen (nodeValue K (r.mergeOp i vis ops) fm.map).src (nodeValue K (r.mergeOp i vis ops) fm.map).tgt
        (nodeValue K (r.mergeOp i vis ops) fm.map).f := by
  obtain ⟨fm, more, es, hp, hx, -, -, hfr, hn, -, -, -, -, hgen, hne, -, hg, -, -, -, hfo, hnew, cD, hfa⟩ :=
    Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  obtain ⟨-, -, -, -, hface⟩ := Record.mergeOp_content hK hdim PL ops M hbl hS hF hsh
  set C := r.mgContent i vis ops with hC
  have hlen : (r.mergeOp i vis ops).faces.length + 1 = r.faces.length := by
    rw [Record.mergeOp_faces_eq ops hfa hg, List.length_map, List.length_eraseIdx_of_lt (by simpa using hsh.fD_lt)]
    simp only [List.length_modify]
    have := hsh.fD_lt; omega
  have hBlt : (if r.faceIdx i < r.faceIdx (r.graph.mgKz i) then r.faceIdx (r.graph.mgKz i) - 1
      else r.faceIdx (r.graph.mgKz i)) < (r.mergeOp i vis ops).faces.length := by
    have h1 := hsh.fB_lt; have h2 := hsh.fB_ne
    have hl2 : (r.mergeOp i vis ops).faces.length = r.faces.length - 1 := by omega
    rw [hl2]
    by_cases h : r.faceIdx i < r.faceIdx (r.graph.mgKz i)
    · rw [if_pos h]; omega
    · rw [if_neg h]; have := hsh.fD_lt; omega
  have hcont : (r.mergeOp i vis ops).contentOf (if r.faceIdx i < r.faceIdx (r.graph.mgKz i) then
      r.faceIdx (r.graph.mgKz i) - 1 else r.faceIdx (r.graph.mgKz i)) = fm.node := by
    rw [hn]; exact hface
  have hfoC : C.formOfNode fm.node = some fm := by have := hfr.form; rwa [← hn] at this
  have hfoM : (r.mergeOp i vis ops).formOfNode fm.node = some fm := by
    unfold Record.formOfNode; rw [Record.mergeOp_forms]; exact hfoC
  refine ⟨fm, ⟨by rw [Record.mergeOp_program]; exact hfr.backward,
    by rw [Record.mergeOp_program, Record.mergeOp_exprs]; exact hfr.below,
    by rw [Record.mergeOp_program]; exact hfr.on, hBlt, by rw [hcont]; exact hfoM,
    by rw [Record.mergeOp_forms]; exact hfr.mem,
    by rw [Record.mergeOp_forms, Record.mergeOp_exprs]; exact hfr.nodes,
    hfr.sound.of_eq (Record.mergeOp_program r ops i vis) (Record.mergeOp_exprs r ops i vis), hfr.right, hfr.left,
    by rw [Record.mergeOp_nodeValue, Record.mergeOp_nodeValue]; exact hfr.mapTgt⟩, hn, ?_, ?_,
    by rw [Record.mergeOp_nodeValue]; exact hgen⟩
  · rw [Record.mergeOp_forms, hfo]
    have hf : ((r.forms.filter fun h => h.node ≠ r.contentOf (r.faceIdx i)).map BVForm.node).Nodup :=
      hS.formsNodup.1.sublist ((List.filter_sublist (l := r.forms)).map _)
    refine nodup_map_ite_form hf _ (Or.inr fun g hg => ?_)
    have := (((formsSound_iff K Kt r).mp hF).1 g (List.mem_filter.mp hg).1).1
    omega
  · rw [Record.mergeOp_program, hp]; exact hne

/-- **The merged content with the dead root closed** (`Record.mergeCloseRoot`): when the tree of the vertex of `i`
keeps no leaf below the root crossing `ρ`, the new content is the merged content closed at the letters of `U` against
the string of `ρ`; it reads `U V'`, `V'` the rest of `V` after the far item of `ρ`. -/
theorem Record.mergeCloseRoot_content (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis) {ρ : ℕ × ℕ × Bool} (hρ : r.mgRoot i vis = some ρ)
    (hd : ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0) :
    nodeValue K (r.mergeCloseRoot ops i vis) ((r.mergeOp i vis ops).exprs.length + 1) =
        NVal.closeOut K.A.dim (itemsString r.program ((r.mgU i).map r.itemPair)).length
          (crossWord r.program ρ.2.1 (r.itemInv ⟨ρ.1, some true, ρ.2.1⟩)).length
          (nodeValue K (r.mgContent i vis ops) ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i)))) ∧
      (nodeValue K (r.mergeCloseRoot ops i vis) ((r.mergeOp i vis ops).exprs.length + 1)).tgt =
        (r.mgU i ++ (r.mgV i vis).tail).flatMap r.itemWord ∧
      ∃ fm : BVForm, ∃ more : WordProgram, ∃ es : List ENode,
        FaceRot K Kt letters (fun s b => K.bank s (K.wire b)) (r.mergeOp i vis ops)
          (if r.faceIdx i < r.faceIdx (r.graph.mgKz i) then r.faceIdx (r.graph.mgKz i) - 1
            else r.faceIdx (r.graph.mgKz i)) fm ∧
        fm.node = (r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i)) ∧
        r.mergeCloseRoot ops i vis = { r.mergeOp i vis ops with
          program := (r.mergeOp i vis ops).program ++ more
          exprs := (r.mergeOp i vis ops).exprs ++ es
          faces := ((r.mergeOp i vis ops).faces.modify
            (if r.faceIdx i < r.faceIdx (r.graph.mgKz i) then r.faceIdx (r.graph.mgKz i) - 1
              else r.faceIdx (r.graph.mgKz i))
            (fun f => (f.1, f.2.1, (r.mergeOp i vis ops).exprs.length + 1))).map
              fun f => (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ ρ.1)), f.2.2)
          forms := (r.mergeOp i vis ops).forms.map
            (fun h => if h.node = fm.node then mgCForm (r.mergeOp i vis ops) fm else h)
          vertexTrees := (r.mergeOp i vis ops).vertexTrees.map fun w =>
            if w.1 = rankBelow (ubKeep r.graph i) (r.graph.mgKz i) then (w.1, .equality .nil) else w } ∧
        FormSoundAt K Kt (r.mergeCloseRoot ops i vis) (mgCForm (r.mergeOp i vis ops) fm) ∧
        K.gen (nodeValue K (r.mergeCloseRoot ops i vis) (r.mergeOp i vis ops).exprs.length).src
          (nodeValue K (r.mergeCloseRoot ops i vis) (r.mergeOp i vis ops).exprs.length).tgt
          (nodeValue K (r.mergeCloseRoot ops i vis) (r.mergeOp i vis ops).exprs.length).f ∧
        (∀ j < (r.mergeOp i vis ops).exprs.length,
          nodeValue K (r.mergeCloseRoot ops i vis) j = nodeValue K (r.mergeOp i vis ops) j) ∧
        more.length ≤ 1 ∧ es.length = 2 ∧
        (∀ q < ((r.mergeOp i vis ops).program ++ more).length, ((r.mergeOp i vis ops).program ++ more).word q ≠ []) ∧
        (∀ e ∈ es, e.NodesBelow ((r.mergeOp i vis ops).program ++ more).length) := by
  obtain ⟨fm, hfrM, hn, hnd, hne, hgM⟩ := Record.mergeOp_faceRot hK hdim PL ops M hbl hS hF hsh
  obtain ⟨fm', more, es, hp, -, -, -, hfr', hn', -, ht', -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  have hfm : fm.node = fm'.node := by rw [hn, hn']
  have hhead := (ht.dead ρ hρ hd).2
  obtain ⟨V', hV⟩ : ∃ V', r.mgV i vis = ⟨ρ.1, some true, ρ.2.1⟩ :: V' := by
    cases h : r.mgV i vis with
    | nil => rw [h] at hhead; simp at hhead
    | cons a V' => rw [h] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead; exact ⟨V', by rw [hhead]⟩
  have hroot : rootItems (r.mgRoot i vis) = [⟨ρ.1, some false, ρ.2.1⟩] := by rw [hρ]; rfl
  -- the node of the root crossing is a node of the program
  have hplt : ρ.2.1 < r.program.length := by
    have hX : (r.mgTreeX i).rootCross? = some ρ := by
      unfold Record.mgRoot at hρ; split at hρ
      · exact hρ
      · simp at hρ
    cases hf : r.vertexTrees.find? (fun v => decide (v.1 = i)) with
    | none =>
      have : r.mgTreeX i = .equality .nil := by simp [Record.mgTreeX, hf]
      rw [this] at hX; simp [RTree.rootCross?] at hX
    | some w =>
      have hw := List.mem_of_find?_eq_some hf
      have e : r.mgTreeX i = w.2 := by simp [Record.mgTreeX, hf]
      have hb := hS.treesBelow w.2 (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩))
      rw [← e] at hb
      revert hb hX
      cases r.mgTreeX i with
      | crossing κ p inv c =>
        intro hX hb
        have e2 : (κ, p, inv) = ρ := Option.some.inj hX
        rw [← e2]; exact hb.1
      | _ => intro hX _; cases hX
  set inv' := r.itemInv ⟨ρ.1, some true, ρ.2.1⟩ with hinv'
  have hcw : crossWord (r.mergeOp i vis ops).program ρ.2.1 inv' = crossWord r.program ρ.2.1 inv' := by
    rw [Record.mergeOp_program, hp]; exact crossWord_append_prog _ _ hplt _
  have hplt' : ρ.2.1 < (r.mergeOp i vis ops).program.length := by
    rw [Record.mergeOp_program, hp, List.length_append]; omega
  have hv : (nodeValue K (r.mergeOp i vis ops) fm.node).tgt =
      itemsString r.program ((r.mgU i).map r.itemPair) ++
        ((WordNode.dualWord (crossWord (r.mergeOp i vis ops).program (ρ.1, ρ.2.1, inv').2.1 (ρ.1, ρ.2.1, inv').2.2) ++
          crossWord (r.mergeOp i vis ops).program (ρ.1, ρ.2.1, inv').2.1 (ρ.1, ρ.2.1, inv').2.2) ++
          V'.flatMap r.itemWord) := by
    show _ = _ ++ ((WordNode.dualWord (crossWord (r.mergeOp i vis ops).program ρ.2.1 inv') ++
      crossWord (r.mergeOp i vis ops).program ρ.2.1 inv') ++ _)
    rw [Record.mergeOp_nodeValue, hfm, ht', hroot, hV, hcw, itemsString_itemPair]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rfl
  obtain ⟨more', es', hshc, hval, htgt, hsnd, hgen, hkeep, hm, he, hne', hbel, -⟩ :=
    Record.rootCloseOp_spec hK hdim PL M hfrM hnd hne
    (rankBelow (ubKeep r.graph i) (r.graph.mgKz i)) (ρ := (ρ.1, ρ.2.1, inv')) hplt' hv
  rw [Record.mergeCloseRoot_dead r ops i vis hρ hd]
  refine ⟨?_, ?_, fm, more', es', hfrM, hn, hshc, hsnd, hgen hgM, hkeep, hm, he, hne', hbel⟩
  · rw [hval]
    show NVal.closeOut _ _ (crossWord (r.mergeOp i vis ops).program ρ.2.1 inv').length _ = _
    rw [hcw, Record.mergeOp_nodeValue, hn]
  · rw [htgt, hV, itemsString_itemPair]
    simp [List.flatMap_append]

end SymPlGH.Paper.Section14Record
