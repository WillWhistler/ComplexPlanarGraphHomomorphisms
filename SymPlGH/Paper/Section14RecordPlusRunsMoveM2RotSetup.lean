module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2ViewContent
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotPlus

/-!
# The rotation of the white face, in detail (Lemma 14.8)

When the content of the white face around `z` is rotated (`m2Wrap`), the view of the rotated record has the program
grown by the node `p` for the dual of the items read first, the five nodes of the rotation (`rotateNodes`) after the
old expressions, and the faces of the record with the white face read from `R (L z)` on and its content the rotation
of the old content across `p`; the old content reads the legs `T₁ ++ T₂` of the items read first and then of the
others, the rotated content `T₂ ++ T₁`, and the view reads the white face as the items read after the first ones, then
those (`m2Rot_setup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

section Stage

variable {K : RecordKit} {r : Record} {d : ℕ} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The rotation of the white face, in detail.** -/
theorem m2Rot_setup (hrot : ops.rotInv = true) (hI : RunInv K r) (hFS : r.FormsSound K Kt)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hon : ∀ p < (m2RotStage ops r d).program.length,
      MagicBlocks.OnWord letters ((m2RotStage ops r d).program.word p)) (hw : r.m2Wrap d = true) :
    ∃ (fm : BVForm) (p : ℕ) (its : List (List Item)),
      fm ∈ r.forms ∧ fm.node = (r.m2White d).2.2 ∧ r.m2WhiteIdx d < r.faces.length ∧
      r.faces[r.m2WhiteIdx d]? = some (r.m2White d) ∧ p = (r.m2RotDual d).1 ∧ p < (r.m2RotDual d).2.length ∧
      (r.m2RotView ops d).program = (r.m2RotDual d).2 ∧
      (r.m2RotView ops d).exprs = r.exprs ++ rotateNodes ops (r.m2RotGrow d) fm p ((r.m2RotDual d).2.word p).length ∧
      (r.m2RotView ops d).faces = r.faces.modify (r.m2WhiteIdx d) (fun f =>
        (f.1.rotate ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d)))),
          f.2.1.rotate ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d)))), r.exprs.length + 4)) ∧
      (r.m2RotView ops d).vertexTrees = r.vertexTrees ∧ (r.m2RotView ops d).stretches = r.stretches ∧
      (r.m2RotView ops d).graph = r.graph ∧
      r.exprLegs K fm.node = some ([], (its.take (r.m2RotPre d).length).flatten ++ (its.drop (r.m2RotPre d).length).flatten) ∧
      List.Forall₂ (fun (it : RItem) l => (itemsWord r.program l).length = (r.program.word it.node).length)
        (r.m2RotPre d ++ r.m2RotPost d) its ∧
      itemsWord r.program (its.take (r.m2RotPre d).length).flatten =
        WordNode.dualWord ((r.m2RotDual d).2.word p) ∧
      itemsWord r.program (its.take (r.m2RotPre d).length).flatten = (r.m2RotPre d).flatMap r.itemWord ∧
      itemsWord r.program (its.drop (r.m2RotPre d).length).flatten = (r.m2RotPost d).flatMap r.itemWord ∧
      (r.m2RotView ops d).exprLegs K (r.exprs.length + 4) =
        some ([], (its.drop (r.m2RotPre d).length).flatten ++ (its.take (r.m2RotPre d).length).flatten) ∧
      nodeValue K (r.m2RotView ops d) (r.exprs.length + 4) =
        NVal.rotateOut ((r.m2RotDual d).2.word p).length (nodeValue K r fm.node) ∧
      Record.faceReading ((r.m2White d).1.rotate ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d)))),
        (r.m2White d).2.1.rotate ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d)))), r.exprs.length + 4) =
        r.m2RotPost d ++ r.m2RotPre d := by
  have hV : r.m2RotView ops d = (m2RotStage ops r d).rotDarts (r.m2WhiteIdx d)
      ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d)))) := by
    unfold Record.m2RotView; rw [if_pos hw]
  rw [hV]
  have hC := hI.toCore
  have hC := hI.toCore
  -- the node for the dual string
  have hitems_lt : ∀ x ∈ r.m2RotItems d, x.1 < r.program.length := by
    intro x hx
    rw [m2RotItems_eq, List.mem_map] at hx
    obtain ⟨it, hit, rfl⟩ := hx
    have hm := m2White_mem hw
    have hit' : it ∈ r.allItems := by
      have : it ∈ Record.faceReading (r.m2White d) := by rw [m2White_reading]; exact List.mem_append_left _ hit
      unfold Record.faceReading at this
      exact List.mem_flatMap.mpr ⟨_, hm, (List.reverse_perm _).flatten.subset this⟩
    obtain ⟨t, ht, hit''⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hit')
    exact RTree.node_lt_of_ritems_m2r t (hI.treesBelow t ht) it hit''
  obtain ⟨hB', ⟨more, hmore⟩, hp, hwp⟩ := m2RotDual_spec (d := d) hI.backward (m2RotItems_ne hw) hitems_lt
  set P' := (r.m2RotDual d).2
  set p := (r.m2RotDual d).1
  set s : Record := { r with program := P' } with hs
  have hsp : s.program = r.program ++ more := hmore
  have hEs : r.Extends s := ⟨⟨more, hsp⟩, ⟨[], by simp [hs]⟩⟩
  have hOs : OldExprs K s := by
    refine ⟨hB', fun e he => ENode.nodesBelow_mono (by rw [hsp, List.length_append]; omega) e (hI.exprsBelow e he),
      wellTyped_extend ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩ hEs fun i h₁ h₂ => by simp [hs] at h₂; omega, hK⟩
  have hvs : ∀ j < r.exprs.length, nodeValue K s j = nodeValue K r j := fun j hj =>
    nodeValue_extend hK hEs hI.backward hI.exprsBelow j hj
  have hls : ∀ j < r.exprs.length, s.exprLegs K j = r.exprLegs K j := fun j hj =>
    exprLegs_extend hK hEs hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) j hj
  -- the white face, its content and its form
  obtain ⟨hfi, hget⟩ := m2White_get hw
  have hm := m2White_mem hw
  set W := r.m2White d
  set fi := r.m2WhiteIdx d
  have hWfi : r.faces[fi] = W := by
    have := List.getElem?_eq_getElem hfi; rw [hget] at this; exact (Option.some.inj this).symm
  obtain ⟨fm₀, hfm₀, hfn₀⟩ := hFS.2 W hm
  have hfo : s.formOfNode (s.contentOf fi) = some ((r.forms.find? fun fm => decide (fm.node = W.2.2)).getD fm₀) := by
    have hsm : (r.forms.find? fun fm => decide (fm.node = W.2.2)).isSome := by
      rw [List.find?_isSome]; exact ⟨fm₀, hfm₀, by simpa using hfn₀⟩
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hsm
    show r.forms.find? (fun fm => decide (fm.node = (r.faces.getD fi ([], [], 0)).2.2)) = _
    rw [List.getD_eq_getElem _ _ hfi, hWfi, hg]; rfl
  set fm := (r.forms.find? fun fm => decide (fm.node = W.2.2)).getD fm₀
  have hfmm : fm ∈ r.forms ∧ fm.node = W.2.2 := by
    have hsm : (r.forms.find? fun fm => decide (fm.node = W.2.2)).isSome := by
      rw [List.find?_isSome]; exact ⟨fm₀, hfm₀, by simpa using hfn₀⟩
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hsm
    have e : fm = g := by simp only [fm, hg, Option.getD_some]
    rw [e]
    exact ⟨List.mem_of_find?_eq_some hg, by simpa using List.find?_some hg⟩
  obtain ⟨hfm, hfn⟩ := hfmm
  have hFSr := (formsSound_iff K Kt r).mp hFS
  have hfs : s.FormSoundAt K Kt fm := by
    obtain ⟨h1, h2, h3, h4⟩ := hFSr.1 fm hfm
    exact ⟨h1, h2, by rw [hvs _ h2]; exact h3, by rw [hvs _ h1, hvs _ h2]; exact h4⟩
  obtain ⟨hfnl, hfml⟩ := form_lt hC hfm
  -- the split of the content
  obtain ⟨its, hl, hF⟩ := hI.contentItems _ hm
  have hFr := hF
  rw [m2White_reading] at hF
  have hcW : W.2.2 < r.exprs.length := by
    by_contra hc
    unfold Record.exprLegs at hl
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [legsFrom_eq, length_foldApp]; omega)] at hl
    cases hl
  obtain ⟨srcW, tgtW, heW, hsW, htW, honW⟩ := hI.typed _ hcW
  rw [hl] at heW
  cases heW
  have hWw := hI.contentWord _ hm
  rw [m2White_reading, List.flatMap_append] at hWw
  set n := (r.m2RotPre d).length with hn
  have hF₁ := List.forall₂_take n hF
  rw [List.take_left' rfl] at hF₁
  have hF₂ := List.forall₂_drop n hF
  rw [List.drop_left' rfl] at hF₂
  have hsplitI : its.flatten = (its.take n).flatten ++ (its.drop n).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  set T₁ := (its.take n).flatten with hT₁d
  set T₂ := (its.drop n).flatten with hT₂d
  have hlegc : r.exprLegs K W.2.2 = some ([], T₁ ++ T₂) := by rw [hl, hsplitI]
  have hwT : itemsWord r.program T₁ = itemsString r.program (r.m2RotItems d) := by
    rw [m2RotItems_eq, ← flatMap_itemWord]
    have e : itemsWord r.program T₁ ++ itemsWord r.program T₂ =
        (r.m2RotPre d).flatMap r.itemWord ++ (r.m2RotPost d).flatMap r.itemWord := by
      rw [← hWw, ← htW, hsplitI]; simp [itemsWord, List.flatMap_append]
    have hlen : (itemsWord r.program T₁).length = ((r.m2RotPre d).flatMap r.itemWord).length := by
      rw [sum_itemsWord_of_forall₂ r.program hF₁, length_flatMap_itemWord_m2r]
    exact (List.append_inj e hlen).1
  have hT₂w : itemsWord r.program T₂ = (r.m2RotPost d).flatMap r.itemWord := by
    have e : itemsWord r.program T₁ ++ itemsWord r.program T₂ =
        (r.m2RotPre d).flatMap r.itemWord ++ (r.m2RotPost d).flatMap r.itemWord := by
      rw [← hWw, ← htW, hsplitI]; simp [itemsWord, List.flatMap_append]
    have hlen : (itemsWord r.program T₁).length = ((r.m2RotPre d).flatMap r.itemWord).length := by
      rw [sum_itemsWord_of_forall₂ r.program hF₁, length_flatMap_itemWord_m2r]
    exact (List.append_inj e hlen).2
  have hT₁w : itemsWord r.program T₁ = (r.m2RotPre d).flatMap r.itemWord := by
    rw [hwT, m2RotItems_eq, ← flatMap_itemWord]
  have hneT : ∀ it ∈ T₁, it.word r.program ≠ [] := fun it hit =>
    item_word_ne_m2r hI.wordsNonempty (honW it (List.mem_append_right _ (hsplitI ▸ List.mem_append_left _ hit)))
  have honT : ∀ it ∈ T₁ ++ T₂, it.InProgram r.program := fun it hit => by
    rw [← hsplitI] at hit
    exact honW it (List.mem_append_right _ hit)
  obtain ⟨S, tgt, hl1, hl2⟩ := hI.formItems fm hfm
  rw [hfn, hlegc] at hl1
  cases hl1
  have hcS : s.exprLegs K fm.node = some ([], T₁ ++ T₂) := by rw [hls _ hfnl, hfn, hlegc]
  have hmS : s.exprLegs K fm.map = some (S, T₁ ++ T₂) := by rw [hls _ hfml, hl2]
  have hT₁s : itemsWord s.program T₁ = itemsWord r.program T₁ := by
    rw [hsp]; exact itemsWord_append_prog _ _ _ fun it hit => honT it (List.mem_append_left _ hit)
  have hw' : itemsWord s.program T₁ = WordNode.dualWord (s.program.word p) := by
    rw [hT₁s, hwT]; show _ = WordNode.dualWord (P'.word p); rw [hwp, dualWord_dualWord]
  have hneT' : ∀ it ∈ T₁, it.word s.program ≠ [] := by
    intro it hit
    rw [hsp, Item.word_append _ _ _ (honT it (List.mem_append_left _ hit))]
    exact hneT it hit
  have hne' : ∀ q < P'.length, P'.word q ≠ [] :=
    words_ne_pushAll hI.backward hI.wordsNonempty _ (fun x hx => by
      simp only [List.mem_map, List.mem_reverse] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hitems_lt y hy)
  have hpne : s.program.word p ≠ [] := hne' p hp
  have hr₁ : m2RotStage ops r d = s.rotFace ops fi p (s.program.word p).length := by
    simp only [m2RotStage, hw, ↓reduceIte]; rfl
  have hpon : MagicBlocks.OnWord letters (s.program.word p) := by
    have := hon p (by rw [hr₁]; unfold Record.rotFace; rw [hfo]; exact hp)
    rw [hr₁] at this; unfold Record.rotFace at this; rw [hfo] at this; exact this
  have hR : OptBank (fun s b => K.bank s (K.wire b)) true fm.right := fun b hb => (hI.formsInBanks fm hfm).1 b hb
  have hL : OptBank (fun s b => K.bank s (K.wire b)) false fm.left := fun b hb => (hI.formsInBanks fm hfm).2 b hb
  obtain ⟨hty, hlc, ⟨S', hlm⟩, hETf⟩ := rotFace_typed ops hrot MC hOs hfo hfs hR hL hp hpne hpon hcS hmS hw' hneT'
  -- the values
  have htc : (nodeValue K s fm.node).tgt = itemsWord s.program T₁ ++ itemsWord s.program T₂ := by
    obtain ⟨src, tgt', he, -, ht, -⟩ := hOs.typed fm.node hfnl
    rw [hcS] at he; cases he
    rw [← ht, itemsWord, List.flatMap_append]; rfl
  have htm : (nodeValue K s fm.map).tgt = itemsWord s.program T₁ ++ itemsWord s.program T₂ := by
    obtain ⟨src, tgt', he, -, ht, -⟩ := hOs.typed fm.map hfml
    rw [hmS] at he; cases he
    rw [← ht, itemsWord, List.flatMap_append]; rfl
  have hk : (s.program.word p).length = (itemsWord s.program T₁).length := by rw [hw', length_dualWord']
  have hwp' : s.program.word p = WordNode.dualWord (itemsWord s.program T₁) := by rw [hw', dualWord_dualWord]
  have hnodes : ∀ h ∈ s.forms, h.node < s.exprs.length := fun h hh => (form_lt hC hh).1
  have hfo' : s.formOfNode (s.contentOf fi) = some fm := hfo
  have spec := Record.rotFace_spec hdim PL ops MC (r := s) (by simpa [hs] using hfi) hfo' hfm hnodes hfs hR hL hwp'
    (hwp' ▸ hpon) htc (htm.trans htc.symm ▸ htm)
  rw [← hk] at spec
  obtain ⟨-, -, hsound, hval, -, hexs, hprs, hforms, hfaces, hgen⟩ := spec
  set R1 := s.rotFace ops fi p (s.program.word p).length with hR1
  rw [hr₁]
  set k := W.1.idxOf (r.graph.R (r.graph.L (r.m2z d))) with hkd
  have hWl : W.2.1.length = W.1.length := hI.facesNodup.2.2 W hm
  have hkl : k ≤ W.2.1.length := by rw [hWl]; exact List.idxOf_le_length
  have hVprog : (R1.rotDarts fi k).program = r.program ++ more := hprs.trans hsp
  have hVex : (R1.rotDarts fi k).exprs = r.exprs ++ rotateNodes ops s fm p (s.program.word p).length := hexs
  have hVrt : (R1.rotDarts fi k).rtrees = r.rtrees := by
    unfold Record.rtrees
    rw [show (R1.rotDarts fi k).vertexTrees = R1.vertexTrees from rfl,
      show (R1.rotDarts fi k).stretches = R1.stretches from rfl,
      (Record.shapeKept_rotFace s ops fi p _).vertexTrees, (Record.shapeKept_rotFace s ops fi p _).stretches]
  have hVfaces : (R1.rotDarts fi k).faces =
      r.faces.modify fi (fun f => (f.1.rotate k, f.2.1.rotate k, r.exprs.length + 4)) := by
    show R1.faces.modify fi _ = _
    rw [hfaces, modify_modify_same]
    rfl
  have hExt : r.Extends (R1.rotDarts fi k) := ⟨⟨more, hVprog⟩, ⟨_, hVex⟩⟩
  have hlsV : ∀ j < r.exprs.length, (R1.rotDarts fi k).exprLegs K j = r.exprLegs K j := fun j hj =>
    exprLegs_extend hK hExt hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) j hj
  have hvsV : ∀ j < r.exprs.length, nodeValue K (R1.rotDarts fi k) j = nodeValue K r j := fun j hj =>
    nodeValue_extend hK hExt hI.backward hI.exprsBelow j hj
  have hiw : ∀ it : RItem, it.node < r.program.length → (R1.rotDarts fi k).itemWord it = r.itemWord it :=
    fun it h => WBVisitKeys.itemWord_extend hVrt hVprog h
  have hwd : ∀ q < r.program.length, (R1.rotDarts fi k).program.word q = r.program.word q := fun q hq => by
    rw [hVprog]; exact WordProgram.word_append _ _ hq
  have hitw : ∀ l : List Item, (∀ x ∈ l, x.InProgram r.program) →
      itemsWord (R1.rotDarts fi k).program l = itemsWord r.program l := fun l hl' => by
    rw [hVprog]; exact itemsWord_append_prog _ _ _ hl'
  have hnode : ∀ f ∈ r.faces, ∀ it ∈ Record.faceReading f, it.node < r.program.length := by
    intro f hf it hit
    have hit' : it ∈ r.allItems := by
      unfold Record.faceReading at hit
      exact List.mem_flatMap.mpr ⟨_, hf, (List.reverse_perm _).flatten.subset hit⟩
    obtain ⟨t, ht, hit''⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hit')
    exact RTree.node_lt_of_ritems_m2r t (hI.treesBelow t ht) it hit''
  -- the pairs of items and legs, read on the new program
  have conv : ∀ (A : List RItem) (L : List (List Item)), (∀ it ∈ A, it.node < r.program.length) →
      (∀ l ∈ L, ∀ x ∈ l, x.InProgram r.program) →
      List.Forall₂ (fun (it : RItem) l => (itemsWord r.program l).length = (r.program.word it.node).length) A L →
      List.Forall₂ (fun (it : RItem) l => (itemsWord (R1.rotDarts fi k).program l).length =
        ((R1.rotDarts fi k).program.word it.node).length) A L := by
    intro A L hA hL h
    induction h with
    | nil => exact .nil
    | @cons a l A L hal _ ih =>
      refine .cons ?_ (ih (fun it hit => hA it (List.mem_cons_of_mem _ hit))
        (fun l' hl' => hL l' (List.mem_cons_of_mem _ hl')))
      rw [hitw l (hL l List.mem_cons_self), hwd _ (hA a List.mem_cons_self)]
      exact hal
  have honL : ∀ {c : ℕ} {L : List (List Item)}, r.exprLegs K c = some ([], L.flatten) →
      ∀ l ∈ L, ∀ x ∈ l, x.InProgram r.program := by
    intro c L hc l hl' x hx
    exact itemsOn_of_wellTyped hI.typed _ _ hc x (by simp only [List.nil_append]; exact List.mem_flatten.mpr ⟨l, hl', hx⟩)
  -- the reading of the rotated white face
  have hread : Record.faceReading (W.1.rotate k, W.2.1.rotate k, r.exprs.length + 4) =
      r.m2RotPost d ++ r.m2RotPre d := by
    unfold Record.faceReading Record.m2RotPre Record.m2RotPost
    simp only
    rw [List.rotate_eq_drop_append_take hkl, List.reverse_append, List.flatten_append]
  have hpre : ∀ it ∈ r.m2RotPre d ++ r.m2RotPost d, it.node < r.program.length := by
    rw [← m2White_reading]; exact hnode W hm
  have hc : s.contentOf fi = W.2.2 := by
    show (r.faces.getD fi ([], [], 0)).2.2 = W.2.2
    rw [List.getD_eq_getElem _ _ hfi, hWfi]
  refine ⟨fm, p, its, hfm, hfn, hfi, hget, rfl, hp, hVprog.trans hsp.symm, hVex, hVfaces, ?_, ?_, ?_, ?_, hF, ?_, hT₁w,
    hT₂w, ?_, ?_, hread⟩
  · exact (Record.shapeKept_rotFace s ops fi p _).vertexTrees
  · exact (Record.shapeKept_rotFace s ops fi p _).stretches
  · exact (Record.shapeKept_rotFace s ops fi p _).graph
  · rw [hfn]; exact hlegc
  · rw [← hT₁s]; exact hw'
  · show R1.exprLegs K (s.exprs.length + 4) = _
    rw [hlc]
  · show nodeValue K R1 (s.exprs.length + 4) = _
    rw [hval, hc, hvs _ hcW, hfn]

end Stage

end SymPlGH.Paper.Section14Record
