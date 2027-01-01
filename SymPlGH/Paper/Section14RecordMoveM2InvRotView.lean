module

public import SymPlGH.Paper.Section14RecordMoveM2InvRotStage
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvNodes

/-!
# The readings of the contents after the rotation (Lemma 14.8 on records, proof of Lemma 14.23)

After the rotation of the content of the white face around `z` (`m2RotStage`), that content reads the items of the
darts before `R (L z)` and then those of the darts from `R (L z)` on: the reading of the face rotated
(`Record.m2View`). Every content of the rotated record has the target items of its view, item by item
(`m2RotStage_viewItems`), and reads the strings of the items of its view (`m2RotStage_viewWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {r : Record} {d : ℕ}

namespace Record

/-- **The view of a face after the rotation**: for the white face around `z`, when its content is rotated, the items
of the darts before `R (L z)` and then those of the darts from `R (L z)` on; the reading of the face otherwise. -/
def m2View (r : Record) (d : ℕ) (f : List ℕ × List (List RItem) × ℕ) : List RItem :=
  if r.m2Wrap d = true ∧ r.m2z d ∈ f.1 then
    (f.2.1.take (f.1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).reverse.flatten ++
      (f.2.1.drop (f.1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).reverse.flatten
  else Record.faceReading f

end Record

section View

variable {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The shape of the rotated record**: its expressions are the old ones and the nodes of the rotation of the form
of the content of the white face, which takes the last of them as its content, and its program has the node for the
dual string. -/
theorem m2RotStage_shape (hw : r.m2Wrap d = true) (hFS : r.FormsSound K Kt) :
    ∃ fm : BVForm, fm ∈ r.forms ∧ fm.node = (r.m2White d).2.2 ∧
      (m2RotStage ops r d).exprs = r.exprs ++ rotateNodes ops ({ r with program := (r.m2RotDual d).2 } : Record) fm
        (r.m2RotDual d).1 (((r.m2RotDual d).2.word (r.m2RotDual d).1).length) ∧
      (m2RotStage ops r d).faces = r.faces.modify (r.m2WhiteIdx d) (fun f => (f.1, f.2.1, r.exprs.length + 4)) ∧
      (m2RotStage ops r d).program = (r.m2RotDual d).2 ∧ (m2RotStage ops r d).rtrees = r.rtrees := by
  obtain ⟨hfi, hget⟩ := m2White_get hw
  have hm := m2White_mem hw
  have hWfi : r.faces[r.m2WhiteIdx d] = r.m2White d := by
    have := List.getElem?_eq_getElem hfi; rw [hget] at this; exact (Option.some.inj this).symm
  obtain ⟨fm₀, hfm₀, hfn₀⟩ := ((formsSound_iff K Kt r).mp hFS).2 _ hm
  have hsm : (r.forms.find? fun fm => decide (fm.node = (r.m2White d).2.2)).isSome := by
    rw [List.find?_isSome]; exact ⟨fm₀, hfm₀, by simpa using hfn₀⟩
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hsm
  set s : Record := { r with program := (r.m2RotDual d).2 } with hs
  have hfo : s.formOfNode (s.contentOf (r.m2WhiteIdx d)) = some g := by
    show r.forms.find? (fun fm => decide (fm.node = (r.faces.getD (r.m2WhiteIdx d) ([], [], 0)).2.2)) = _
    rw [List.getD_eq_getElem _ _ hfi, hWfi, hg]
  have hsk := Record.shapeKept_rotFace s ops (r.m2WhiteIdx d) (r.m2RotDual d).1
    (((r.m2RotDual d).2.word (r.m2RotDual d).1).length)
  have hr₁ : m2RotStage ops r d = s.rotFace ops (r.m2WhiteIdx d) (r.m2RotDual d).1
      (((r.m2RotDual d).2.word (r.m2RotDual d).1).length) := by
    simp only [m2RotStage, hw, ↓reduceIte]; rfl
  refine ⟨g, List.mem_of_find?_eq_some hg, by simpa using List.find?_some hg, ?_, ?_, ?_, ?_⟩
  · rw [hr₁]; unfold Record.rotFace; rw [hfo]; dsimp only
    simp only [Record.setForm, Record.setContent, Record.pushExprs_exprs]; rfl
  · rw [hr₁]; unfold Record.rotFace; rw [hfo]; dsimp only
    simp only [Record.setForm, Record.setContent, Record.pushExprs_faces]
    have e : s.exprs.length = r.exprs.length := rfl
    rw [e]
  · rw [hr₁]; unfold Record.rotFace; rw [hfo]; dsimp only
    simp only [Record.setForm, Record.setContent, Record.pushExprs_program]; rfl
  · rw [hr₁]; unfold Record.rtrees; rw [hsk.vertexTrees, hsk.stretches]

theorem forall₂_append_m2r {α β : Type} {R : α → β → Prop} {a b : List α} {c e : List β}
    (h₁ : List.Forall₂ R a c) (h₂ : List.Forall₂ R b e) : List.Forall₂ R (a ++ b) (c ++ e) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons h _ ih => exact .cons h ih

/-- The string of an item on an extended program, with the same trees. -/
theorem itemWord_of_extends {r₁ : Record} (hT : r₁.rtrees = r.rtrees) {more : WordProgram}
    (hp : r₁.program = r.program ++ more) {it : RItem} (hit : it.node < r.program.length) :
    r₁.itemWord it = r.itemWord it := by
  rw [itemWord_eq_wlpItemPair, itemWord_eq_wlpItemPair]
  have e : r₁.wlpItemPair it = r.wlpItemPair it := by simp only [Record.wlpItemPair, hT]
  rw [e]
  show crossWord r₁.program it.node _ = crossWord r.program it.node _
  simp only [crossWord, hp, WordProgram.word_append _ _ hit]

/-- **Every content of the rotated record has the target items of its view** and reads the strings of the items of
its view. -/
theorem m2RotStage_view (hI : RunInv K r) (hFS : r.FormsSound K Kt) (hK : K.DetachedLocal) :
    ∀ f ∈ (m2RotStage ops r d).faces, ∃ its : List (List SymPlGH.Paper.Section14Record.Item),
      (m2RotStage ops r d).exprLegs K f.2.2 = some ([], its.flatten) ∧
      List.Forall₂ (fun (it : RItem) (l : List SymPlGH.Paper.Section14Record.Item) =>
        (itemsWord (m2RotStage ops r d).program l).length = ((m2RotStage ops r d).program.word it.node).length)
        (r.m2View d f) its ∧
      (nodeValue K (m2RotStage ops r d) f.2.2).tgt = (r.m2View d f).flatMap (m2RotStage ops r d).itemWord := by
  cases hw : r.m2Wrap d
  · intro f hf
    rw [m2RotStage_of_not ops hw] at hf ⊢
    have hv : r.m2View d f = Record.faceReading f := by simp [Record.m2View, hw]
    obtain ⟨its, hl, hF⟩ := hI.contentItems f hf
    exact ⟨its, hl, hv ▸ hF, hv ▸ hI.contentWord f hf⟩
  have hC := hI.toCore
  obtain ⟨fm, hfm, hfn, hex, hfaces, hprog, hT⟩ := m2RotStage_shape ops hw hFS
  have hitems_lt : ∀ x ∈ r.m2RotItems d, x.1 < r.program.length := by
    intro x hx
    rw [m2RotItems_eq, List.mem_map] at hx
    obtain ⟨it, hit, rfl⟩ := hx
    have hit' : it ∈ r.allItems := by
      have : it ∈ Record.faceReading (r.m2White d) := by rw [m2White_reading]; exact List.mem_append_left _ hit
      unfold Record.faceReading at this
      exact List.mem_flatMap.mpr ⟨_, m2White_mem hw, (List.reverse_perm _).flatten.subset this⟩
    obtain ⟨t, ht, hit''⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hit')
    exact RTree.node_lt_of_ritems_m2r t (hI.treesBelow t ht) it hit''
  obtain ⟨-, ⟨more, hmore⟩, -, hwp⟩ := m2RotDual_spec (d := d) hI.backward (m2RotItems_ne hw) hitems_lt
  set r₁ := m2RotStage ops r d with hr₁
  have hp₁ : r₁.program = r.program ++ more := by rw [hprog, hmore]
  have hE : r.Extends r₁ := ⟨⟨more, hp₁⟩, ⟨_, hex⟩⟩
  have hval : ∀ j < r.exprs.length, nodeValue K r₁ j = nodeValue K r j := fun j hj =>
    nodeValue_extend hK hE hI.backward hI.exprsBelow j hj
  have hlegs : ∀ j < r.exprs.length, r₁.exprLegs K j = r.exprLegs K j := fun j hj =>
    exprLegs_extend hK hE hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) j hj
  have hcont : ∀ f ∈ r.faces, f.2.2 < r.exprs.length := fun f hf => by
    obtain ⟨its, hl, -⟩ := hI.contentItems f hf
    exact lt_of_exprLegs_some hl
  have hnode : ∀ f ∈ r.faces, ∀ it ∈ Record.faceReading f, it.node < r.program.length := by
    intro f hf it hit
    have hit' : it ∈ r.allItems := by
      unfold Record.faceReading at hit
      exact List.mem_flatMap.mpr ⟨_, hf, (List.reverse_perm _).flatten.subset hit⟩
    obtain ⟨t, ht, hit''⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hit')
    exact RTree.node_lt_of_ritems_m2r t (hI.treesBelow t ht) it hit''
  have hword : ∀ i < r.program.length, r₁.program.word i = r.program.word i := fun i hi => by
    rw [hp₁, WordProgram.word_append _ _ hi]
  -- the transport of the old items of a face
  have htrans : ∀ (R : List RItem) (its : List (List SymPlGH.Paper.Section14Record.Item)),
      (∀ it ∈ R, it.node < r.program.length) → (∀ l ∈ its, ∀ x ∈ l, x.InProgram r.program) →
      List.Forall₂ (fun (it : RItem) l => (itemsWord r.program l).length = (r.program.word it.node).length) R its →
      List.Forall₂ (fun (it : RItem) l => (itemsWord r₁.program l).length = (r₁.program.word it.node).length) R its := by
    intro R its hR hon hF
    induction hF with
    | nil => exact .nil
    | cons h₁ _ ih =>
      refine .cons ?_ (ih (fun it hit => hR it (List.mem_cons_of_mem _ hit))
        (fun l hl => hon l (List.mem_cons_of_mem _ hl)))
      rw [hp₁, itemsWord_append_prog _ _ _ (hon _ List.mem_cons_self), ← hp₁, hword _ (hR _ List.mem_cons_self), h₁]
  have hiw : ∀ (R : List RItem), (∀ it ∈ R, it.node < r.program.length) →
      R.flatMap r₁.itemWord = R.flatMap r.itemWord := fun R hR =>
    List.flatMap_congr fun it hit => itemWord_of_extends hT hp₁ (hR it hit)
  -- the faces
  obtain ⟨hfi, hget⟩ := m2White_get hw
  have hWm := m2White_mem hw
  have hWfi : r.faces[r.m2WhiteIdx d] = r.m2White d := by
    have := List.getElem?_eq_getElem hfi; rw [hget] at this; exact (Option.some.inj this).symm
  have hzW : r.m2z d ∈ (r.m2White d).1 := by
    have := List.findIdx_getElem (xs := r.faces)
      (p := fun f : List ℕ × List (List RItem) × ℕ => decide (r.m2z d ∈ f.1)) (w := hfi)
    rw [← hWfi]; simp only [decide_eq_true_eq] at this; exact this
  have honeZ := filter_mem_length_le r.faces Prod.fst (r.m2z d) hI.facesNodup.1
  intro f hf
  rw [hfaces, modify_eq_map_ite hC.contentsFree.1 hfi, hWfi, List.mem_map] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := hf
  by_cases hc : f₀.2.2 = (r.m2White d).2.2
  · -- the white face
    have hf₀W : f₀ = r.m2White d := List.inj_on_of_nodup_map hC.contentsFree.1 hf₀ hWm hc
    subst hf₀W
    simp only [hc, ↓reduceIte]
    have hv : r.m2View d ((r.m2White d).1, (r.m2White d).2.1, r.exprs.length + 4) =
        r.m2RotPost d ++ r.m2RotPre d := by
      simp only [Record.m2View, hw, hzW, and_self, ↓reduceIte]; rfl
    rw [hv]
    obtain ⟨its, hl, hF⟩ := hI.contentItems _ hWm
    rw [m2White_reading] at hF
    set n := (r.m2RotPre d).length
    have hF₁ := List.forall₂_take n hF
    have hF₂ := List.forall₂_drop n hF
    rw [List.take_left' rfl] at hF₁
    rw [List.drop_left' rfl] at hF₂
    have hc0 := hcont _ hWm
    obtain ⟨src, tgt, he, hs, ht, hon⟩ := hI.typed _ hc0
    rw [hl] at he; cases he
    have honl : ∀ l ∈ its, ∀ x ∈ l, x.InProgram r.program := fun l hl' x hx =>
      hon x (List.mem_append_right _ (List.mem_flatten.mpr ⟨l, hl', hx⟩))
    have hsplit : its.flatten = (its.take n).flatten ++ (its.drop n).flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    have hpreN : ∀ it ∈ r.m2RotPre d, it.node < r.program.length := fun it hit =>
      hnode _ hWm it (by rw [m2White_reading]; exact List.mem_append_left _ hit)
    have hpostN : ∀ it ∈ r.m2RotPost d, it.node < r.program.length := fun it hit =>
      hnode _ hWm it (by rw [m2White_reading]; exact List.mem_append_right _ hit)
    have hW := hI.contentWord _ hWm
    rw [m2White_reading, List.flatMap_append] at hW
    have e : itemsWord r.program (its.take n).flatten ++ itemsWord r.program (its.drop n).flatten =
        (r.m2RotPre d).flatMap r.itemWord ++ (r.m2RotPost d).flatMap r.itemWord := by
      rw [← hW, ← ht, hsplit]; simp [itemsWord, List.flatMap_append]
    have hlen : (itemsWord r.program (its.take n).flatten).length = ((r.m2RotPre d).flatMap r.itemWord).length := by
      rw [sum_itemsWord_of_forall₂ r.program hF₁, length_flatMap_itemWord_m2r]
    obtain ⟨eA, eB⟩ := List.append_inj e hlen
    -- the rotation node
    have hnl : r₁.exprs.length = r.exprs.length + 5 := by rw [hex, List.length_append]; rfl
    have hget4 : r₁.exprs[r.exprs.length + 4]'(by omega) =
        .rotate fm.node (((r.m2RotDual d).2.word (r.m2RotDual d).1).length) := by
      rw [List.getElem_of_eq hex (by omega), List.getElem_append_right (by omega)]
      simp [rotateNodes]
    have hLold : r₁.LegsAt K fm.node [] its.flatten := by
      refine ⟨by rw [hlegs _ (hfn ▸ hc0), hfn, hl], ?_, ?_, ?_⟩
      · rw [hval _ (hfn ▸ hc0), hfn, ← hs]; rfl
      · rw [hval _ (hfn ▸ hc0), hfn, ← ht, hp₁]
        exact itemsWord_append_prog _ _ _ fun x hx => hon x (List.mem_append_right _ hx)
      · intro x hx; rw [hp₁]; exact (hon x hx).append _
    have hne₁ : ∀ x ∈ (its.take n).flatten, x.word r₁.program ≠ [] := by
      intro x hx
      have hx' := hon x (List.mem_append_right _ (by rw [hsplit]; exact List.mem_append_left _ hx))
      rw [hp₁, Item.word_append _ _ _ hx']
      exact item_word_ne_m2r hI.wordsNonempty hx'
    have hk : (itemsWord r₁.program (its.take n).flatten).length =
        ((r.m2RotDual d).2.word (r.m2RotDual d).1).length := by
      rw [hp₁, itemsWord_append_prog _ _ _ fun x hx =>
          hon x (List.mem_append_right _ (by rw [hsplit]; exact List.mem_append_left _ hx)),
        eA, hwp, length_dualWord', flatMap_itemWord]; rfl
    have hsp : splitItems r₁.program (((r.m2RotDual d).2.word (r.m2RotDual d).1).length) its.flatten =
        some ((its.take n).flatten, (its.drop n).flatten) := by
      rw [← hk, hsplit]; exact splitItems_of_append _ _ _ hne₁
    have hL4 := legsAt_rotate (r := r₁) (by omega) hget4 (by rw [hfn]; omega) hLold hsp
    obtain ⟨l4, -, t4, -⟩ := hL4
    refine ⟨its.drop n ++ its.take n, by rw [l4, List.flatten_append], ?_, ?_⟩
    · refine forall₂_append_m2r ?_ ?_
      · exact htrans _ _ hpostN (fun l hl' => honl l (List.mem_of_mem_drop hl')) hF₂
      · exact htrans _ _ hpreN (fun l hl' => honl l (List.mem_of_mem_take hl')) hF₁
    · show (nodeValue K r₁ (r.exprs.length + 4)).tgt = _
      rw [← t4, List.flatMap_append, hiw _ hpostN, hiw _ hpreN, ← eA, ← eB, hp₁,
        itemsWord_append_prog _ _ _ fun x hx => hon x (List.mem_append_right _ (by
          simp only [List.mem_append] at hx
          rcases hx with hx | hx
          · rw [hsplit]; exact List.mem_append_right _ hx
          · rw [hsplit]; exact List.mem_append_left _ hx))]
      simp [itemsWord, List.flatMap_append]
  · -- another face
    simp only [hc, ↓reduceIte]
    have hzf : ¬ r.m2z d ∈ f₀.1 := fun hz => hc (by
      rw [eq_of_filter_length_le honeZ hf₀ hWm (by simpa using hz) (by simpa using hzW)])
    have hv : r.m2View d f₀ = Record.faceReading f₀ := by simp [Record.m2View, hzf]
    rw [hv]
    obtain ⟨its, hl, hF⟩ := hI.contentItems f₀ hf₀
    have hc0 := hcont f₀ hf₀
    obtain ⟨src, tgt, he, -, -, hon⟩ := hI.typed _ hc0
    rw [hl] at he; cases he
    refine ⟨its, by rw [hlegs _ hc0, hl], htrans _ _ (hnode f₀ hf₀) (fun l hl' x hx =>
      hon x (List.mem_append_right _ (List.mem_flatten.mpr ⟨l, hl', hx⟩))) hF, ?_⟩
    rw [hval _ hc0, hI.contentWord f₀ hf₀, hiw _ (hnode f₀ hf₀)]

end View

end SymPlGH.Paper.Section14Record
