module

public import SymPlGH.Paper.Section14RecordMoveM2RunDeadClose
public import SymPlGH.Paper.Section14RecordMoveM2InvOp

/-!
# The contents after the closing (Lemma 14.8 on records, proof of Lemma 14.23)

The closing of the cups (`m2CloseStage`) keeps every content but the content `top`, which it closes at the letter
`pos` against the node for the dual of the string of `y`: the content after the closing has the target items before
the cut and after the closed `Y^∨ Y`. So when every other content of the record has the target items of its reading
and reads its strings, and the reading of the face of `top` is grouped along the items left by the closing, the
record after the closing has the items and the strings of its contents (`m2CloseStage_contents`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {r' : Record}

theorem forall₂_imp_mem_m2k {α β : Type} {P Q : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, (∀ a b, a ∈ l₁ → b ∈ l₂ → P a b → Q a b) → List.Forall₂ P l₁ l₂ →
      List.Forall₂ Q l₁ l₂
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, h, .cons hab hs =>
    .cons (h _ _ List.mem_cons_self List.mem_cons_self hab)
      (forall₂_imp_mem_m2k (fun a b ha hb => h a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)) hs)

/-- **The items and the strings of the contents after the closing.** -/
theorem m2CloseStage_contents (hK : K.DetachedLocal) (top pos y : ℕ) (hC₂ : RunInvCore K r')
    (hC'' : RunInvCore K (m2CloseStage true top pos y r'))
    (hold : ∀ f ∈ r'.faces, f.2.2 ≠ top → ∃ its : List (List Item), r'.exprLegs K f.2.2 = some ([], its.flatten) ∧
      List.Forall₂ (fun (it : RItem) l => (itemsWord r'.program l).length = (r'.program.word it.node).length)
        (Record.faceReading f) its ∧ (nodeValue K r' f.2.2).tgt = (Record.faceReading f).flatMap r'.itemWord)
    (htop : ∀ f ∈ r'.faces, f.2.2 = top → ∃ (T : List Item) (c e : List Item × List Item) (its : List (List Item)),
      r'.exprLegs K top = some ([], T) ∧ splitItems r'.program pos T = some c ∧
      splitItems r'.program (2 * (r'.program.word y).length) c.2 = some e ∧
      itemsWord r'.program e.1 = WordNode.dualWord (r'.program.word y) ++ r'.program.word y ∧
      its.flatten = c.1 ++ e.2 ∧
      List.Forall₂ (fun (it : RItem) l => (itemsWord r'.program l).length = (r'.program.word it.node).length)
        (Record.faceReading f) its ∧ itemsWord r'.program (c.1 ++ e.2) = (Record.faceReading f).flatMap r'.itemWord) :
    (m2CloseStage true top pos y r').ContentItems K ∧
      ∀ f ∈ (m2CloseStage true top pos y r').faces, (nodeValue K (m2CloseStage true top pos y r') f.2.2).tgt =
        (Record.faceReading f).flatMap (m2CloseStage true top pos y r').itemWord := by
  set n := r'.exprs.length with hn
  set P := r'.program with hP
  set pd := P.length with hpd
  set r'' := m2CloseStage true top pos y r' with hr''
  have hprog'' : r''.program = P ++ [.dual y] := rfl
  obtain ⟨E, hex''⟩ : ∃ E, r''.exprs = r'.exprs ++ E := ⟨_, rfl⟩
  have hfaces'' : r''.faces = r'.faces.map fun f => if f.2.2 = top then (f.1, f.2.1, n + 1) else f := rfl
  have hE'' : r'.Extends r'' := ⟨⟨[.dual y], hprog''⟩, ⟨E, hex''⟩⟩
  have hlegsE : ∀ j < n, r''.exprLegs K j = r'.exprLegs K j := fun j hj =>
    exprLegs_extend hK hE'' hC₂.backward hC₂.exprsBelow (itemsOn_of_wellTyped hC₂.typed) j hj
  have hvalE : ∀ j < n, nodeValue K r'' j = nodeValue K r' j := fun j hj =>
    nodeValue_extend hK hE'' hC₂.backward hC₂.exprsBelow j hj
  have hiw : ∀ l : List Item, (∀ x ∈ l, x.InProgram P) → itemsWord r''.program l = itemsWord P l :=
    fun l hl => by rw [hprog'']; exact itemsWord_append_prog _ _ _ hl
  have hT'' : r''.rtrees = r'.rtrees := (m2CloseStage_allItems true top pos y r').2
  have hitw : ∀ f ∈ r'.faces, ∀ it ∈ Record.faceReading f,
      r''.itemWord it = r'.itemWord it ∧ r''.program.word it.node = P.word it.node := by
    intro f hf it hit
    obtain ⟨t, ht, hti⟩ := List.mem_flatMap.mp (hC₂.itemsOfTrees it (mem_allItems_of_reading hf hit))
    have hnd := RTree.node_lt_of_ritems_m2r t (hC₂.treesBelow t ht) it hti
    exact ⟨itemWord_of_extends hT'' hprog'' hnd, by rw [hprog'', WordProgram.word_append _ _ hnd]⟩
  -- the transport of a grouped reading
  have htrans : ∀ f ∈ r'.faces, ∀ its : List (List Item), (∀ x ∈ its.flatten, x.InProgram P) →
      List.Forall₂ (fun (it : RItem) l => (itemsWord P l).length = (P.word it.node).length)
        (Record.faceReading f) its →
      List.Forall₂ (fun (it : RItem) l => (itemsWord r''.program l).length = (r''.program.word it.node).length)
        (Record.faceReading f) its := by
    intro f hf its hon hF
    refine forall₂_imp_mem_m2k (fun it l hit hl e => ?_) hF
    rw [hiw l fun x hx => hon x (List.mem_flatten.mpr ⟨l, hl, hx⟩), (hitw f hf it hit).2]
    exact e
  have hflat : ∀ f ∈ r'.faces, (Record.faceReading f).flatMap r''.itemWord =
      (Record.faceReading f).flatMap r'.itemWord := fun f hf => List.flatMap_congr fun it hit => (hitw f hf it hit).1
  have key : ∀ f ∈ r''.faces, (∃ its : List (List Item), r''.exprLegs K f.2.2 = some ([], its.flatten) ∧
      List.Forall₂ (fun (it : RItem) l => (itemsWord r''.program l).length = (r''.program.word it.node).length)
        (Record.faceReading f) its) ∧
      (nodeValue K r'' f.2.2).tgt = (Record.faceReading f).flatMap r''.itemWord := by
    intro f'' hf''
    rw [hfaces''] at hf''
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf''
    have hread : ∀ g : List ℕ × List (List RItem) × ℕ, g.2.1 = f.2.1 →
        Record.faceReading g = Record.faceReading f := fun g e => by unfold Record.faceReading; rw [e]
    by_cases ht : f.2.2 = top
    · simp only [ht, ↓reduceIte]
      rw [hread (f.1, f.2.1, n + 1) rfl]
      obtain ⟨T, c, e, its, hlT, hc, hce, hwe, hits, hF, hW⟩ := htop f hf ht
      have htn : top < n := lt_of_exprLegs_some hlT
      have honT : ∀ x ∈ T, x.InProgram P := fun x hx =>
        itemsOn_of_wellTyped hC₂.typed _ _ hlT x (by simpa using hx)
      obtain ⟨hcut, -⟩ := splitItems_spec' P pos T c hc
      obtain ⟨hcut', -⟩ := splitItems_spec' P _ c.2 e hce
      have honc2 : ∀ x ∈ c.2, x.InProgram P := fun x hx => honT x (by rw [hcut]; exact List.mem_append_right _ hx)
      have hone1 : ∀ x ∈ e.1, x.InProgram P := fun x hx =>
        honc2 x (by rw [hcut']; exact List.mem_append_left _ hx)
      have honce : ∀ x ∈ c.1 ++ e.2, x.InProgram P := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact honT x (by rw [hcut]; exact List.mem_append_left _ hx)
        · exact honc2 x (by rw [hcut']; exact List.mem_append_right _ hx)
      -- the legs of the content `top` in the record after the closing
      have hLtop : r''.LegsAt K top [] T := by
        obtain ⟨src, tgt, he, hs, htg, hon⟩ := hC''.typed top (by rw [hex'', List.length_append]; omega)
        rw [hlegsE top htn, hlT] at he
        cases he
        exact ⟨by rw [hlegsE top htn, hlT], hs, htg, hon⟩
      have hwpd : r''.program.word pd = WordNode.dualWord (P.word y) := by rw [hprog'']; exact word_dual_snoc P y
      have hc'' : splitItems r''.program pos T = some c := by rw [hprog'', splitItems_append' P _ _ T honT]; exact hc
      have hce'' : splitItems r''.program (2 * (r''.program.word pd).length) c.2 = some e := by
        rw [hwpd, length_dualWord_m2d, hprog'', splitItems_append' P _ _ _ honc2]; exact hce
      have hwe'' : itemsWord r''.program e.1 = r''.program.word pd ++ WordNode.dualWord (r''.program.word pd) := by
        rw [hwpd, dualWord_dualWord, hprog'', itemsWord_append_prog _ _ _ hone1, hwe]
      have hex2 : r''.exprs = r'.exprs ++ [ENode.close ((r'.forms.find? fun fm => fm.node == top).getD
          ⟨top, none, none, top⟩).map pos pd, .close top pos pd] := rfl
      have hlen'' : r''.exprs.length = n + 2 := by rw [hex2, List.length_append]; rfl
      have hget1 : r''.exprs[n + 1]'(by omega) = .close top pos pd := by
        rw [List.getElem_of_eq hex2 (by omega), List.getElem_append_right (by omega)]; simp [hn]
      obtain ⟨hl1, -, ht1, -⟩ := legsAt_close (r := r'') (by omega) hget1 (by omega) hLtop hc'' hce'' hwe''
      refine ⟨⟨its, by rw [hl1, hits], htrans f hf its (by rw [hits]; exact honce) hF⟩, ?_⟩
      show (nodeValue K r'' (n + 1)).tgt = _
      rw [← ht1, hiw _ honce, hW, hflat f hf]
    · simp only [ht, ↓reduceIte]
      obtain ⟨its, hl, hF, hW⟩ := hold f hf ht
      have hfn : f.2.2 < n := lt_of_exprLegs_some hl
      have hon : ∀ x ∈ its.flatten, x.InProgram P := fun x hx =>
        itemsOn_of_wellTyped hC₂.typed _ _ hl x (by simpa using hx)
      exact ⟨⟨its, by rw [hlegsE _ hfn, hl], htrans f hf its hon hF⟩, by rw [hvalE _ hfn, hW, hflat f hf]⟩
  exact ⟨fun f hf => (key f hf).1, fun f hf => (key f hf).2⟩

end SymPlGH.Paper.Section14Record
