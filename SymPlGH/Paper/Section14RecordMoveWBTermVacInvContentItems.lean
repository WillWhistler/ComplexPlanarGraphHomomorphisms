module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvContent

/-!
# The unshaded bigon on records: the items of the contents and forms after the vacuum step (Theorem 14.10)

After the vacuum step every content has its target items item by item of its reading (`Record.ContentItems`): the
emitted vector the items of the old content with the dual of `M` added to the near side of the crossing, the content
of the face beyond those of the old content with `M` added to the far side; and every form has the target items of its
node at its map (`vacFull_contentItems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}

theorem forall₂_app_vi {α β : Type} {R : α → β → Prop} :
    ∀ {a : List α} {b : List β} {c : List α} {d : List β}, List.Forall₂ R a b → List.Forall₂ R c d →
      List.Forall₂ R (a ++ c) (b ++ d)
  | [], [], _, _, .nil, h => h
  | _ :: _, _ :: _, _, _, .cons h t, h' => .cons h (forall₂_app_vi t h')

theorem forall₂_transfer {ws ws' : WordProgram} (more : WordProgram) (hw : ws' = ws ++ more) :
    ∀ {Y : List RItem} {its : List (List Item)},
      List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord ws l).length = (ws.word it.node).length) Y its →
      (∀ it ∈ Y, it.node < ws.length) → (∀ l ∈ its, ∀ x ∈ l, x.InProgram ws) →
      List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord ws' l).length = (ws'.word it.node).length) Y its
  | [], [], .nil, _, _ => .nil
  | it :: Y, l :: its, .cons h t, hY, hl => by
    refine .cons ?_ (forall₂_transfer more hw t (fun x hx => hY x (List.mem_cons_of_mem _ hx))
      (fun l' hl' => hl l' (List.mem_cons_of_mem _ hl')))
    rw [hw, itemsWord_append_prog _ _ _ (hl l List.mem_cons_self), WordProgram.word_append _ _ (hY it List.mem_cons_self)]
    exact h

theorem forall₂_split_vi {R : RItem → List Item → Prop} {A B : List RItem} {its : List (List Item)}
    (h : List.Forall₂ R (A ++ B) its) :
    List.Forall₂ R A (its.take A.length) ∧ List.Forall₂ R B (its.drop A.length) := by
  have h₁ := List.forall₂_take A.length h
  have h₂ := List.forall₂_drop A.length h
  simp only [List.take_left', List.drop_left'] at h₁ h₂
  exact ⟨by simpa using h₁, by simpa using h₂⟩

theorem flatten_split_vi {α : Type} (l : List (List α)) (n : ℕ) : l.flatten = (l.take n).flatten ++ (l.drop n).flatten := by
  rw [← List.flatten_append, List.take_append_drop]

/-- **The items of the contents and of the forms after the vacuum step.** -/
theorem vacFull_contentItems (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a) :
    (r.vacFull ops i).ContentItems K ∧ ∀ g ∈ (r.vacFull ops i).forms, ∃ src tgt,
      (r.vacFull ops i).exprLegs K g.node = some ([], tgt) ∧ (r.vacFull ops i).exprLegs K g.map = some (src, tgt) := by
  have hS := C.stage
  obtain ⟨-, -, ⟨fm, hfm, -, -⟩, ⟨fm₂, hfm₂, -, -⟩⟩ := vac_inputs C hF
  rcases hL : fm.left with _ | N
  · rw [vacFull_eq_none ops hfm hL]; exact ⟨hS.contentItems, hS.formItems⟩
  obtain ⟨hmem, hnode⟩ := vac_formOfNode_mem hfm
  obtain ⟨hmem₂, hnode₂⟩ := vac_formOfNode_mem hfm₂
  obtain ⟨hA, O₂, -, -, -, -, -, -, -, ext₂, -, keepL₂, its, hits, hfa, hdV, ⟨Sd, hdM⟩⟩ :=
    vac_disk_stage C hF hK hdim PL ops M hbl hvac hfm hL
  obtain ⟨⟨new, hFS⟩, -, -, O', -, -, -, -, -, -, -, extR, its₁, its₂, hl₀, hfa₁, hfa₂, hbN, ⟨Sb, hbM⟩⟩ :=
    vac_beyond_stage C hF hK hdim PL ops hrot M hbl hvac hfm hL hfm₂
  set r₁ := r.vacTrees i (K.wire N) with hr₁
  set r₂ := vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm r₁ with hr₂
  set r' := r.vacFull ops i with hr'
  have hO : OldExprs K r := ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩
  have ext₂' : r₂.Extends r' := hFS.extends_
  have hl₂ : r₁.exprs.length ≤ r₂.exprs.length := hA.applyExtends.length_le
  have Lold : ∀ j < r.exprs.length, r'.exprLegs K j = r.exprLegs K j := fun j hj =>
    exprLegs_extend hK extR hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) j hj
  have L₂ : ∀ j < r₂.exprs.length, r'.exprLegs K j = r₂.exprLegs K j := fun j hj =>
    exprLegs_extend hK ext₂' O₂.backward O₂.below (itemsOn_of_wellTyped O₂.typed) j hj
  have hdV' : r'.exprLegs K (vacDiskNode r.exprs.length fm.right) =
      some ([], its.flatten ++ [Item.node r₁.program.length false]) := by rw [L₂ _ hA.node_new.2]; exact hdV
  have hdM' : r'.exprLegs K (vacDiskMap r.exprs.length fm.right) =
      some (Sd, its.flatten ++ [Item.node r₁.program.length false]) := by rw [L₂ _ hA.map_new.2]; exact hdM
  obtain ⟨more, hmore⟩ := extR.program
  have hfi := C.site.fi_lt
  have hfj := C.site.fj_lt
  have hne := C.site.ne
  have memF : ∀ k (hk : k < r.faces.length), r.faces.getD k ([], [], 0) ∈ r.faces := fun k hk => by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
  have nodeLt : ∀ k (hk : k < r.faces.length), ∀ it ∈ Record.faceReading (r.faces.getD k ([], [], 0)),
      it.node < r.program.length := fun k hk it hit => vac_item_node_lt hS (vac_mem_allItems_of_face (memF k hk) hit)
  have onOf : ∀ {j : ℕ} {S T : List Item}, j < r.exprs.length → r.exprLegs K j = some (S, T) →
      ∀ x ∈ T, x.InProgram r.program := fun hj h => items_inProgram_of_legs hS.typed hj h
  have onL : ∀ {T : List (List Item)} {j : ℕ} {S : List Item}, j < r.exprs.length → r.exprLegs K j = some (S, T.flatten) →
      ∀ l ∈ T, ∀ x ∈ l, x.InProgram r.program := fun hj h l hl x hx =>
    onOf hj h x (List.mem_flatten.mpr ⟨l, hl, hx⟩)
  have cLt : ∀ k (hk : k < r.faces.length), (r.faces.getD k ([], [], 0)).2.2 < r.exprs.length := fun k hk => by
    obtain ⟨g, hg', e⟩ := hF.2 _ (memF k hk); rw [← e]; exact (hF.1 g hg').1
  obtain ⟨hlen₁, hparts, hoth, ⟨A, hA₀, hA₁, hAw⟩, ⟨B, hB₂, hB₀, hB₁, hBw⟩⟩ := vac_readings C (K.wire N)
  -- the faces of `r'`, index by index
  have hfaceR : ∀ k < r.faces.length, (r'.faces.getD k ([], [], 0)).2.1 = (r₁.faces.getD k ([], [], 0)).2.1 ∧
      (r'.faces.getD k ([], [], 0)).2.2 = if k = r.vacFaceIdx (r.graph.vacKb i) then
        (vacRotStep ops r (r.vacSplit i (K.wire N)).2 (vacJuxtStep ops N r.program.length
          (vacRotStep ops r (r.vacSplit i (K.wire N)).1 (r₂, fm₂)))).2.node
        else if k = r.vacFaceIdx i then vacDiskNode r.exprs.length fm.right else (r.faces.getD k ([], [], 0)).2.2 := by
    intro k hk
    have hk₁ : k < r₁.faces.length := by rw [hlen₁]; exact hk
    have hk₂ : k < r₂.faces.length := by rw [hA.faces, List.length_modify]; exact hk₁
    rw [hFS.faces, getD_modify_lt _ _ _ _ _ hk₂, hA.faces, getD_modify_lt _ _ _ _ _ hk₁]
    by_cases hj : r.vacFaceIdx (r.graph.vacKb i) = k
    · subst hj; simp [hne, (hparts _).2.1]
    · by_cases hi : r.vacFaceIdx i = k
      · subst hi; simp [hj, Ne.symm hj]
      · simp only [hj, hi, ↓reduceIte, Ne.symm hj, Ne.symm hi, true_and]; exact (hparts k).2.1
  -- the words of the new nodes
  have hpQ : r'.program.word (vacNode r.program.length (r.vacCross i)) =
      [K.wire N] ++ ((r.vacCross i).elim [] fun x => crossWord r.program x.2.1 x.2.2) :=
    vacFull_word_pQ C (K.wire N) (vacFull_ext_trees ops hfm hL)
  have hpA₁ : r.program.length < r₁.program.length := by
    rw [hr₁, vacTrees_program]; rcases r.vacCross i with _ | ⟨κ, p, _ | _⟩ <;> simp [vacNodes]
  have wA : r'.program.word r.program.length = [K.wire N] := by
    rw [(hA.applyExtends.vacTrans ext₂').word _ hpA₁, vacTrees_word_pA]
  have wD : (r'.program.word r₁.program.length).length = 1 := by
    obtain ⟨hp₂, -, -⟩ := vacDiskStep_parts ops ops.unitTag r.program.length (r.vacFaceIdx i) fm r₁
    have hlt : r₁.program.length < r₂.program.length := by rw [hp₂]; simp
    rw [ext₂'.word _ hlt, hp₂, ← List.append_assoc, WordProgram.word_append _ _ (by simp), word_snoc]
    simp only [WordNode.read, WordNode.dualWord, List.length_map, List.length_reverse]
    rw [hr₁, vacTrees_word_pA]; rfl
  have crLen : ((r.vacCross i).elim [] fun x => crossWord r.program x.2.1 x.2.2).length =
      ((r.vacOldFar i).flatMap r.itemWord).length := by rw [vac_oldFar_words C]
  have crLen' : ((r.vacCross i).elim [] fun x => crossWord r.program x.2.1 x.2.2).length =
      ((r.vacOldNear i).flatMap r.itemWord).length := by
    rw [vac_oldNear_words C]; simp [WordNode.dualWord]
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
    have hk' : k < r.faces.length := by
      have : r'.faces.length = r.faces.length := by
        rw [hFS.faces, List.length_modify, hA.faces, List.length_modify, hlen₁]
      rw [← this]; exact hk
    obtain ⟨e₂, e₃⟩ := hfaceR k hk'
    rw [List.getD_eq_getElem _ _ hk] at e₂ e₃
    have hrd : Record.faceReading r'.faces[k] = Record.faceReading (r₁.faces.getD k ([], [], 0)) := by
      unfold Record.faceReading; rw [e₂]
    rw [e₃, hrd]
    by_cases hj : k = r.vacFaceIdx (r.graph.vacKb i)
    · subst hj
      rw [if_pos rfl, hB₁]
      have hY₂ : (r.vacSplit i (K.wire N)).2 = r.vacOldFar i ++ B := hB₂
      rw [hY₂] at hfa₂
      obtain ⟨hF₁, hF₂⟩ := forall₂_split_vi hfa₂
      have hc₂ : fm₂.node < r.exprs.length := (hF.1 fm₂ hmem₂).1
      have hon := onL hc₂ hl₀
      have hon₁ : ∀ l ∈ its₁, ∀ x ∈ l, x.InProgram r.program := fun l hl => hon l (List.mem_append_left _ hl)
      have hon₂ : ∀ l ∈ its₂, ∀ x ∈ l, x.InProgram r.program := fun l hl => hon l (List.mem_append_right _ hl)
      have nY : ∀ it ∈ Record.faceReading (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)),
          it.node < r.program.length := nodeLt _ hfj
      rw [hB₀] at nY
      refine ⟨its₁ ++ [[Item.node r.program.length false] ++ (its₂.take (r.vacOldFar i).length).flatten] ++
        its₂.drop (r.vacOldFar i).length, ?_, ?_⟩
      · rw [hbN, flatten_split_vi its₂ (r.vacOldFar i).length]
        simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
      · rw [List.append_assoc]
        refine forall₂_app_vi (forall₂_transfer more hmore hfa₁ (fun it h => nY it (by simp [h]))
          hon₁) (List.Forall₂.cons ?_ (forall₂_transfer more hmore hF₂ (fun it h => nY it (by simp [h]))
            (fun l hl x hx => hon₂ l (List.mem_of_mem_drop hl) x hx)))
        simp only [Record.vacFar]
        rw [hpQ, itemsWord_app_vi, List.length_append, List.length_append]
        have e1 : (itemsWord r'.program [Item.node r.program.length false]).length = 1 := by
          simp [itemsWord, Item.word, wA]
        have e2 : (itemsWord r'.program (List.take (r.vacOldFar i).length its₂).flatten).length =
            ((r.vacCross i).elim [] fun x => crossWord r.program x.2.1 x.2.2).length := by
          rw [hmore, itemsWord_append_prog _ _ _ (fun x hx => by
            obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx; exact hon₂ l (List.mem_of_mem_take hl) x hx),
            length_itemsWord_forall₂ r hF₁, ← crLen]
        rw [e1, e2]; simp
    · rw [if_neg hj]
      by_cases hi : k = r.vacFaceIdx i
      · subst hi
        rw [if_pos rfl, hA₁]
        rw [hA₀] at hfa
        obtain ⟨hF₁, hF₂⟩ := forall₂_split_vi hfa
        have hc₁ : fm.node < r.exprs.length := (hF.1 fm hmem).1
        have hon := onL hc₁ hits
        have nY : ∀ it ∈ Record.faceReading (r.faces.getD (r.vacFaceIdx i) ([], [], 0)),
            it.node < r.program.length := nodeLt _ hfi
        rw [hA₀] at nY
        refine ⟨its.take A.length ++ [(its.drop A.length).flatten ++ [Item.node r₁.program.length false]], ?_, ?_⟩
        · rw [hdV', flatten_split_vi its A.length]
          simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
        · refine forall₂_app_vi (forall₂_transfer more hmore hF₁ (fun it h => nY it (by simp [h]))
            (fun l hl x hx => hon l (List.mem_of_mem_take hl) x hx)) (List.Forall₂.cons ?_ .nil)
          simp only [Record.vacNear]
          rw [hpQ, itemsWord_app_vi, List.length_append, List.length_append]
          have e1 : (itemsWord r'.program [Item.node r₁.program.length false]).length = 1 := by
            simp [itemsWord, Item.word, wD]
          have e2 : (itemsWord r'.program (List.drop A.length its).flatten).length =
              ((r.vacCross i).elim [] fun x => crossWord r.program x.2.1 x.2.2).length := by
            rw [hmore, itemsWord_append_prog _ _ _ (fun x hx => by
              obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx; exact hon l (List.mem_of_mem_drop hl) x hx),
              length_itemsWord_forall₂ r hF₂, ← crLen']
          rw [e1, e2]; simp [WordNode.dualWord]; omega
      · rw [if_neg hi]
        obtain ⟨he, -⟩ := hoth k hk' hi hj
        obtain ⟨its₀, hl₀', hfa₀⟩ := hS.contentItems _ (memF k hk')
        refine ⟨its₀, by rw [Lold _ (cLt k hk'), hl₀'], ?_⟩
        rw [he]
        exact forall₂_transfer more hmore hfa₀ (nodeLt k hk') (onL (cLt k hk') hl₀')
  · rw [hFS.forms] at hg
    rcases mem_forms_replace hg with rfl | ⟨hg, -⟩
    · exact ⟨Sb, _, hbN, hbM⟩
    · rw [hA.forms] at hg
      rcases mem_forms_replace hg with rfl | ⟨hg, -⟩
      · exact ⟨Sd, _, hdV', hdM'⟩
      · obtain ⟨src, tgt, h₁, h₂⟩ := hS.formItems g hg
        exact ⟨src, tgt, by rw [Lold _ (hF.1 g hg).1, h₁], by rw [Lold _ (hF.1 g hg).2.1, h₂]⟩

end SymPlGH.Paper.Section14Record
