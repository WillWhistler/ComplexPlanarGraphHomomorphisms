module

public import SymPlGH.Paper.Section14RecordMoveShadedFormsValue

/-!
# The juxtaposition of the two contents with their forms (proof of Lemma 14.23, `Boxes`, juxtaposition)

The letters of the bank wires of the new form and of the two old ones are written to the program (`sbWireNodes`),
then the gathering map of the kit on them and the nodes `juxtNodes` (`Record.sbJuxt`). The new content of the first
face is the tensor product of the two old contents, with a sound form found for it, keeping the invariants of a
rotated face; the earlier nodes keep their values (`sbJuxt_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem backward_append_letters_sb {ws : WordProgram} (hB : Backward ws) :
    ∀ ls : List (WordNode ℕ ℕ), (∀ n ∈ ls, ∃ a b, n = .letter a b) → Backward (ws ++ ls)
  | [], _ => by simpa using hB
  | n :: ls, h => by
    obtain ⟨a, b, rfl⟩ := h n List.mem_cons_self
    have h₁ : Backward (ws ++ [WordNode.letter a b]) :=
      backward_snoc hB (fun _ _ e => by cases e) (fun _ e => by cases e)
    have := backward_append_letters_sb h₁ ls fun m hm => h m (List.mem_cons_of_mem _ hm)
    simpa [List.append_assoc] using this

theorem sbWireNodes_letters (K : RecordKit) (bs : List ℕ) :
    ∀ n ∈ Record.sbWireNodes K bs, ∃ a b, n = .letter a b := by
  intro n hn
  simp only [Record.sbWireNodes, List.mem_map] at hn
  obtain ⟨b, -, rfl⟩ := hn
  exact ⟨_, _, rfl⟩

/-- **The letter nodes of the bank wires read the letters of the wires.** -/
theorem word_sbWireNodes (K : RecordKit) : ∀ (bs : List ℕ) (ws : WordProgram) (i : ℕ) (hi : i < bs.length),
    (ws ++ Record.sbWireNodes K bs).word (ws.length + i) = [K.wire bs[i]]
  | [], _, _, hi => by simp at hi
  | b :: bs, ws, 0, _ => by
    simp only [Record.sbWireNodes, List.map_cons, Nat.add_zero, List.getElem_cons_zero]
    rw [show ws ++ WordNode.letter (K.wire b).1 (K.wire b).2 :: List.map (fun b => WordNode.letter (K.wire b).1
        (K.wire b).2) bs = (ws ++ [WordNode.letter (K.wire b).1 (K.wire b).2]) ++
        List.map (fun b => WordNode.letter (K.wire b).1 (K.wire b).2) bs by simp,
      WordProgram.word_append _ _ (by simp), word_snoc]
    rfl
  | b :: bs, ws, i + 1, hi => by
    have := word_sbWireNodes K bs (ws ++ [WordNode.letter (K.wire b).1 (K.wire b).2]) i (by simpa using hi)
    simp only [List.length_append, List.length_singleton] at this
    simp only [Record.sbWireNodes, List.map_cons, List.getElem_cons_succ]
    rw [show ws.length + (i + 1) = ws.length + 1 + i by omega]
    rw [show ws ++ WordNode.letter (K.wire b).1 (K.wire b).2 :: List.map (fun b => WordNode.letter (K.wire b).1
        (K.wire b).2) bs = (ws ++ [WordNode.letter (K.wire b).1 (K.wire b).2]) ++
        List.map (fun b => WordNode.letter (K.wire b).1 (K.wire b).2) bs by simp]
    exact this

theorem legWord_singletons (ws : WordProgram) (w : ℕ → Letter) :
    ∀ L : List ℕ, (∀ x ∈ L, ws.word x = [w x]) → legWord ws L = L.map w
  | [], _ => rfl
  | x :: L, h => by
    have := legWord_singletons ws w L fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [legWord, List.flatMap_cons, List.map_cons] at this ⊢
    rw [h x List.mem_cons_self, this]; rfl

/-- **The letter nodes of a stretch of bank wires read their letters.** -/
theorem legWord_sbWireNodes (K : RecordKit) (bs : List ℕ) (ws : WordProgram) (k m : ℕ) (hkm : k + m ≤ bs.length) :
    legWord (ws ++ Record.sbWireNodes K bs) ((List.range m).map (ws.length + k + ·)) =
      ((bs.drop k).take m).map K.wire := by
  rw [legWord_singletons _ (fun x => K.wire (bs.getD (x - ws.length) 0)) _ (fun x hx => by
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [show ws.length + k + j = ws.length + (k + j) by omega, word_sbWireNodes K bs ws _ (by omega)]
    simp only [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k + j < bs.length by omega),
      Option.getD_some])]
  apply List.ext_getElem (by simp; omega)
  intro j h₁ h₂
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  rw [show ws.length + k + j - ws.length = k + j by omega, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show k + j < bs.length by simp at h₁; omega), Option.getD_some]

theorem sb_baseOf_shape (ops : KitFormOps K Kt letters bank Gen) {R L : Option ℕ} (hR : OptBank bank true R)
    (hL : OptBank bank false L) : (K.baseOf R L).src = [] ∧ (K.baseOf R L).tgt = K.baseWordOf R L := by
  obtain ⟨a1, a2⟩ := optBase_shape ops hR
  obtain ⟨b1, b2⟩ := optBase_shape ops hL
  rw [optBase_baseOf]
  refine ⟨?_, ?_⟩
  · show (optBase K R).src ++ (optBase K L).src = []
    rw [a1, b1]; rfl
  · show (optBase K R).tgt ++ (optBase K L).tgt = _
    rw [a2, b2]; rfl

theorem sbOptWires_map (K : RecordKit) (R L : Option ℕ) : (Record.sbOptWires R L).map K.wire = K.baseWordOf R L := by
  simp [Record.sbOptWires, RecordKit.baseWordOf]

theorem optBank_mem {bank : Bool → ℕ → Prop} {R L : Option ℕ} (hR : OptBank bank true R)
    (hL : OptBank bank false L) : ∀ b ∈ Record.sbOptWires R L, ∃ σ, bank σ b := by
  intro b hb
  simp only [Record.sbOptWires, List.mem_append, Option.mem_toList] at hb
  rcases hb with hb | hb
  · exact ⟨true, hR b hb⟩
  · exact ⟨false, hL b hb⟩

/-- **The juxtaposition of the contents of two faces with their forms** (proof of Lemma 14.23, `Boxes`): the new
content of the face `fB` is the node `|exprs| + 4`, the tensor product of the two old contents, with the sound form
of the gathered wires, keeping the invariants of a rotated face; the earlier nodes keep their values. -/
theorem sbJuxt_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (ops : KitFormOps K Kt letters bank Gen)
    {s : Record} {fB fD : ℕ} {f₁ f₂ : BVForm} (h₁ : FaceRot K Kt letters bank s fB f₁)
    (h₂ : FaceRot K Kt letters bank s fD f₂) (hne : f₁.node ≠ f₂.node)
    (hbl : ∀ σ b, bank σ b → (K.wire b).1 ∈ letters) :
    FaceRot K Kt letters bank (s.sbJuxt ops fB fD) fB
        ⟨s.exprs.length + 4, ops.gatherR f₁.right f₁.left f₂.right f₂.left,
          ops.gatherL f₁.right f₁.left f₂.right f₂.left, s.exprs.length + 3⟩ ∧
      (s.sbJuxt ops fB fD).contentOf fB = s.exprs.length + 4 ∧
      nodeValue K (s.sbJuxt ops fB fD) (s.exprs.length + 4) =
        (nodeValue K s f₁.node).tensor (nodeValue K s f₂.node) ∧
      (∀ i < s.exprs.length, nodeValue K (s.sbJuxt ops fB fD) i = nodeValue K s i) ∧
      (∃ more : WordProgram, (s.sbJuxt ops fB fD).program = s.program ++ more) := by
  have hnB : f₁.node = s.contentOf fB := by have := List.find?_some h₁.form; simpa using this
  set gR := ops.gatherR f₁.right f₁.left f₂.right f₂.left
  set gL := ops.gatherL f₁.right f₁.left f₂.right f₂.left
  set tag := ops.gatherTag f₁.right f₁.left f₂.right f₂.left
  set ci := ops.gatherConst f₁.right f₁.left f₂.right f₂.left
  set src := Record.sbOptWires gR gL
  set tgt := Record.sbOptWires f₁.right f₁.left ++ Record.sbOptWires f₂.right f₂.left
  set W := Record.sbWireNodes K (src ++ tgt)
  set n₀ := s.program.length
  set g := s.exprs.length
  set r₁ : Record := { s with program := s.program ++ W }
  set e₀ : ENode := .fixedMap tag ((List.range src.length).map (n₀ + ·)) ((List.range tgt.length).map (n₀ + src.length + ·))
  set r₂ := r₁.pushExpr e₀
  set e₁ : ENode := .mtensor f₁.map f₂.map
  set e₂ : ENode := .mcomp g (g + 1)
  set e₃ : ENode := .scalar ci (g + 1 + 1)
  set e₄ : ENode := .juxt f₁.node f₂.node
  set r₃ := r₂.pushExprs [e₁, e₂, e₃, e₄]
  have hjx : s.sbJuxt ops fB fD = { r₃ with
      faces := r₃.faces.modify fB fun f => (f.1, f.2.1, g + 4)
      forms := (r₃.forms.filter fun h => h.node ≠ f₂.node).map fun h =>
        if h.node = f₁.node then ⟨g + 4, gR, gL, g + 3⟩ else h } := by
    unfold Record.sbJuxt
    rw [h₁.form, h₂.form]
    rfl
  have bR := ops.gather_bankR _ _ _ _ h₁.right h₁.left h₂.right h₂.left
  have bL := ops.gather_bankL _ _ _ _ h₁.right h₁.left h₂.right h₂.left
  obtain ⟨bs₁, bt₁⟩ := sb_baseOf_shape ops h₁.right h₁.left
  obtain ⟨bs₂, bt₂⟩ := sb_baseOf_shape ops h₂.right h₂.left
  obtain ⟨bsg, btg⟩ := sb_baseOf_shape ops bR bL
  -- the program and the earlier values
  have hB₁ : Backward r₁.program := backward_append_letters_sb h₁.backward W (sbWireNodes_letters K _)
  have hv₁ : ∀ i, nodeValue K r₁ i = nodeValue K s i := by
    intro i
    simp only [nodeValue, r₁]
    rw [valuesFrom_append K hK s.program W h₁.backward [] s.exprs h₁.below]
  have hlenW : W.length = src.length + tgt.length := by simp [W, Record.sbWireNodes]
  have vg : nodeValue K r₂ g = K.fixedVal tag (K.baseWordOf gR gL)
      (K.baseWordOf f₁.right f₁.left ++ K.baseWordOf f₂.right f₂.left) := by
    show nodeValue K (r₁.pushExpr e₀) r₁.exprs.length = _
    rw [nodeValue_pushExpr_last]
    show (⟨legWord r₁.program ((List.range src.length).map (n₀ + ·)),
      legWord r₁.program ((List.range tgt.length).map (n₀ + src.length + ·)), _⟩ : NVal) = _
    have l₁ := legWord_sbWireNodes K (src ++ tgt) s.program 0 src.length (by simp)
    have l₂ := legWord_sbWireNodes K (src ++ tgt) s.program src.length tgt.length (by simp)
    simp only [Nat.add_zero, List.drop_zero, List.take_left', List.drop_left'] at l₁ l₂
    rw [List.take_of_length_le (le_refl _)] at l₂
    rw [show legWord r₁.program ((List.range src.length).map (n₀ + ·)) = src.map K.wire by
        rw [← l₁],
      show legWord r₁.program ((List.range tgt.length).map (n₀ + src.length + ·)) = tgt.map K.wire by
        rw [← l₂]]
    simp only [src, tgt, List.map_append, sbOptWires_map]
    rfl
  have lt₂ : ∀ {i : ℕ}, i < g → nodeValue K r₂ i = nodeValue K s i := fun hi => by
    rw [nodeValue_pushExpr_lt K r₁ e₀ hi, hv₁]
  have hglt : g < r₂.exprs.length := by simp [r₂, r₁, Record.pushExpr, g]
  have hs₁ : r₂.FormSoundAt K Kt f₁ := h₁.sound.of_values (by simp [r₂, r₁, Record.pushExpr]) fun i hi => lt₂ hi
  have hs₂ : r₂.FormSoundAt K Kt f₂ := h₂.sound.of_values (by simp [r₂, r₁, Record.pushExpr]) fun i hi => lt₂ hi
  have hr₂len : r₂.exprs.length = g + 1 := by simp [r₂, r₁, Record.pushExpr, g]
  have key := formSound_juxt (R := gR) (L := gL) (g := g) (ci := ci) hdim hs₁ hs₂ hglt
    (ops.gatherC_ne _ _ _ _ h₁.right h₁.left h₂.right h₂.left)
    (ops.gather_const _ _ _ _ h₁.right h₁.left h₂.right h₂.left)
    (by rw [lt₂ h₁.sound.1, lt₂ h₁.sound.2.1]; exact h₁.mapTgt.symm)
    (by rw [lt₂ h₂.sound.1, lt₂ h₂.sound.2.1]; exact h₂.mapTgt.symm)
    (by rw [vg, lt₂ h₁.sound.2.1, lt₂ h₂.sound.2.1, h₁.sound.2.2.1, h₂.sound.2.2.1, bt₁, bt₂]; rfl)
    (by rw [vg, btg]; rfl) bsg (by rw [vg]; exact ops.gather_sends _ _ _ _ h₁.right h₁.left h₂.right h₂.left)
    (by rw [vg]; exact ops.gather_natural _ _ _ _ h₁.right h₁.left h₂.right h₂.left)
  rw [hr₂len] at key
  have hjn : juxtNodes (g + 1) f₁ f₂ g ci = [e₁, e₂, e₃, e₄] := rfl
  rw [hjn] at key
  -- the values of the new nodes
  have v₀ : nodeValue K (r₂.pushExprs [e₁]) (g + 1) = (nodeValue K s f₁.map).tensor (nodeValue K s f₂.map) := by
    have := nodeValue_pushExprs_mid K r₂ [] e₁ []
    simp only [List.nil_append, List.length_nil, Nat.add_zero, hr₂len] at this
    rw [this]
    show (nodeValue K r₂ f₁.map).tensor (nodeValue K r₂ f₂.map) = _
    rw [lt₂ h₁.sound.2.1, lt₂ h₂.sound.2.1]
  have v₁ : nodeValue K (r₂.pushExprs [e₁, e₂]) (g + 1 + 1) =
      NVal.comp K.A.dim (nodeValue K r₂ g) ((nodeValue K s f₁.map).tensor (nodeValue K s f₂.map)) := by
    have := nodeValue_pushExprs_mid K r₂ [e₁] e₂ []
    simp only [List.singleton_append, List.length_singleton, hr₂len] at this
    rw [this]
    show NVal.comp K.A.dim (nodeValue K (r₂.pushExprs [e₁]) g) (nodeValue K (r₂.pushExprs [e₁]) (g + 1)) = _
    rw [nodeValue_pushExprs_lt K r₂ _ hglt, v₀]
  have v₂ : nodeValue K r₃ (g + 3) = NVal.smul (K.const ci)
      (NVal.comp K.A.dim (nodeValue K r₂ g) ((nodeValue K s f₁.map).tensor (nodeValue K s f₂.map))) := by
    show nodeValue K (r₂.pushExprs ([e₁, e₂, e₃] ++ [e₄])) (g + 3) = _
    rw [nodeValue_pushExprs_prefix K r₂ _ _ (by simp [hr₂len])]
    have := nodeValue_pushExprs_mid K r₂ [e₁, e₂] e₃ []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, hr₂len] at this
    rw [show g + 3 = g + 1 + (0 + 1 + 1) by omega, this]
    show NVal.smul (K.const ci) (nodeValue K (r₂.pushExprs [e₁, e₂]) (g + 1 + 1)) = _
    rw [v₁]
  have v₃ : nodeValue K r₃ (g + 4) = (nodeValue K s f₁.node).tensor (nodeValue K s f₂.node) := by
    have := nodeValue_pushExprs_mid K r₂ [e₁, e₂, e₃] e₄ []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, hr₂len] at this
    rw [show g + 4 = g + 1 + (0 + 1 + 1 + 1) by omega, this]
    show (nodeValue K (r₂.pushExprs [e₁, e₂, e₃]) f₁.node).tensor (nodeValue K (r₂.pushExprs [e₁, e₂, e₃]) f₂.node) = _
    rw [nodeValue_pushExprs_lt K r₂ _ (lt_trans h₁.sound.1 hglt), nodeValue_pushExprs_lt K r₂ _ (lt_trans h₂.sound.1 hglt),
      lt₂ h₁.sound.1, lt₂ h₂.sound.1]
  have hr₃len : r₃.exprs.length = g + 5 := by simp [r₃, Record.pushExprs_exprs, hr₂len]
  have hr₃prog : r₃.program = s.program ++ W := by simp [r₃, Record.pushExprs_program, r₂, r₁, Record.pushExpr]
  have lt₃ : ∀ {i : ℕ}, i < g → nodeValue K r₃ i = nodeValue K s i := fun hi => by
    rw [nodeValue_pushExprs_lt K r₂ _ (by omega), lt₂ hi]
  rw [hjx]
  set s' : Record := { r₃ with
      faces := r₃.faces.modify fB fun f => (f.1, f.2.1, g + 4)
      forms := (r₃.forms.filter fun h => h.node ≠ f₂.node).map fun h =>
        if h.node = f₁.node then ⟨g + 4, gR, gL, g + 3⟩ else h }
  have hv' : ∀ i, nodeValue K s' i = nodeValue K r₃ i := fun i => nodeValue_eq_of K rfl rfl i
  have hforms₃ : r₃.forms = s.forms := by simp [r₃, Record.pushExprs_forms, r₂, r₁, Record.pushExpr]
  have hfaces₃ : r₃.faces = s.faces := by simp [r₃, Record.pushExprs_faces, r₂, r₁, Record.pushExpr]
  have hexprs₃ : r₃.exprs = s.exprs ++ e₀ :: [e₁, e₂, e₃, e₄] := by
    simp [r₃, Record.pushExprs_exprs, r₂, r₁, Record.pushExpr]
  have hnew : (⟨g + 4, gR, gL, g + 3⟩ : BVForm) ∈ s'.forms := by
    show _ ∈ (r₃.forms.filter fun h => h.node ≠ f₂.node).map _
    exact List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨by rw [hforms₃]; exact h₁.mem, by simpa using hne⟩, by simp⟩
  have huniq : ∀ x ∈ s'.forms, x.node = g + 4 → x = ⟨g + 4, gR, gL, g + 3⟩ := by
    intro x hx hxn
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy' := (List.mem_filter.mp hy).1
    rw [hforms₃] at hy'
    have := h₁.nodes y hy'
    split at hxn
    · simp_all
    · omega
  have hcont : s'.contentOf fB = g + 4 := by
    show ({ r₃ with faces := r₃.faces.modify fB _ } : Record).contentOf fB = _
    unfold Record.contentOf
    rw [List.getD_eq_getElem _ _ (by rw [List.length_modify, hfaces₃]; exact h₁.face), List.getElem_modify_eq]
  have hsound : s'.FormSoundAt K Kt ⟨g + 4, gR, gL, g + 3⟩ := key.of_eq rfl rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hnew, ?_, hsound, bR, bL, ?_⟩, hcont, by rw [hv', v₃], fun i hi => by rw [hv', lt₃ hi],
    ⟨W, hr₃prog⟩⟩
  · show Backward r₃.program; rw [hr₃prog]; exact hB₁
  · intro e he
    show e.NodesBelow r₃.program.length
    have he' : e ∈ s.exprs ++ e₀ :: [e₁, e₂, e₃, e₄] := by rw [← hexprs₃]; exact he
    rw [hr₃prog, List.length_append, hlenW]
    rcases List.mem_append.mp he' with he' | he'
    · exact ENode.nodesBelow_mono (by omega) e (h₁.below e he')
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl | rfl | rfl | rfl
      · refine ⟨fun p hp => ?_, fun p hp => ?_⟩
        · simp only [List.mem_map, List.mem_range] at hp; obtain ⟨j, hj, rfl⟩ := hp; omega
        · simp only [List.mem_map, List.mem_range] at hp; obtain ⟨j, hj, rfl⟩ := hp; omega
      all_goals trivial
  · intro p hp
    show MagicBlocks.OnWord letters (r₃.program.word p)
    rw [hr₃prog] at hp ⊢
    by_cases hp' : p < s.program.length
    · rw [WordProgram.word_append _ _ hp']; exact h₁.on p hp'
    · obtain ⟨i, rfl⟩ : ∃ i, p = s.program.length + i := ⟨p - s.program.length, by omega⟩
      rw [List.length_append] at hp
      rw [word_sbWireNodes K (src ++ tgt) s.program i (by rw [hlenW] at hp; simp; omega)]
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      have hmem : (src ++ tgt)[i]'(by rw [hlenW] at hp; simp; omega) ∈ src ++ tgt := List.getElem_mem _
      simp only [src, tgt, List.mem_append] at hmem
      rcases hmem with hm | hm | hm
      · obtain ⟨σ, hσ⟩ := optBank_mem bR bL _ hm; exact hbl σ _ hσ
      · obtain ⟨σ, hσ⟩ := optBank_mem h₁.right h₁.left _ hm; exact hbl σ _ hσ
      · obtain ⟨σ, hσ⟩ := optBank_mem h₂.right h₂.left _ hm; exact hbl σ _ hσ
  · show (r₃.faces.modify fB _).length > fB
    rw [List.length_modify, hfaces₃]; exact h₁.face
  · unfold Record.formOfNode
    rw [hcont]
    exact find?_eq_some_of_unique hnew (by simp) fun x hx hp => huniq x hx (by simpa using hp)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy' := (List.mem_filter.mp hy).1
    rw [hforms₃] at hy'
    have := h₁.nodes y hy'
    show _ < r₃.exprs.length
    rw [hr₃len]
    split
    · show g + 4 < g + 5; omega
    · omega
  · show (nodeValue K s' (g + 3)).tgt = (nodeValue K s' (g + 4)).tgt
    rw [hv', hv', v₂, v₃]
    simp only [NVal.smul, NVal.comp, NVal.tensor]
    rw [h₁.mapTgt, h₂.mapTgt]

end SymPlGH.Paper.Section14Record
