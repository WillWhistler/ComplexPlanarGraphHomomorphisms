module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsRot

/-!
# The unshaded bigon on records: the juxtaposition of the two contents (Theorem 14.10)

The juxtaposition of the content of the face beyond with the content of the disk, with their stored forms
(`Record.mgJuxt`, proof of Lemma 14.23, `Boxes`, juxtaposition): the letters of the bank wires of the new form and of
the two old ones are written to the program, the gathering map of the kit on them, then `juxtNodes`. The new content
is the old content beyond beside the old content of the disk, with a sound form whose wires are in the banks and whose
map is generated; the earlier nodes keep their values; at most six program nodes and five expression nodes are
written.

* `Record.mgJuxt_spec`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## The letter nodes of wires -/

/-- **The letter nodes of wires read the letters of the wires.** -/
theorem legWord_range_wireNodes (K : RecordKit) :
    ∀ (ws : List ℕ) (prog more : WordProgram),
      legWord (prog ++ mgWireNodes K ws ++ more) ((List.range ws.length).map (prog.length + ·)) = ws.map K.wire
  | [], _, _ => rfl
  | b :: ws, prog, more => by
    have e : prog ++ mgWireNodes K (b :: ws) ++ more =
        (prog ++ [WordNode.letter (K.wire b).1 (K.wire b).2]) ++ mgWireNodes K ws ++ more := by
      simp [mgWireNodes]
    have ih := legWord_range_wireNodes K ws (prog ++ [WordNode.letter (K.wire b).1 (K.wire b).2]) more
    simp only [List.length_append, List.length_singleton] at ih
    rw [e, List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, legWord, List.flatMap_cons, Nat.add_zero, List.map_cons] at ih ⊢
    have e₂ : ((fun x => prog.length + x) ∘ Nat.succ) = fun x => prog.length + 1 + x := by
      funext x; simp [Function.comp]; omega
    rw [e₂, ih]
    rw [show prog ++ [WordNode.letter (K.wire b).1 (K.wire b).2] ++ mgWireNodes K ws ++ more =
      (prog ++ [WordNode.letter (K.wire b).1 (K.wire b).2]) ++ (mgWireNodes K ws ++ more) by simp,
      WordProgram.word_append _ _ (by simp), word_snoc]
    simp [WordNode.read]

theorem baseWordOf_optWires_mg (K : RecordKit) (R L : Option ℕ) : K.baseWordOf R L = (optWires R L).map K.wire := by
  simp [RecordKit.baseWordOf, optWires]

/-- The base vectors of two optional bank wires: on no input, on the letters of the wires. -/
theorem baseOf_shape_mg (ops : KitFormOps K Kt letters bank Gen) {R L : Option ℕ} (hR : OptBank bank true R)
    (hL : OptBank bank false L) : (K.baseOf R L).src = [] ∧ (K.baseOf R L).tgt = K.baseWordOf R L := by
  obtain ⟨a1, a2⟩ := optBase_shape ops hR
  obtain ⟨b1, b2⟩ := optBase_shape ops hL
  rw [optBase_baseOf]
  refine ⟨?_, ?_⟩
  · show (optBase K R).src ++ (optBase K L).src = []
    rw [a1, b1]; rfl
  · show (optBase K R).tgt ++ (optBase K L).tgt = _
    rw [a2, b2]; rfl

/-- Letter nodes refer to nothing. -/
theorem backward_append_wireNodes {ws : WordProgram} (h : Backward ws) (K : RecordKit) (bs : List ℕ) :
    Backward (ws ++ mgWireNodes K bs) := by
  intro i hi
  by_cases h₁ : i < ws.length
  · have := h i h₁
    rw [List.getElem_append_left h₁]
    exact this
  · rw [List.getElem_append_right (by omega)]
    simp [mgWireNodes]

theorem progAll_wireNodes {P : Word → Prop} {ws : WordProgram} (h : ProgAll P ws) (K : RecordKit) (bs : List ℕ)
    (hb : ∀ b ∈ bs, P [K.wire b]) : ProgAll P (ws ++ mgWireNodes K bs) := by
  induction bs generalizing ws with
  | nil => simpa [mgWireNodes] using h
  | cons b bs ih =>
    have e : ws ++ mgWireNodes K (b :: bs) = (ws ++ [WordNode.letter (K.wire b).1 (K.wire b).2]) ++ mgWireNodes K bs := by
      simp [mgWireNodes]
    rw [e]
    refine ih (h.snoc ?_) fun b' hb' => hb b' (List.mem_cons_of_mem _ hb')
    simpa [WordNode.read] using hb b List.mem_cons_self

theorem mem_optWires {R L : Option ℕ} {b : ℕ} (h : b ∈ optWires R L) : b ∈ R ∨ b ∈ L := by
  simp only [optWires, List.mem_append, Option.mem_toList] at h
  exact h

theorem length_optWires_le (R L : Option ℕ) : (optWires R L).length ≤ 2 := by
  cases R <;> cases L <;> simp [optWires]

/-! ## The juxtaposition -/

/-- The form of the juxtaposition. -/
def mgJForm (ops : KitFormOps K Kt letters bank Gen) (r : Record) (f₁ f₂ : BVForm) : BVForm :=
  ⟨r.exprs.length + 4, ops.gatherR f₁.right f₁.left f₂.right f₂.left, ops.gatherL f₁.right f₁.left f₂.right f₂.left,
    r.exprs.length + 3⟩

/-- **The juxtaposition of the content of the face `fB` with that of the face `fD`** (`Record.mgJuxt`): the record
changes in the program (at most six letter nodes), the expressions (five nodes), the content of `fB` and the forms (the
form of the content of `fD` dropped, that of `fB` replaced by `mgJForm`); the new content of `fB` has the sound form
`mgJForm`, found for it, with bank wires and the target of its map; its value is the tensor product of the two old
contents; the earlier nodes keep their values. -/
theorem Record.mgJuxt_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (ops : KitFormOps K Kt letters bank Gen)
    (M : MapClosure K.A.dim letters Gen) (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {r : Record} {fB fD : ℕ}
    {f₁ f₂ : BVForm} (h₁ : FaceRot K Kt letters bank r fB f₁) (h₂ : FaceRot K Kt letters bank r fD f₂)
    (hne : ∀ p < r.program.length, r.program.word p ≠ []) (h12 : f₁.node ≠ f₂.node) :
    ∃ more : WordProgram, ∃ es : List ENode,
      r.mgJuxt ops fB fD = { r with
        program := r.program ++ more
        exprs := r.exprs ++ es
        faces := r.faces.modify fB (fun f => (f.1, f.2.1, r.exprs.length + 4))
        forms := (r.forms.filter fun h => h.node ≠ f₂.node).map fun h =>
          if h.node = f₁.node then mgJForm ops r f₁ f₂ else h } ∧
      FaceRot K Kt letters bank (r.mgJuxt ops fB fD) fB (mgJForm ops r f₁ f₂) ∧
      nodeValue K (r.mgJuxt ops fB fD) (r.exprs.length + 4) =
        (nodeValue K r f₁.node).tensor (nodeValue K r f₂.node) ∧
      (∀ i < r.exprs.length, nodeValue K (r.mgJuxt ops fB fD) i = nodeValue K r i) ∧
      more.length ≤ 6 ∧ es.length = 5 ∧
      (∀ p < (r.program ++ more).length, (r.program ++ more).word p ≠ []) ∧
      (Gen (nodeValue K r f₁.map) → Gen (nodeValue K r f₂.map) →
        Gen (nodeValue K (r.mgJuxt ops fB fD) (r.exprs.length + 3))) ∧
      (∀ e ∈ es, e.NodesBelow (r.program ++ more).length) := by
  set R := ops.gatherR f₁.right f₁.left f₂.right f₂.left with hR
  set L := ops.gatherL f₁.right f₁.left f₂.right f₂.left with hL
  set tag := ops.gatherTag f₁.right f₁.left f₂.right f₂.left with htag
  set ci := ops.gatherConst f₁.right f₁.left f₂.right f₂.left with hci
  set src := optWires R L with hsrc
  set tgt := optWires f₁.right f₁.left ++ optWires f₂.right f₂.left with htgt
  set n₀ := r.program.length with hn₀
  set g := r.exprs.length with hg
  set eF : ENode := .fixedMap tag ((List.range src.length).map (n₀ + ·))
    ((List.range tgt.length).map (n₀ + src.length + ·)) with heF
  set r₁ : Record := { r with program := r.program ++ mgWireNodes K (src ++ tgt) } with hr₁
  set r₁' := r₁.pushExpr eF with hr₁'
  set es := juxtNodes (g + 1) f₁ f₂ g ci with hes
  set r₂ := r₁'.pushExprs es with hr₂
  set fJ := mgJForm ops r f₁ f₂ with hfJ
  have hrw : r.mgJuxt ops fB fD = { r₂ with
      faces := r₂.faces.modify fB fun f => (f.1, f.2.1, g + 4)
      forms := (r₂.forms.filter fun h => h.node ≠ f₂.node).map fun h =>
        if h.node = f₁.node then ⟨g + 4, R, L, g + 3⟩ else h } := by
    unfold Record.mgJuxt
    rw [h₁.form, h₂.form]
    rfl
  -- banks
  have bR := ops.gather_bankR _ _ _ _ h₁.right h₁.left h₂.right h₂.left
  have bL := ops.gather_bankL _ _ _ _ h₁.right h₁.left h₂.right h₂.left
  have hwires : ∀ b ∈ src ++ tgt, ∃ s, bank s b := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · rcases mem_optWires hb with hb | hb
      · exact ⟨true, bR b hb⟩
      · exact ⟨false, bL b hb⟩
    · rcases List.mem_append.mp hb with hb | hb
      · rcases mem_optWires hb with hb | hb
        · exact ⟨true, h₁.right b hb⟩
        · exact ⟨false, h₁.left b hb⟩
      · rcases mem_optWires hb with hb | hb
        · exact ⟨true, h₂.right b hb⟩
        · exact ⟨false, h₂.left b hb⟩
  -- the program
  have hext₁ : r.Extends r₁ := ⟨⟨_, rfl⟩, ⟨[], by simp [hr₁]⟩⟩
  have keep₁ : ∀ i < g, nodeValue K r₁ i = nodeValue K r i := fun i hi =>
    nodeValue_extend hK hext₁ h₁.backward h₁.below i hi
  have l₁ : r₁.exprs.length = g := rfl
  have l₁' : r₁'.exprs.length = g + 1 := by simp [hr₁', l₁]
  have keep₁' : ∀ i < g, nodeValue K r₁' i = nodeValue K r i := fun i hi => by
    rw [hr₁', nodeValue_pushExpr_lt K r₁ eF (by rw [l₁]; exact hi), keep₁ i hi]
  have hsw : legWord r₁.program ((List.range src.length).map (n₀ + ·)) = K.baseWordOf R L := by
    have := legWord_range_wireNodes K src r.program (mgWireNodes K tgt)
    rw [baseWordOf_optWires_mg, ← this]
    simp [hr₁, mgWireNodes, hn₀]
  have htw : legWord r₁.program ((List.range tgt.length).map (n₀ + src.length + ·)) =
      K.baseWordOf f₁.right f₁.left ++ K.baseWordOf f₂.right f₂.left := by
    have := legWord_range_wireNodes K tgt (r.program ++ mgWireNodes K src) []
    rw [baseWordOf_optWires_mg, baseWordOf_optWires_mg, ← List.map_append]
    rw [← this]
    simp [hr₁, mgWireNodes, hn₀]
  have vg : nodeValue K r₁' g = K.fixedVal tag (K.baseWordOf R L)
      (K.baseWordOf f₁.right f₁.left ++ K.baseWordOf f₂.right f₂.left) := by
    rw [show g = r₁.exprs.length from rfl, hr₁', nodeValue_pushExpr_last]
    simp only [heF, ENode.value, hsw, htw, RecordKit.fixedVal]
  have hn₁ : f₁.node < g := h₁.sound.1
  have hm₁ : f₁.map < g := h₁.sound.2.1
  have hn₂ : f₂.node < g := h₂.sound.1
  have hm₂ : f₂.map < g := h₂.sound.2.1
  have hf₁' : r₁'.FormSoundAt K Kt f₁ := by
    refine ⟨by rw [l₁']; omega, by rw [l₁']; omega, ?_⟩
    rw [keep₁' _ hn₁, keep₁' _ hm₁]; exact h₁.sound.2.2
  have hf₂' : r₁'.FormSoundAt K Kt f₂ := by
    refine ⟨by rw [l₁']; omega, by rw [l₁']; omega, ?_⟩
    rw [keep₁' _ hn₂, keep₁' _ hm₂]; exact h₂.sound.2.2
  have bshape := baseOf_shape_mg ops bR bL
  have b₁shape := baseOf_shape_mg ops h₁.right h₁.left
  have b₂shape := baseOf_shape_mg ops h₂.right h₂.left
  have key := formSound_juxt hdim hf₁' hf₂' (g := g) (ci := ci) (by rw [l₁']; omega) (R := R) (L := L)
    (ops.gatherC_ne _ _ _ _ h₁.right h₁.left h₂.right h₂.left)
    (ops.gather_const _ _ _ _ h₁.right h₁.left h₂.right h₂.left)
    (by rw [keep₁' _ hn₁, keep₁' _ hm₁]; exact h₁.mapTgt.symm)
    (by rw [keep₁' _ hn₂, keep₁' _ hm₂]; exact h₂.mapTgt.symm)
    (by rw [vg, keep₁' _ hm₁, keep₁' _ hm₂, h₁.sound.2.2.1, h₂.sound.2.2.1, b₁shape.2, b₂shape.2]; rfl)
    (by rw [vg, bshape.2]; rfl) bshape.1
    (by rw [vg]; exact ops.gather_sends _ _ _ _ h₁.right h₁.left h₂.right h₂.left)
    (by rw [vg]; exact ops.gather_natural _ _ _ _ h₁.right h₁.left h₂.right h₂.left)
  rw [l₁'] at key
  -- the values of the new nodes
  set e₀ : ENode := .mtensor f₁.map f₂.map
  set e₁ : ENode := .mcomp g (g + 1)
  set e₂ : ENode := .scalar ci (g + 1 + 1)
  set e₃ : ENode := .juxt f₁.node f₂.node
  have hesl : es = [e₀, e₁, e₂, e₃] := rfl
  have v₃ : nodeValue K r₂ (g + 4) = (nodeValue K r f₁.node).tensor (nodeValue K r f₂.node) := by
    have := nodeValue_pushExprs_mid K r₁' [e₀, e₁, e₂] e₃ []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, l₁'] at this
    rw [hr₂, hesl, show g + 4 = g + 1 + (0 + 1 + 1 + 1) by omega, this]
    show (nodeValue K (r₁'.pushExprs [e₀, e₁, e₂]) f₁.node).tensor (nodeValue K (r₁'.pushExprs [e₀, e₁, e₂]) f₂.node) = _
    rw [nodeValue_pushExprs_lt K r₁' _ (by rw [l₁']; omega), nodeValue_pushExprs_lt K r₁' _ (by rw [l₁']; omega),
      keep₁' _ hn₁, keep₁' _ hn₂]
  have v₂ : nodeValue K r₂ (g + 3) = NVal.smul (K.const ci) (NVal.comp K.A.dim (nodeValue K r₁' g)
      ((nodeValue K r f₁.map).tensor (nodeValue K r f₂.map))) := by
    have p₂ : nodeValue K r₂ (g + 3) = nodeValue K (r₁'.pushExprs [e₀, e₁, e₂]) (g + 3) := by
      rw [hr₂, hesl, show [e₀, e₁, e₂, e₃] = [e₀, e₁, e₂] ++ [e₃] from rfl]
      exact nodeValue_pushExprs_prefix K r₁' _ _ (by rw [l₁']; simp)
    have m₂ := nodeValue_pushExprs_mid K r₁' [e₀, e₁] e₂ []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, l₁'] at m₂
    rw [p₂, show g + 3 = g + 1 + (0 + 1 + 1) by omega, m₂]
    show NVal.smul (K.const ci) (nodeValue K (r₁'.pushExprs [e₀, e₁]) (g + 1 + 1)) = _
    have m₁ := nodeValue_pushExprs_mid K r₁' [e₀] e₁ []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, l₁'] at m₁
    rw [show g + 1 + 1 = g + 1 + (0 + 1) by omega, m₁]
    show NVal.smul (K.const ci) (NVal.comp K.A.dim (nodeValue K (r₁'.pushExprs [e₀]) g)
      (nodeValue K (r₁'.pushExprs [e₀]) (g + 1))) = _
    have m₀ := nodeValue_pushExprs_mid K r₁' [] e₀ []
    simp only [List.nil_append, List.length_nil, Nat.add_zero, l₁'] at m₀
    rw [m₀, nodeValue_pushExprs_lt K r₁' _ (by rw [l₁']; omega)]
    show NVal.smul (K.const ci) (NVal.comp K.A.dim (nodeValue K r₁' g)
      ((nodeValue K r₁' f₁.map).tensor (nodeValue K r₁' f₂.map))) = _
    rw [keep₁' _ hm₁, keep₁' _ hm₂]
  have keep₂ : ∀ i < g, nodeValue K r₂ i = nodeValue K r i := fun i hi => by
    rw [hr₂, nodeValue_pushExprs_lt K r₁' _ (by rw [l₁']; omega), keep₁' i hi]
  -- the record
  have hp₂ : r₂.program = r.program ++ mgWireNodes K (src ++ tgt) := by
    rw [hr₂, Record.pushExprs_program]; rfl
  have he₂ : r₂.exprs = r.exprs ++ (eF :: es) := by
    rw [hr₂, Record.pushExprs_exprs]; simp [hr₁', Record.pushExpr, hr₁]
  have hshape : r.mgJuxt ops fB fD = { r with
      program := r.program ++ mgWireNodes K (src ++ tgt)
      exprs := r.exprs ++ (eF :: es)
      faces := r.faces.modify fB (fun f => (f.1, f.2.1, r.exprs.length + 4))
      forms := (r.forms.filter fun h => h.node ≠ f₂.node).map fun h =>
        if h.node = f₁.node then fJ else h } := by
    rw [hrw, hr₂, pushExprs_eq_with]
    simp [hr₁', Record.pushExpr, hr₁, List.append_assoc, hg, hfJ, mgJForm, hR, hL]
  have hvJ : ∀ i, nodeValue K (r.mgJuxt ops fB fD) i = nodeValue K r₂ i := fun i => by
    rw [hshape]; exact nodeValue_eq_of K (by rw [hp₂]) (by rw [he₂]) i
  -- the program facts
  have hlen : (mgWireNodes K (src ++ tgt)).length ≤ 6 := by
    have a := length_optWires_le R L
    have b := length_optWires_le f₁.right f₁.left
    have c := length_optWires_le f₂.right f₂.left
    simp [mgWireNodes, htgt, hsrc]; omega
  have hon₂ : ProgAll (MagicBlocks.OnWord letters) (r.program ++ mgWireNodes K (src ++ tgt)) :=
    progAll_wireNodes h₁.on K _ fun b hb => by
      obtain ⟨s, hs⟩ := hwires b hb
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hbl s b hs
  have hne₂ : ProgAll (fun W => W ≠ []) (r.program ++ mgWireNodes K (src ++ tgt)) :=
    progAll_wireNodes (P := fun W => W ≠ []) hne K _ fun _ _ => by simp
  have hbelowF : eF.NodesBelow (r.program ++ mgWireNodes K (src ++ tgt)).length := by
    have hl : (r.program ++ mgWireNodes K (src ++ tgt)).length = n₀ + src.length + tgt.length := by
      simp [mgWireNodes, hn₀]; omega
    rw [hl]
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · simp only [List.mem_map, List.mem_range] at hp; obtain ⟨a, ha, rfl⟩ := hp; omega
    · simp only [List.mem_map, List.mem_range] at hp; obtain ⟨a, ha, rfl⟩ := hp; omega
  have hbelowNew : ∀ e ∈ eF :: es, e.NodesBelow (r.program ++ mgWireNodes K (src ++ tgt)).length := by
    intro e he
    simp only [List.mem_cons, hesl, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact hbelowF
    all_goals trivial
  -- the forms
  have hfJmem : fJ ∈ (r.forms.filter fun h => h.node ≠ f₂.node).map fun h => if h.node = f₁.node then fJ else h := by
    refine List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨h₁.mem, by simpa using h12⟩, by simp⟩
  have hnodesJ : ∀ h ∈ (r.forms.filter fun h => h.node ≠ f₂.node).map (fun h => if h.node = f₁.node then fJ else h),
      h.node < g + 5 := by
    intro h hh
    obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hh
    have := h₁.nodes h' (List.mem_filter.mp hh').1
    split
    · show g + 4 < g + 5; omega
    · show h'.node < g + 5; omega
  have hcontent : (r.mgJuxt ops fB fD).contentOf fB = g + 4 := by
    rw [hshape]
    show (Record.contentOf { r with faces := r.faces.modify fB (fun f => (f.1, f.2.1, g + 4)) } fB) = _
    exact Record.contentOf_setContent r h₁.face (g + 4)
  have hformJ : (r.mgJuxt ops fB fD).formOfNode (g + 4) = some fJ := by
    rw [hshape]
    unfold Record.formOfNode
    simp only
    rw [List.find?_map]
    have e : ((r.forms.filter fun h => h.node ≠ f₂.node).find? ((fun fm : BVForm => decide (fm.node = g + 4)) ∘
        fun h => if h.node = f₁.node then fJ else h)) =
        (r.forms.filter fun h => h.node ≠ f₂.node).find? fun h => decide (h.node = f₁.node) := by
      refine List.find?_congr rfl fun h hh => ?_
      simp only [Function.comp_apply]
      have hlt := h₁.nodes h (List.mem_filter.mp hh).1
      by_cases hc : h.node = f₁.node
      · simp [hc, hfJ, mgJForm, hg]
      · simp [hc]; omega
    rw [e]
    cases hf : (r.forms.filter fun h => h.node ≠ f₂.node).find? (fun h => decide (h.node = f₁.node)) with
    | none =>
      exfalso
      rw [List.find?_eq_none] at hf
      exact hf f₁ (List.mem_filter.mpr ⟨h₁.mem, by simpa using h12⟩) (by simp)
    | some h₀ =>
      have := List.find?_some hf
      simp only [decide_eq_true_eq] at this
      simp [this]
  refine ⟨mgWireNodes K (src ++ tgt), eF :: es, hshape, ?_, by rw [hvJ, v₃], fun i hi => by rw [hvJ, keep₂ i hi],
    hlen, rfl, hne₂, fun g₁ g₂ => ?_, hbelowNew⟩
  · refine ⟨?_, fun e he => ?_, ?_, ?_, ?_, ?_, ?_, ?_, bR, bL, ?_⟩
    · rw [hshape]; exact backward_append_wireNodes h₁.backward K _
    · rw [hshape] at he ⊢
      rcases List.mem_append.mp he with he | he
      · exact ENode.nodesBelow_mono (show r.program.length ≤ (r.program ++ mgWireNodes K (src ++ tgt)).length by
          simp) e (h₁.below e he)
      · exact hbelowNew e he
    · rw [hshape]; exact hon₂
    · rw [hshape]; simpa using h₁.face
    · rw [hcontent]; exact hformJ
    · rw [hshape]; exact hfJmem
    · intro h hh
      rw [hshape] at hh ⊢
      have := hnodesJ h hh
      simp [hesl]; omega
    · exact key.of_eq (by rw [hshape]; exact hp₂.symm) (by rw [hshape]; exact he₂.symm)
    · show (nodeValue K _ (g + 3)).tgt = (nodeValue K _ (g + 4)).tgt
      rw [hvJ, hvJ, v₂, v₃]
      simp only [NVal.smul, NVal.comp, NVal.tensor, h₁.mapTgt, h₂.mapTgt]
  · rw [hvJ, v₂, vg]
    refine M.juxt _ ?_ ?_ g₁ g₂
    · show K.baseWordOf f₁.right f₁.left ++ K.baseWordOf f₂.right f₂.left =
        (nodeValue K r f₁.map).src ++ (nodeValue K r f₂.map).src
      rw [h₁.sound.2.2.1, h₂.sound.2.2.1, b₁shape.2, b₂shape.2]
    · exact ops.gather_gen _ _ _ _ h₁.right h₁.left h₂.right h₂.left
