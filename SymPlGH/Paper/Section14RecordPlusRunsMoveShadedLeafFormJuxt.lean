module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafFormSteps
public import SymPlGH.Paper.Section14RecordPlusRunsFormGatherAt
public import SymPlGH.Paper.Section14RecordMoveShadedFormsJuxt

/-!
# The runs of the form of the juxtaposition of the shaded doubled leaf (Lemma 14.22, Lemma 14.23, Lemma 14.40)

The juxtaposition of the content with the box of a closed tree (`slJuxtStep`) is a step of the runs of the form of the
content (`FormStepX.slJuxtStep`), given the runs of the form of the box on every later record: the gathering map of
the kit, whose target is the string of the bank wires of the two forms, then the tensor of the two maps, against the
juxtaposition of the two nodes (`Record.formRunsX_gather_at`, `formRunsX_juxt_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The letter nodes of a stretch of wires read their letters**, in any later program. -/
theorem legWord_slWireNodes_append (K : RecordKit) (bs : List ℕ) (ws more : WordProgram) (k m : ℕ)
    (hkm : k + m ≤ bs.length) :
    legWord (ws ++ Record.sbWireNodes K bs ++ more) ((List.range m).map (ws.length + k + ·)) =
      ((bs.drop k).take m).map K.wire := by
  rw [legWord_append _ _ _ (fun p hp => ?_), legWord_sbWireNodes K bs ws k m hkm]
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  simp only [List.mem_range] at hi
  simp only [List.length_append, Record.sbWireNodes, List.length_map]
  omega

namespace FormStepX

/-- A growth of the record with the same form is a step. -/
theorem grow {rf : Record × BVForm} {r' : Record} (h : rf.1.Extends r') : FormStepX Cat K rf (r', rf.2) :=
  ⟨h, fun _ _ _ hsh => ⟨hsh, id⟩⟩

/-- **The juxtaposition with the box is a step** of the runs of the form of the content, given those of the form of
the box on the records after it. -/
theorem slJuxtStep (hinj : Cat.LettersApart) (htr : Cat.TransColour)
    (hcolW : ∀ ws : List ℕ, (∀ b ∈ ws, ∃ s, K.bank s (K.wire b)) →
      ∀ a ∈ Cat.flatW (ws.map K.wire), Cat.isColour a = false)
    {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (f₂ : BVForm) {rf : Record × BVForm} (hb : FormBelow rf)
    (hb₂ : FormBelow (rf.1, f₂))
    (hbank : ∀ b ∈ slOptWires rf.2.right rf.2.left ++ slOptWires f₂.right f₂.left, ∃ s, K.bank s (K.wire b))
    (H₂ : ∀ R : Record, (Section14Record.slJuxtStep ops f₂ rf).1.Extends R → Record.ExpOKP Cat K R →
      Record.NoShOcc Cat K R (Record.nodeTagged Cat K R f₂.node) → Record.FormAtX Cat K R f₂.map f₂.node) :
    FormStepX Cat K rf (Section14Record.slJuxtStep ops f₂ rf) ∧ FormBelow (Section14Record.slJuxtStep ops f₂ rf) := by
  obtain ⟨hm₁, hn₁⟩ := hb
  obtain ⟨hm₂, hn₂⟩ := hb₂
  simp only at hm₂ hn₂
  set f₁ := rf.2 with hf₁
  set Rw := ops.gatherR f₁.right f₁.left f₂.right f₂.left
  set Lw := ops.gatherL f₁.right f₁.left f₂.right f₂.left
  set src := slOptWires Rw Lw with hsrc
  set tgt := slOptWires f₁.right f₁.left ++ slOptWires f₂.right f₂.left with htgt
  set n₀ := rf.1.program.length with hn₀
  set g := rf.1.exprs.length with hg
  set r₁ : Record := { rf.1 with program := rf.1.program ++ slWireNodes K (src ++ tgt) } with hr₁
  set A := (List.range src.length).map (n₀ + ·) with hA
  set B := (List.range tgt.length).map (n₀ + src.length + ·) with hB
  set L : List ENode := [.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left) A B] ++
    juxtNodes (g + 1) f₁ f₂ g (ops.gatherConst f₁.right f₁.left f₂.right f₂.left) with hL
  have e : Section14Record.slJuxtStep ops f₂ rf = (r₁.pushExprs L, ⟨g + 4, Rw, Lw, g + 3⟩) := rfl
  have hlen : (r₁.pushExprs L).exprs.length = g + 5 := by
    rw [Record.pushExprs_exprs]; simp [hL, juxtNodes]; rfl
  have hext : rf.1.Extends (r₁.pushExprs L) :=
    slExt_trans (r' := r₁) ⟨⟨_, rfl⟩, ⟨[], (List.append_nil _).symm⟩⟩ (pushExprs_extends_sl r₁ L)
  rw [e]
  refine ⟨⟨hext, fun R hR hE hsh => ?_⟩, by show g + 3 < _ ∧ g + 4 < _; rw [hlen]; omega⟩
  have gt : ∀ i (e : ENode), L[i]? = some e → R.exprs[g + i]? = some e := fun i e hi =>
    hR.getElem?_mg (pushExprs_getElem? r₁ L i e hi)
  have e0 : R.exprs[g]? = some (.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left) A B) := gt 0 _ rfl
  have e1 : R.exprs[g + 1]? = some (.mtensor f₁.map f₂.map) := gt 1 _ rfl
  have e2 : R.exprs[g + 2]? = some (.mcomp g (g + 1)) := gt 2 _ rfl
  have e3 : R.exprs[g + 3]? = some (.scalar (ops.gatherConst f₁.right f₁.left f₂.right f₂.left) (g + 2)) :=
    gt 3 _ rfl
  have e4 : R.exprs[g + 4]? = some (.juxt f₁.node f₂.node) := gt 4 _ rfl
  have hRl := hR.length_le
  rw [hlen] at hRl
  obtain ⟨s₁, t₁, hc₁l, -⟩ := hE.typed f₁.node (by omega)
  obtain ⟨s₂, t₂, hc₂l, -⟩ := hE.typed f₂.node (by omega)
  -- the node of the juxtaposition
  have hsh' : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (g + 4)) := hsh
  have hp4 : Record.plusAt Cat (Cat.legTag R.program) K R (g + 4) =
      some (.tensor (Record.nodeTagged Cat K R f₁.node) (Record.nodeTagged Cat K R f₂.node)) := by
    obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp e4
    rw [plusAt_eq Cat _ K R _ hj, hej]
    simp only [PlusCatalogue.nodePlus, ite_cond_eq_true _ _ (eq_true (show f₁.node < g + 4 by omega)),
      ite_cond_eq_true _ _ (eq_true (show f₂.node < g + 4 by omega)), hE.plusAt hc₁l, hE.plusAt hc₂l, Option.bind_some, Option.map_some]
  rw [nodeTagged_eq_of_plusAt hp4] at hsh'
  refine ⟨hsh'.tensor_left, fun H₁ => ?_⟩
  have X₂ := H₂ R hR hE hsh'.tensor_right
  obtain ⟨⟨sa₁, ta₁, hml₁, hcl₁⟩, Y₁⟩ := H₁
  obtain ⟨⟨sa₂, ta₂, hml₂, hcl₂⟩, Y₂⟩ := X₂
  have hml₁' : R.exprLegs K f₁.map = some (sa₁, ta₁) := hml₁
  have hcl₁' : R.exprLegs K f₁.node = some ([], ta₁) := hcl₁
  -- the items of the juxtaposition
  have hl4 : R.exprLegs K (g + 4) = some ([], ta₁ ++ ta₂) := by
    obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp e4
    rw [exprLegs_eq K R _ hj, hej]
    simp [ENode.legs, show f₁.node < g + 4 by omega, show f₂.node < g + 4 by omega, hcl₁', hcl₂]
  have hl1 : R.exprLegs K (g + 1) = some (sa₁ ++ sa₂, ta₁ ++ ta₂) := by
    obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp e1
    rw [exprLegs_eq K R _ hj, hej]
    simp [ENode.legs, show f₁.map < g + 1 by omega, show f₂.map < g + 1 by omega, hml₁', hml₂]
  have hl0 : R.exprLegs K g = some (A.map (Item.node · false), B.map (Item.node · false)) := by
    obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp e0
    rw [exprLegs_eq K R _ hj, hej]; rfl
  have hl2 : R.exprLegs K (g + 2) = some (A.map (Item.node · false), ta₁ ++ ta₂) := by
    obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp e2
    obtain ⟨s', t', hl', -⟩ := hE.typed (g + 2) hj
    rw [exprLegs_eq K R _ hj, hej] at hl' ⊢
    simp only [ENode.legs, show g < g + 2 by omega, show g + 1 < g + 2 by omega, ite_true, hl0, hl1,
      Option.bind_some] at hl' ⊢
    split at hl'
    · rw [if_pos (by assumption)]
    · cases hl'
  have hl3 : R.exprLegs K (g + 3) = some (A.map (Item.node · false), ta₁ ++ ta₂) := by
    rw [(plusAt_scalar_sl Cat K e3 (by omega)).1, hl2]
  refine ⟨⟨_, _, hl3, hl4⟩, ?_⟩
  -- the gathering map
  have hcov := hE.cov _ (List.mem_of_getElem? e0)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hcov
  have hsome : ∀ j < g, Record.plusAt Cat (Cat.legTag R.program) K R j = some (Record.nodeTagged Cat K R j) := by
    intro j hj
    obtain ⟨s, t, hl, -⟩ := hE.typed j (by omega)
    exact hE.plusAt hl
  have hwB : legWord R.program B = tgt.map K.wire := by
    obtain ⟨more, hmore⟩ := hR.program
    have hp : (r₁.pushExprs L).program = rf.1.program ++ Record.sbWireNodes K (src ++ tgt) := by
      rw [Record.pushExprs_program]; rfl
    rw [hmore, hp, hB, legWord_slWireNodes_append K (src ++ tgt) rf.1.program more src.length tgt.length
      (by simp)]
    simp
  have hcol : ∀ a ∈ Cat.flatW (legWord R.program B), Cat.isColour a = false := by
    rw [hwB]; exact hcolW tgt hbank
  exact formRunsX_juxt_at e0 e1 e2 e3 e4 hm₁ hm₂ hn₁ hn₂ hsome hk
    (Record.formRunsX_gather_at hinj htr hE.toExpOK hE.pos e0 e1 e2 hm₁ hm₂ hk hcol
      ⟨⟨sa₁, ta₁, hml₁, hcl₁⟩, Y₁⟩ ⟨⟨sa₂, ta₂, hml₂, hcl₂⟩, Y₂⟩)

end FormStepX

end SymPlGH.Paper.Section14Record
