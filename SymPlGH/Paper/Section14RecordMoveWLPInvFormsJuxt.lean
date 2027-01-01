module

public import SymPlGH.Paper.Section14RecordMoveWLPInvFormsTyped

/-!
# The juxtaposition step of the content of the face beyond is typed (proof of Lemma 14.23, Step 1 (c))

The juxtaposition step (`wlpJuxtStep`) writes the letters of the gathered wires and of the wires of the two forms, the
gathering map on them, the tensor product of the two maps, their composite (the gathered wires against the target
items of the two forms), its scalar multiple and the juxtaposed node. With forms whose node and map have the same
target items, the new nodes have items spelling their strings, the composite typechecks, and the new form has the
items of the two forms side by side (`juxtStep_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- The words of the letter nodes of wires, read in a range. -/
theorem legWord_wireNodes_range (ws : WordProgram) (l : List ℕ) (a n : ℕ) (h : a + n ≤ l.length) :
    legWord (ws ++ wlpWireNodes K l) ((List.range n).map (ws.length + a + ·)) = ((l.drop a).take n).map K.wire := by
  induction n with
  | zero => simp [legWord]
  | succ n ih =>
    rw [List.range_succ, List.map_append, legWord, List.flatMap_append, ← legWord, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [Nat.add_assoc, word_wireNodes ws l (a + n) (by omega)]
    rw [List.take_add_one, List.map_append]
    congr 1
    rw [List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
    simp [List.getElem?_eq_getElem (show a + n < l.length by omega)]

theorem baseWordOf_wlpOptWires (R L : Option ℕ) : K.baseWordOf R L = (wlpOptWires R L).map K.wire := by
  simp [RecordKit.baseWordOf, wlpOptWires]

theorem itemsWord_nodeItems (ws : WordProgram) (l : List ℕ) : itemsWord ws (l.map (Item.node · false)) = legWord ws l := by
  simp [itemsWord, legWord, Item.word, List.flatMap_map]

/-- **The juxtaposition step is typed**: from a typed record and two forms whose node and map have the same target
items, the new nodes have items spelling their strings, the composite typechecks, and the new form has the items of
the two forms side by side. -/
theorem juxtStep_typed (ops : KitFormOps K Kt letters bank Gen) {s : Record} (hO : OldExprs K s) {f₁ f₂ : BVForm}
    (hf₁ : s.FormSoundAt K Kt f₁) (hf₂ : s.FormSoundAt K Kt f₂) (b₁R : OptBank bank true f₁.right)
    (b₁L : OptBank bank false f₁.left) (b₂R : OptBank bank true f₂.right) (b₂L : OptBank bank false f₂.left)
    {S₁ T₁ S₂ T₂ : List Item} (hc₁ : s.exprLegs K f₁.node = some ([], T₁)) (hm₁ : s.exprLegs K f₁.map = some (S₁, T₁))
    (hc₂ : s.exprLegs K f₂.node = some ([], T₂)) (hm₂ : s.exprLegs K f₂.map = some (S₂, T₂)) :
    OldExprs K (wlpJuxtStep ops s f₁ f₂).1 ∧
      (wlpJuxtStep ops s f₁ f₂).1.exprLegs K (wlpJuxtStep ops s f₁ f₂).2.node = some ([], T₁ ++ T₂) ∧
      (∃ S', (wlpJuxtStep ops s f₁ f₂).1.exprLegs K (wlpJuxtStep ops s f₁ f₂).2.map = some (S', T₁ ++ T₂)) ∧
      (wlpJuxtStep ops s f₁ f₂).1.ExprTypedFrom K s.exprs.length := by
  have hK := hO.detached
  set gR := ops.gatherR f₁.right f₁.left f₂.right f₂.left
  set gL := ops.gatherL f₁.right f₁.left f₂.right f₂.left
  set tag := ops.gatherTag f₁.right f₁.left f₂.right f₂.left
  set ci := ops.gatherConst f₁.right f₁.left f₂.right f₂.left
  set src := wlpOptWires gR gL
  set tgt := wlpOptWires f₁.right f₁.left ++ wlpOptWires f₂.right f₂.left
  set W := wlpWireNodes K (src ++ tgt)
  set n₀ := s.program.length
  set g := s.exprs.length
  set s₁ : Record := { s with program := s.program ++ W }
  set eF : ENode := .fixedMap tag ((List.range src.length).map (n₀ + ·)) ((List.range tgt.length).map (n₀ + src.length + ·))
  set eT : ENode := .mtensor f₁.map f₂.map
  set eC : ENode := .mcomp g (g + 1)
  set eS : ENode := .scalar ci (g + 2)
  set eJ : ENode := .juxt f₁.node f₂.node
  set r₁ := s₁.pushExpr eF
  set r₂ := r₁.pushExpr eT
  set r₃ := r₂.pushExpr eC
  set r₄ := r₃.pushExpr eS
  set r₅ := r₄.pushExpr eJ
  have hx : wlpJuxtStep ops s f₁ f₂ = (r₅, ⟨g + 4, gR, gL, g + 3⟩) := rfl
  rw [hx]
  dsimp only
  -- the program with the wire letters
  have hWl : W.length = src.length + tgt.length := by simp [W, wlpWireNodes]
  have hB₁ : Backward s₁.program := backward_append_letters hO.backward W fun n hn => by
    simp only [W, wlpWireNodes, List.mem_map] at hn
    obtain ⟨b, -, rfl⟩ := hn
    exact ⟨_, _, rfl⟩
  have hg : WlpGood s := ⟨hO.backward, hO.below⟩
  have hE₁ : s.Extends s₁ := ⟨⟨W, rfl⟩, ⟨[], by simp [s₁]⟩⟩
  have hT₁ : s₁.WellTyped K := wellTyped_extend hO hE₁ (fun i h₁ h₂ => by simp [s₁] at h₂; omega)
  have hon := itemsOn_of_wellTyped hO.typed
  have hl₁ : ∀ i < g, s₁.exprLegs K i = s.exprLegs K i := fun i hi =>
    exprLegs_extend hK hE₁ hO.backward hO.below hon i hi
  have hv₁ : ∀ j, nodeValue K s₁ j = nodeValue K s j := fun j => nodeValue_progExt hK hg W j
  have hp : ∀ l : List Item, (∀ it ∈ l, it.InProgram s.program) → itemsWord s₁.program l = itemsWord s.program l :=
    fun l h => itemsWord_append_prog _ _ _ h
  -- the strings of the forms
  obtain ⟨bs₁, bt₁⟩ := baseOf_shape ops b₁R b₁L
  obtain ⟨bs₂, bt₂⟩ := baseOf_shape ops b₂R b₂L
  have tw₁ := (legsAt_of_typed hO.typed hm₁)
  have tw₂ := (legsAt_of_typed hO.typed hm₂)
  have tc₁ := (legsAt_of_typed hO.typed hc₁)
  have tc₂ := (legsAt_of_typed hO.typed hc₂)
  have onS₁ : ∀ it ∈ S₁, it.InProgram s.program := fun it h => tw₁.2.2.2 it (by simp [h])
  have onS₂ : ∀ it ∈ S₂, it.InProgram s.program := fun it h => tw₂.2.2.2 it (by simp [h])
  have onT₁ : ∀ it ∈ T₁, it.InProgram s.program := fun it h => tw₁.2.2.2 it (by simp [h])
  have onT₂ : ∀ it ∈ T₂, it.InProgram s.program := fun it h => tw₂.2.2.2 it (by simp [h])
  have wS₁ : itemsWord s.program S₁ = K.baseWordOf f₁.right f₁.left := by rw [tw₁.2.1, hf₁.2.2.1, bt₁]
  have wS₂ : itemsWord s.program S₂ = K.baseWordOf f₂.right f₂.left := by rw [tw₂.2.1, hf₂.2.2.1, bt₂]
  -- the gathering map
  have lwS : legWord s₁.program ((List.range src.length).map (n₀ + ·)) = src.map K.wire := by
    have := legWord_wireNodes_range (K := K) s.program (src ++ tgt) 0 src.length (by simp)
    simpa using this
  have lwT : legWord s₁.program ((List.range tgt.length).map (n₀ + src.length + ·)) = tgt.map K.wire := by
    have := legWord_wireNodes_range (K := K) s.program (src ++ tgt) src.length tgt.length (by simp)
    simpa using this
  have onF : ∀ it ∈ ((List.range src.length).map (n₀ + ·)).map (Item.node · false) ++
      ((List.range tgt.length).map (n₀ + src.length + ·)).map (Item.node · false), it.InProgram s₁.program := by
    intro it hit
    simp only [List.mem_append, List.mem_map, List.mem_range] at hit
    rcases hit with ⟨_, ⟨i, hi, rfl⟩, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    · show n₀ + i < (s.program ++ W).length; rw [List.length_append, hWl]; omega
    · show n₀ + src.length + i < (s.program ++ W).length; rw [List.length_append, hWl]; omega
  obtain ⟨T1, l1⟩ := wellTyped_pushExpr (r := s₁) (e := eF) hT₁ rfl
    (by rw [itemsWord_nodeItems]; rfl) (by rw [itemsWord_nodeItems]; rfl) onF
  -- the tensor product of the maps
  have hfm₁ : f₁.map < g := hf₁.2.1
  have hfm₂ : f₂.map < g := hf₂.2.1
  have hfn₁ : f₁.node < g := hf₁.1
  have hfn₂ : f₂.node < g := hf₂.1
  have lr₁ : ∀ i < g, r₁.exprLegs K i = s.exprLegs K i := fun i hi => by
    rw [exprLegs_pushExpr_lt K s₁ eF (by simpa [s₁] using hi), hl₁ i hi]
  have vr₁ : ∀ i < g, nodeValue K r₁ i = nodeValue K s i := fun i hi => by
    rw [nodeValue_pushExpr_lt K s₁ eF (by simpa [s₁] using hi), hv₁]
  obtain ⟨T2, l2⟩ := wellTyped_pushExpr (r := r₁) (e := eT) (src := S₁ ++ S₂) (tgt := T₁ ++ T₂) T1
    (by show (ENode.mtensor f₁.map f₂.map).legs K _ _ = _
        simp only [ENode.legs, lr₁ _ hfm₁, lr₁ _ hfm₂, hm₁, hm₂, Option.bind_some, Option.map_some])
    (by show _ = ((nodeValue K r₁ f₁.map).tensor (nodeValue K r₁ f₂.map)).src
        rw [vr₁ _ hfm₁, vr₁ _ hfm₂, itemsWord_append', Record.pushExpr_program, hp _ onS₁, hp _ onS₂, tw₁.2.1, tw₂.2.1]
        rfl)
    (by show _ = ((nodeValue K r₁ f₁.map).tensor (nodeValue K r₁ f₂.map)).tgt
        rw [vr₁ _ hfm₁, vr₁ _ hfm₂, itemsWord_append', Record.pushExpr_program, hp _ onT₁, hp _ onT₂,
          tw₁.2.2.1, tw₂.2.2.1]
        rfl)
    (fun it hit => by
      rw [Record.pushExpr_program]
      simp only [List.mem_append] at hit
      rcases hit with (h | h) | (h | h)
      · exact Item.inProgram_append _ (onS₁ it h)
      · exact Item.inProgram_append _ (onS₂ it h)
      · exact Item.inProgram_append _ (onT₁ it h)
      · exact Item.inProgram_append _ (onT₂ it h))
  -- the composite
  have hg₁ : r₁.exprs.length = g + 1 := by simp [r₁, s₁, g]
  have lr₂ : ∀ i < g, r₂.exprLegs K i = s.exprLegs K i := fun i hi => by
    rw [exprLegs_pushExpr_lt K r₁ eT (by omega), lr₁ i hi]
  have vr₂ : ∀ i < g, nodeValue K r₂ i = nodeValue K s i := fun i hi => by
    rw [nodeValue_pushExpr_lt K r₁ eT (by omega), vr₁ i hi]
  have l2' : r₂.exprLegs K g = some (((List.range src.length).map (n₀ + ·)).map (Item.node · false),
      ((List.range tgt.length).map (n₀ + src.length + ·)).map (Item.node · false)) := by
    rw [exprLegs_pushExpr_lt K r₁ eT (by omega)]; exact l1
  have l2'' : r₂.exprLegs K (g + 1) = some (S₁ ++ S₂, T₁ ++ T₂) := by rw [← hg₁]; exact l2
  have vF : nodeValue K r₂ g = eF.value K s₁.program (nodeValue K s₁) := by
    rw [nodeValue_pushExpr_lt K r₁ eT (by omega)]; exact nodeValue_pushExpr_last K s₁ eF
  have vT : nodeValue K r₂ (g + 1) = (nodeValue K s f₁.map).tensor (nodeValue K s f₂.map) := by
    rw [← hg₁, nodeValue_pushExpr_last]
    show (nodeValue K r₁ f₁.map).tensor (nodeValue K r₁ f₂.map) = _
    rw [vr₁ _ hfm₁, vr₁ _ hfm₂]
  have hmid : itemsWord s₁.program (((List.range tgt.length).map (n₀ + src.length + ·)).map (Item.node · false)) =
      itemsWord s₁.program (S₁ ++ S₂) := by
    rw [itemsWord_nodeItems, lwT, itemsWord_append', hp _ onS₁, hp _ onS₂, wS₁, wS₂, baseWordOf_wlpOptWires,
      baseWordOf_wlpOptWires]
    simp [tgt]
  have hg₂ : r₂.exprs.length = g + 2 := by simp [r₂, hg₁]
  obtain ⟨T3, l3⟩ := wellTyped_pushExpr (r := r₂) (e := eC)
    (src := ((List.range src.length).map (n₀ + ·)).map (Item.node · false)) (tgt := T₁ ++ T₂) T2
    (by show (ENode.mcomp g (g + 1)).legs K _ _ = _
        simp only [ENode.legs, l2', l2'', Option.bind_some]
        split
        · rfl
        · next hh => exact absurd hmid hh)
    (by show _ = (NVal.comp K.A.dim (nodeValue K r₂ g) (nodeValue K r₂ (g + 1))).src
        rw [vF, Record.pushExpr_program, Record.pushExpr_program, itemsWord_nodeItems]; rfl)
    (by show _ = (NVal.comp K.A.dim (nodeValue K r₂ g) (nodeValue K r₂ (g + 1))).tgt
        rw [vT, Record.pushExpr_program, Record.pushExpr_program, itemsWord_append', hp _ onT₁, hp _ onT₂,
          tw₁.2.2.1, tw₂.2.2.1]; rfl)
    (fun it hit => by
      simp only [List.mem_append] at hit
      rcases hit with h | h | h
      · exact onF it (List.mem_append_left _ h)
      · exact Item.inProgram_append _ (onT₁ it h)
      · exact Item.inProgram_append _ (onT₂ it h))
  -- the scalar multiple
  have l3' : r₃.exprLegs K (g + 2) = some (((List.range src.length).map (n₀ + ·)).map (Item.node · false), T₁ ++ T₂) := by
    rw [← hg₂]; exact l3
  have hg₃ : r₃.exprs.length = g + 3 := by simp [r₃, hg₂]
  obtain ⟨T4, l4⟩ := wellTyped_pushExpr (r := r₃) (e := eS)
    (src := ((List.range src.length).map (n₀ + ·)).map (Item.node · false)) (tgt := T₁ ++ T₂) T3
    (by show (ENode.scalar ci (g + 2)).legs K _ _ = _
        simp only [ENode.legs, l3'])
    (by show _ = (NVal.smul (K.const ci) (nodeValue K r₃ (g + 2))).src
        obtain ⟨a, b, e₁, e₂, -, -⟩ := T3 (g + 2) (by rw [hg₃]; omega)
        rw [l3'] at e₁; cases e₁
        exact e₂)
    (by show _ = (NVal.smul (K.const ci) (nodeValue K r₃ (g + 2))).tgt
        obtain ⟨a, b, e₁, -, e₃, -⟩ := T3 (g + 2) (by rw [hg₃]; omega)
        rw [l3'] at e₁; cases e₁
        exact e₃)
    (fun it hit => by
      obtain ⟨a, b, e₁, -, -, e₄⟩ := T3 (g + 2) (by rw [hg₃]; omega)
      rw [l3'] at e₁; cases e₁
      exact e₄ it hit)
  -- the juxtaposed node
  have lr₄ : ∀ i < g, r₄.exprLegs K i = s.exprLegs K i := fun i hi => by
    rw [exprLegs_pushExpr_lt K r₃ eS (by omega), exprLegs_pushExpr_lt K r₂ eC (by omega), lr₂ i hi]
  have vr₄ : ∀ i < g, nodeValue K r₄ i = nodeValue K s i := fun i hi => by
    rw [nodeValue_pushExpr_lt K r₃ eS (by omega), nodeValue_pushExpr_lt K r₂ eC (by omega), vr₂ i hi]
  have hg₄ : r₄.exprs.length = g + 4 := by simp [r₄, hg₃]
  have onT₁' : ∀ it ∈ T₁, it.InProgram s.program := fun it h => tc₁.2.2.2 it (by simp [h])
  obtain ⟨T5, l5⟩ := wellTyped_pushExpr (r := r₄) (e := eJ) (src := []) (tgt := T₁ ++ T₂) T4
    (by show (ENode.juxt f₁.node f₂.node).legs K _ _ = _
        simp only [ENode.legs, lr₄ _ hfn₁, lr₄ _ hfn₂, hc₁, hc₂, Option.bind_some, Option.map_some, List.append_nil])
    (by show _ = ((nodeValue K r₄ f₁.node).tensor (nodeValue K r₄ f₂.node)).src
        rw [vr₄ _ hfn₁, vr₄ _ hfn₂]
        show [] = (nodeValue K s f₁.node).src ++ (nodeValue K s f₂.node).src
        rw [← tc₁.2.1, ← tc₂.2.1]; rfl)
    (by show _ = ((nodeValue K r₄ f₁.node).tensor (nodeValue K r₄ f₂.node)).tgt
        rw [vr₄ _ hfn₁, vr₄ _ hfn₂]
        rw [show r₄.program = s₁.program from rfl, itemsWord_append', hp _ onT₁, hp _ onT₂, tc₁.2.2.1, tc₂.2.2.1]; rfl)
    (fun it hit => by
      simp only [List.nil_append, List.mem_append] at hit
      rcases hit with h | h
      · exact Item.inProgram_append _ (onT₁ it h)
      · exact Item.inProgram_append _ (onT₂ it h))
  refine ⟨⟨by show Backward s₁.program; exact hB₁, fun e he => ?_, T5, hK⟩, by rw [← hg₄]; exact l5,
    ⟨_, by rw [exprLegs_pushExpr_lt K r₄ eJ (by omega), ← hg₃]; exact l4⟩, ?_⟩
  · -- the new nodes refer to the program
    show e.NodesBelow s₁.program.length
    have hr₅ : r₅.exprs = s.exprs ++ [eF, eT, eC, eS, eJ] := by simp [r₅, r₄, r₃, r₂, r₁, s₁, Record.pushExpr]
    have he' : e ∈ s.exprs ++ [eF, eT, eC, eS, eJ] := hr₅ ▸ he
    rcases List.mem_append.mp he' with he' | he'
    · exact wlpNodesBelow_le (by simp [s₁]) e (hO.below e he')
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl | rfl | rfl | rfl
      · refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> simp only [List.mem_map, List.mem_range] at hp <;>
          obtain ⟨i, hi, rfl⟩ := hp <;> simp only [s₁, List.length_append, hWl] <;> omega
      all_goals trivial
  · -- the composite typechecks
    have hr₅ : r₅.exprs = s.exprs ++ [eF, eT, eC, eS, eJ] := by simp [r₅, r₄, r₃, r₂, r₁, s₁, Record.pushExpr]
    intro i hi hn
    obtain ⟨j, rfl⟩ : ∃ j, i = g + j := ⟨i - g, by omega⟩
    have hj : j < 5 := by rw [hr₅] at hi; simp at hi; omega
    have hget : ∀ (j : ℕ) (hj : j < 5) (h : g + j < r₅.exprs.length),
        r₅.exprs[g + j] = [eF, eT, eC, eS, eJ][j] := fun j hj h => by
      simp only [hr₅]
      simp [g]
    rw [hget j hj hi]
    interval_cases j
    · trivial
    · trivial
    · show (nodeValue K r₅ g).tgt = (nodeValue K r₅ (g + 1)).src
      have e₀ : nodeValue K r₅ g = nodeValue K r₂ g := by
        rw [nodeValue_pushExpr_lt K r₄ eJ (by rw [hg₄]; omega), nodeValue_pushExpr_lt K r₃ eS (by rw [hg₃]; omega),
          nodeValue_pushExpr_lt K r₂ eC (by rw [hg₂]; omega)]
      have e₁ : nodeValue K r₅ (g + 1) = nodeValue K r₂ (g + 1) := by
        rw [nodeValue_pushExpr_lt K r₄ eJ (by rw [hg₄]; omega), nodeValue_pushExpr_lt K r₃ eS (by rw [hg₃]; omega),
          nodeValue_pushExpr_lt K r₂ eC (by rw [hg₂]; omega)]
      rw [e₀, e₁, vF, vT]
      show legWord s₁.program ((List.range tgt.length).map (n₀ + src.length + ·)) =
        (nodeValue K s f₁.map).src ++ (nodeValue K s f₂.map).src
      rw [lwT, ← tw₁.2.1, ← tw₂.2.1, wS₁, wS₂, baseWordOf_wlpOptWires, baseWordOf_wlpOptWires]
      simp [tgt]
    · trivial
    · trivial

end SymPlGH.Paper.Section14Record
