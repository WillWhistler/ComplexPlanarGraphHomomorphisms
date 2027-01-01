module

public import SymPlGH.Paper.Section14RecordMoveWLPStepAll
public import SymPlGH.Paper.Section14RecordMoveWLPValue
public import SymPlGH.Paper.Section14RecordNormSpec
public import SymPlGH.Paper.Section14RecordMoveM2InvExprs

/-!
# The steps of the content of the face beyond, node by node (Lemma 14.11)

Each step of `wlpContent` appends to the program and the expressions; the old nodes keep their values, the program
keeps referring backwards and the expressions to the program (`WlpGood`), and the node of the new form has the value
of the step: the rotation (`wlpRotStep_val`), the juxtaposition (`wlpJuxtStep_val`) and the closing
(`wlpCloseStep_val`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The letters of the string of `U` (none without `U`). -/
def wlpULen (ws : WordProgram) : Option (ℕ × ℕ × Bool) → ℕ
  | some (_, p, _) => (ws.word p).length
  | none => 0

/-- The program refers backwards and the expressions to the program. -/
def WlpGood (s : Record) : Prop := Backward s.program ∧ ∀ e ∈ s.exprs, e.NodesBelow s.program.length

theorem wlpNodesBelow_le {b b' : ℕ} (hb : b ≤ b') : ∀ e : ENode, e.NodesBelow b → e.NodesBelow b'
  | .fixed _ s g, h => ⟨fun p hp => by have := h.1 p hp; omega, fun p hp => by have := h.2 p hp; omega⟩
  | .cup p, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .placeCup p _ _, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .close _ _ p, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .ident p, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .fixedMap _ s g, h => ⟨fun p hp => by have := h.1 p hp; omega, fun p hp => by have := h.2 p hp; omega⟩
  | .transport p _ _, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .detached t _, h => RTree.nodesBelow_le hb t h
  | .juxt _ _, _ => trivial
  | .rotate _ _, _ => trivial
  | .apply _ _, _ => trivial
  | .scalar _ _, _ => trivial
  | .mtensor _ _, _ => trivial
  | .mcomp _ _, _ => trivial
  | .bend _ _, _ => trivial
  | .rotMap _ _ _ _, _ => trivial

variable {K : RecordKit}

/-- **Appending to the program keeps the values.** -/
theorem nodeValue_progExt (hK : K.DetachedLocal) {s : Record} (hg : WlpGood s) (more : WordProgram) (j : ℕ) :
    nodeValue K { s with program := s.program ++ more } j = nodeValue K s j := by
  unfold nodeValue
  show (valuesFrom K (s.program ++ more) [] s.exprs).getD j NVal.unit = _
  rw [valuesFrom_append K hK s.program more hg.1 [] s.exprs hg.2]

theorem wlpGood_progExt {s : Record} (hg : WlpGood s) {ws : WordProgram} (hB : Backward ws)
    (hext : ∃ more, ws = s.program ++ more) : WlpGood { s with program := ws } := by
  obtain ⟨more, rfl⟩ := hext
  exact ⟨hB, fun e he => wlpNodesBelow_le (by simp) e (hg.2 e he)⟩

theorem wlpGood_pushExprs {s : Record} (hg : WlpGood s) (es : List ENode)
    (hes : ∀ e ∈ es, e.NodesBelow s.program.length) : WlpGood (s.pushExprs es) := by
  refine ⟨by rw [Record.pushExprs_program']; exact hg.1, fun e he => ?_⟩
  rw [Record.pushExprs_program']
  rw [Record.pushExprs_exprs] at he
  rcases List.mem_append.mp he with he | he
  · exact hg.2 e he
  · exact hes e he

/-- The node of the dual string: in the program, which refers backwards and extends the old one. -/
theorem wlpDualNode_spec {ws : WordProgram} (hB : Backward ws) (l : List (ℕ × Bool)) (hne : l ≠ [])
    (hl : ∀ x ∈ l, x.1 < ws.length) :
    Backward (wlpDualNode ws l).2 ∧ (∃ more, (wlpDualNode ws l).2 = ws ++ more) ∧
      (wlpDualNode ws l).1 < (wlpDualNode ws l).2.length := by
  have hl' : ∀ x ∈ wlpDualPairs l, x.1 < ws.length := fun x hx => by
    simp only [wlpDualPairs, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hl y hy
  obtain ⟨⟨m, hm⟩, hB', hP, -, -⟩ := pushAll_spec hB (wlpDualPairs l) hl'
  have hsome : ∃ p, (pushAll ws (wlpDualPairs l)).1 = some p := by
    have hne' : wlpDualPairs l ≠ [] := by simp [wlpDualPairs, hne]
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne'
    rw [hy]
    exact ⟨_, rfl⟩
  obtain ⟨p, hp⟩ := hsome
  refine ⟨hB', ⟨m, hm⟩, ?_⟩
  show (pushAll ws (wlpDualPairs l)).1.getD 0 < _
  rw [hp]
  exact hP p hp


/-! ## Values agreeing at the index lists of their strings -/

/-- **Two values agree**: the same strings, and the same entries at every index list of the length of the target. -/
def NVal.Agree (x y : NVal) : Prop := x.src = y.src ∧ x.tgt = y.tgt ∧ ∀ o i, o.length = x.tgt.length → x.f o i = y.f o i

theorem NVal.Agree.refl (x : NVal) : x.Agree x := ⟨rfl, rfl, fun _ _ _ => rfl⟩

theorem NVal.agree_of_eq {x y : NVal} (h : x = y) : x.Agree y := h ▸ NVal.Agree.refl x

theorem NVal.Agree.rotateOut_zero (x : NVal) : x.Agree (NVal.rotateOut 0 x) := by
  refine ⟨rfl, by simp [NVal.rotateOut], fun o i ho => ?_⟩
  show x.f o i = x.f (o.drop (x.tgt.length - 0) ++ o.take (x.tgt.length - 0)) i
  rw [Nat.sub_zero, ← ho, List.drop_length, List.take_length, List.nil_append]

theorem NVal.Agree.rotateOut {x y : NVal} (h : x.Agree y) (k : ℕ) : (NVal.rotateOut k x).Agree (NVal.rotateOut k y) := by
  obtain ⟨hs, ht, hf⟩ := h
  refine ⟨hs, by simp [NVal.rotateOut, ht], fun o i ho => ?_⟩
  show x.f (o.drop (x.tgt.length - k) ++ o.take (x.tgt.length - k)) i =
    y.f (o.drop (y.tgt.length - k) ++ o.take (y.tgt.length - k)) i
  rw [← ht]
  refine hf _ _ ?_
  have : o.length = x.tgt.length := by
    rw [ho]; simp only [NVal.rotateOut, List.length_append, List.length_drop, List.length_take]; omega
  simp only [List.length_append, List.length_drop, List.length_take]; omega

theorem NVal.Agree.tensor {x x' y y' : NVal} (h : x.Agree x') (h' : y.Agree y') :
    (NVal.tensor x y).Agree (NVal.tensor x' y') := by
  obtain ⟨hs, ht, hf⟩ := h
  obtain ⟨hs', ht', hf'⟩ := h'
  refine ⟨by simp [NVal.tensor, hs, hs'], by simp [NVal.tensor, ht, ht'], fun o i ho => ?_⟩
  have ho' : o.length = x.tgt.length + y.tgt.length := by simpa [NVal.tensor] using ho
  show x.f (o.take x.tgt.length) (i.take x.src.length) * y.f (o.drop x.tgt.length) (i.drop x.src.length) =
    x'.f (o.take x'.tgt.length) (i.take x'.src.length) * y'.f (o.drop x'.tgt.length) (i.drop x'.src.length)
  rw [← ht, ← hs, hf _ _ (by simp; omega), hf' _ _ (by simp; omega)]

theorem NVal.Agree.closeOut {x y : NVal} (h : x.Agree y) (dim : ℕ → ℕ) (n m : ℕ) (hnm : n + 2 * m ≤ x.tgt.length) :
    (NVal.closeOut dim n m x).Agree (NVal.closeOut dim n m y) := by
  obtain ⟨hs, ht, hf⟩ := h
  refine ⟨hs, by simp [NVal.closeOut, ht], fun o i ho => ?_⟩
  have ho' : o.length = x.tgt.length - 2 * m := by
    rw [ho]; simp only [NVal.closeOut, List.length_append, List.length_take, List.length_drop]; omega
  show sumOver dim ((x.tgt.drop n).take m) (fun u => x.f (o.take n ++ u ++ u.reverse ++ o.drop n) i) =
    sumOver dim ((y.tgt.drop n).take m) (fun u => y.f (o.take n ++ u ++ u.reverse ++ o.drop n) i)
  rw [← ht]
  refine sumOver_congr dim _ fun u hu => hf _ _ ?_
  have hul : u.length = m := by
    rw [hu.length_eq.symm]; simp; omega
  simp only [List.length_append, List.length_take, List.length_drop, List.length_reverse, hul]; omega

theorem NVal.Agree.trans {x y z : NVal} (h₁ : x.Agree y) (h₂ : y.Agree z) : x.Agree z := by
  obtain ⟨a₁, b₁, c₁⟩ := h₁
  obtain ⟨a₂, b₂, c₂⟩ := h₂
  exact ⟨a₁.trans a₂, b₁.trans b₂, fun o i ho => (c₁ o i ho).trans (c₂ o i (by rw [← b₁]; exact ho))⟩

theorem backward_append_letters {ws : WordProgram} (hB : Backward ws) :
    ∀ ls : List (WordNode ℕ ℕ), (∀ n ∈ ls, ∃ a b, n = .letter a b) → Backward (ws ++ ls)
  | [], _ => by simpa using hB
  | n :: ls, h => by
    obtain ⟨a, b, rfl⟩ := h n List.mem_cons_self
    have h₁ : Backward (ws ++ [WordNode.letter a b]) :=
      backwardS_snoc hB (fun _ _ e => by cases e) (fun _ e => by cases e)
    have := backward_append_letters h₁ ls fun m hm => h m (List.mem_cons_of_mem _ hm)
    simpa [List.append_assoc] using this

section Steps

variable {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (hK : K.DetachedLocal)

include hK in
/-- **The rotation step.** -/
theorem wlpRotStep_val {s : Record} (hg : WlpGood s) (fm : BVForm) (hn : fm.node < s.exprs.length)
    (l : List (ℕ × Bool)) (hl : ∀ x ∈ l, x.1 < s.program.length) :
    WlpGood (wlpRotStep ops s fm l).1 ∧ s.exprs.length ≤ (wlpRotStep ops s fm l).1.exprs.length ∧
      (∀ j < s.exprs.length, nodeValue K (wlpRotStep ops s fm l).1 j = nodeValue K s j) ∧
      (wlpRotStep ops s fm l).2.node < (wlpRotStep ops s fm l).1.exprs.length ∧
      (nodeValue K (wlpRotStep ops s fm l).1 (wlpRotStep ops s fm l).2.node).Agree
        (NVal.rotateOut (itemsString s.program l).length (nodeValue K s fm.node)) := by
  cases l with
  | nil =>
    exact ⟨hg, le_rfl, fun _ _ => rfl, hn, NVal.Agree.rotateOut_zero _⟩
  | cons y l =>
  obtain ⟨hB, ⟨m, hm⟩, hp⟩ := wlpDualNode_spec hg.1 (y :: l) (by simp) hl
  set ws := (wlpDualNode s.program (y :: l)).2
  set p := (wlpDualNode s.program (y :: l)).1
  set s₁ : Record := { s with program := ws }
  have hg₁ : WlpGood s₁ := wlpGood_progExt hg hB ⟨m, hm⟩
  have hv₁ : ∀ j, nodeValue K s₁ j = nodeValue K s j := fun j => by
    show nodeValue K { s with program := ws } j = _
    rw [show ws = s.program ++ m from hm]; exact nodeValue_progExt hK hg m j
  set k := (itemsString s.program (y :: l)).length
  have hx : wlpRotStep ops s fm (y :: l) = (s₁.pushExprs (rotateNodes ops s₁ fm p k), rotateForm ops s₁ fm p) := rfl
  rw [hx]
  dsimp only
  have hlen : (s₁.pushExprs (rotateNodes ops s₁ fm p k)).exprs.length = s.exprs.length + 5 := by
    rw [Record.pushExprs_length]; rfl
  have hside : ∀ (b : Bool) (o : Option ℕ), (rotSideNode ops b (s₁.program.word p) p o).NodesBelow s₁.program.length :=
    fun b o => by cases o <;> exact hp
  refine ⟨wlpGood_pushExprs hg₁ _ fun e he => ?_, by rw [hlen]; omega, fun j hj => ?_, ?_, NVal.agree_of_eq ?_⟩
  · simp only [rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact hside true _
    · exact hside false _
    · trivial
    · trivial
    · trivial
  · rw [nodeValue_pushExprs_lt K s₁ _ hj, hv₁]
  · show s₁.exprs.length + 4 < _; rw [hlen]; show s.exprs.length + 4 < _; omega
  · show nodeValue K _ (s₁.exprs.length + 4) = _
    have e := nodeValue_pushExprs_mid K s₁
      [rotSideNode ops true (s₁.program.word p) p fm.right, rotSideNode ops false (s₁.program.word p) p fm.left,
        .rotMap s₁.exprs.length (s₁.exprs.length + 1) fm.map k,
        .scalar (ops.rotConst fm.right fm.left (s₁.program.word p)) (s₁.exprs.length + 2)] (.rotate fm.node k) []
    simp only [List.length_cons, List.length_nil] at e
    rw [show rotateNodes ops s₁ fm p k = [rotSideNode ops true (s₁.program.word p) p fm.right,
      rotSideNode ops false (s₁.program.word p) p fm.left, .rotMap s₁.exprs.length (s₁.exprs.length + 1) fm.map k,
      .scalar (ops.rotConst fm.right fm.left (s₁.program.word p)) (s₁.exprs.length + 2)] ++ [ENode.rotate fm.node k]
      from rfl, e]
    simp only [ENode.value]
    rw [nodeValue_pushExprs_lt K s₁ _ hn, hv₁]

include hK in
/-- **The juxtaposition step.** -/
theorem wlpJuxtStep_val {s : Record} (hg : WlpGood s) (f₁ f₂ : BVForm) (h₁ : f₁.node < s.exprs.length)
    (h₂ : f₂.node < s.exprs.length) :
    WlpGood (wlpJuxtStep ops s f₁ f₂).1 ∧ s.exprs.length ≤ (wlpJuxtStep ops s f₁ f₂).1.exprs.length ∧
      (∀ j < s.exprs.length, nodeValue K (wlpJuxtStep ops s f₁ f₂).1 j = nodeValue K s j) ∧
      (wlpJuxtStep ops s f₁ f₂).2.node < (wlpJuxtStep ops s f₁ f₂).1.exprs.length ∧
      nodeValue K (wlpJuxtStep ops s f₁ f₂).1 (wlpJuxtStep ops s f₁ f₂).2.node =
        (nodeValue K s f₁.node).tensor (nodeValue K s f₂.node) := by
  set R := ops.gatherR f₁.right f₁.left f₂.right f₂.left
  set L := ops.gatherL f₁.right f₁.left f₂.right f₂.left
  set src := wlpOptWires R L
  set tgt := wlpOptWires f₁.right f₁.left ++ wlpOptWires f₂.right f₂.left
  set W := wlpWireNodes K (src ++ tgt)
  set s₁ : Record := { s with program := s.program ++ W }
  have hB : Backward (s.program ++ W) := backward_append_letters hg.1 W fun n hn => by
    simp only [W, wlpWireNodes, List.mem_map] at hn
    obtain ⟨b, -, rfl⟩ := hn
    exact ⟨_, _, rfl⟩
  have hg₁ : WlpGood s₁ := wlpGood_progExt hg hB ⟨W, rfl⟩
  have hv₁ : ∀ j, nodeValue K s₁ j = nodeValue K s j := fun j => nodeValue_progExt hK hg W j
  set g := s.exprs.length
  set eG : ENode := .fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
    ((List.range src.length).map (s.program.length + ·))
    ((List.range tgt.length).map (s.program.length + src.length + ·))
  set ci := ops.gatherConst f₁.right f₁.left f₂.right f₂.left
  have hx : wlpJuxtStep ops s f₁ f₂ = (s₁.pushExprs ([eG] ++ juxtNodes (g + 1) f₁ f₂ g ci), ⟨g + 4, R, L, g + 3⟩) :=
    rfl
  rw [hx]
  dsimp only
  have hWl : W.length = src.length + tgt.length := by simp [W, wlpWireNodes]
  have hlen : (s₁.pushExprs ([eG] ++ juxtNodes (g + 1) f₁ f₂ g ci)).exprs.length = g + 5 := by
    rw [Record.pushExprs_length]; rfl
  refine ⟨wlpGood_pushExprs hg₁ _ fun e he => ?_, by rw [hlen]; omega, fun j hj => ?_, by
    show g + 4 < _; rw [hlen]; omega, ?_⟩
  · simp only [juxtNodes, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · simp only [List.mem_map, List.mem_range] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        show s.program.length + i < (s.program ++ W).length
        rw [List.length_append, hWl]; omega
      · simp only [List.mem_map, List.mem_range] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        show s.program.length + src.length + i < (s.program ++ W).length
        rw [List.length_append, hWl]; omega
    all_goals trivial
  · rw [nodeValue_pushExprs_lt K s₁ _ hj, hv₁]
  · show nodeValue K _ (g + 4) = _
    have e := nodeValue_pushExprs_mid K s₁ [eG, .mtensor f₁.map f₂.map, .mcomp g (g + 1), .scalar ci (g + 2)]
      (.juxt f₁.node f₂.node) []
    simp only [List.length_cons, List.length_nil] at e
    rw [show [eG] ++ juxtNodes (g + 1) f₁ f₂ g ci = [eG, .mtensor f₁.map f₂.map, .mcomp g (g + 1),
      .scalar ci (g + 2)] ++ [ENode.juxt f₁.node f₂.node] from rfl, show g + 4 = s₁.exprs.length + 4 from rfl, e]
    simp only [ENode.value]
    rw [nodeValue_pushExprs_lt K s₁ _ h₁, nodeValue_pushExprs_lt K s₁ _ h₂, hv₁, hv₁]

include hK in
/-- **The closing step.** -/
theorem wlpCloseStep_val {s : Record} (hg : WlpGood s) (fm : BVForm) (hn : fm.node < s.exprs.length)
    (pos : ℕ) (U : Option (ℕ × ℕ × Bool)) (hU : ∀ k p inv, U = some (k, p, inv) → p < s.program.length) :
    WlpGood (wlpCloseStep s fm pos U).1 ∧ s.exprs.length ≤ (wlpCloseStep s fm pos U).1.exprs.length ∧
      (∀ j < s.exprs.length, nodeValue K (wlpCloseStep s fm pos U).1 j = nodeValue K s j) ∧
      (wlpCloseStep s fm pos U).2.node < (wlpCloseStep s fm pos U).1.exprs.length ∧
      nodeValue K (wlpCloseStep s fm pos U).1 (wlpCloseStep s fm pos U).2.node =
        NVal.closeOut K.A.dim pos (wlpULen s.program U)
          (nodeValue K s fm.node) := by
  rcases U with _ | ⟨k, p, inv⟩
  · refine ⟨hg, le_rfl, fun j _ => rfl, hn, ?_⟩
    show nodeValue K s fm.node = NVal.closeOut K.A.dim pos 0 (nodeValue K s fm.node)
    simp only [NVal.closeOut, Nat.mul_zero, Nat.add_zero, List.take_zero, sumOver, List.append_nil,
      List.reverse_nil, List.take_append_drop]
  · have hp := hU k p inv rfl
    set s₀ : Record := if inv then s else { s with program := s.program ++ [.dual p] }
    set p₀ := if inv then p else s.program.length
    have hg₀ : WlpGood s₀ := by
      cases inv
      · exact wlpGood_progExt hg (backwardS_snoc_dual hg.1 hp) ⟨_, rfl⟩
      · exact hg
    have hv₀ : ∀ j, nodeValue K s₀ j = nodeValue K s j := fun j => by
      cases inv
      · exact nodeValue_progExt hK hg _ j
      · rfl
    have hl₀ : s₀.exprs.length = s.exprs.length := by cases inv <;> rfl
    have hp₀ : p₀ < s₀.program.length := by
      cases inv
      · show s.program.length < (s.program ++ [WordNode.dual p]).length; simp
      · exact hp
    have hw₀ : (s₀.program.word p₀).length = (s.program.word p).length := by
      cases inv
      · show ((s.program ++ [WordNode.dual p]).word s.program.length).length = _
        rw [word_snoc]
        simp [WordNode.read, WordNode.dualWord]
      · rfl
    have hx : wlpCloseStep s fm pos (some (k, p, inv)) =
        (s₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀], ⟨s₀.exprs.length + 1, fm.right, fm.left,
          s₀.exprs.length⟩) := rfl
    rw [hx]
    dsimp only
    have hlen : (s₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).exprs.length = s.exprs.length + 2 := by
      rw [Record.pushExprs_length, hl₀]; rfl
    refine ⟨wlpGood_pushExprs hg₀ _ fun e he => ?_, by rw [hlen]; omega, fun j hj => ?_, by
      show s₀.exprs.length + 1 < _; rw [hlen, hl₀]; omega, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact hp₀
    · rw [nodeValue_pushExprs_lt K s₀ _ (by rw [hl₀]; exact hj), hv₀]
    · show nodeValue K _ (s₀.exprs.length + 1) = _
      have e := nodeValue_pushExprs_mid K s₀ [.close fm.map pos p₀] (.close fm.node pos p₀) []
      simp only [List.length_cons, List.length_nil] at e
      rw [show [ENode.close fm.map pos p₀, ENode.close fm.node pos p₀] = [ENode.close fm.map pos p₀] ++
        [ENode.close fm.node pos p₀] from rfl, e]
      simp only [ENode.value]
      rw [nodeValue_pushExprs_lt K s₀ _ (by rw [hl₀]; exact hn), hv₀, hw₀]
      rfl

end Steps

/-- The stored form of a node has that node. -/
theorem formOf_node (forms : List BVForm) (ρ : ℕ) :
    ((forms.find? fun h => decide (h.node = ρ)).getD ⟨ρ, none, none, 0⟩).node = ρ := by
  cases h : forms.find? (fun h => decide (h.node = ρ)) with
  | none => rfl
  | some f => simpa using List.find?_some h

section Content

variable {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (hK : K.DetachedLocal)

include hK in
/-- **The content of the face beyond after the move, node by node**: the old content rotated by the letters before
`U`, the emitted vector beside it, the closing along `U`, and the rotation by the letters of the new items and of
the items after `U`. -/
theorem wlpContent_val (lk : LeafEmission) (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool)) (new : List RItem)
    (hB : Backward r.program) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hlkB : Backward (r.program ++ lk.prog r d))
    (hlkE : ∀ e ∈ lk.exprs r d, e.NodesBelow (r.program ++ lk.prog r d).length)
    (hρ : (r.faceWith (r.graph.leafKi d)).2.2 < r.exprs.length)
    (hE : ((lk.forms r d).getLastD ⟨(r.exprs ++ lk.exprs r d).length - 1, none, none, 0⟩).node <
      (r.exprs ++ lk.exprs r d).length)
    (hpre : ∀ it ∈ r.wlpPre d, it.node < r.program.length)
    (hsuf : ∀ it ∈ new ++ r.wlpSuf d U, it.node < (r.program ++ lk.prog r d).length)
    (hU : ∀ k p inv, U = some (k, p, inv) → p < r.program.length)
    (hcl : itemsLetters (r.program ++ lk.prog r d) new +
        2 * (wlpULen r.program U) ≤
      (nodeValue K { r with program := r.program ++ lk.prog r d, exprs := r.exprs ++ lk.exprs r d }
        ((lk.forms r d).getLastD ⟨(r.exprs ++ lk.exprs r d).length - 1, none, none, 0⟩).node).tgt.length +
      (nodeValue K r (r.faceWith (r.graph.leafKi d)).2.2).tgt.length) :
    (nodeValue K (wlpContent ops lk r d U new).1 (wlpContent ops lk r d U new).2.node).Agree
      (NVal.rotateOut (itemsString (r.program ++ lk.prog r d) ((new ++ r.wlpSuf d U).map r.wlpItemPair)).length
        (NVal.closeOut K.A.dim (itemsLetters (r.program ++ lk.prog r d) new)
          (wlpULen r.program U)
          (((nodeValue K { r with program := r.program ++ lk.prog r d, exprs := r.exprs ++ lk.exprs r d }
              ((lk.forms r d).getLastD ⟨(r.exprs ++ lk.exprs r d).length - 1, none, none, 0⟩).node)).tensor
            (NVal.rotateOut (itemsString r.program ((r.wlpPre d).map r.wlpItemPair)).length
              (nodeValue K r (r.faceWith (r.graph.leafKi d)).2.2))))) := by
  set s₀ : Record := { r with program := r.program ++ lk.prog r d, exprs := r.exprs ++ lk.exprs r d }
  have hg₀ : WlpGood s₀ := by
    refine ⟨hlkB, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact wlpNodesBelow_le (show r.program.length ≤ (r.program ++ lk.prog r d).length by simp) e (hbelow e he)
    · exact hlkE e he
  set ρ := (r.faceWith (r.graph.leafKi d)).2.2
  set fρ := (r.forms.find? fun h => decide (h.node = ρ)).getD ⟨ρ, none, none, 0⟩
  set fE := (lk.forms r d).getLastD ⟨s₀.exprs.length - 1, none, none, 0⟩
  have hfρ : fρ.node = ρ := formOf_node r.forms ρ
  have hext : r.Extends s₀ := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have hvρ : nodeValue K s₀ ρ = nodeValue K r ρ := nodeValue_extend hK hext hB hbelow ρ hρ
  have hs₀l : s₀.exprs.length = r.exprs.length + (lk.exprs r d).length := by simp [s₀]
  have hpairs : ∀ (l : List RItem), (∀ it ∈ l, it.node < r.program.length) →
      ∀ x ∈ l.map r.wlpItemPair, x.1 < r.program.length := fun l hl x hx => by
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    exact hl it hit
  -- step 1
  obtain ⟨g₁, l₁, v₁, n₁, e₁⟩ := wlpRotStep_val ops hK hg₀ fρ (by rw [hfρ, hs₀l]; omega) ((r.wlpPre d).map r.wlpItemPair)
    fun x hx => by have := hpairs _ hpre x hx; simp only [s₀, List.length_append]; omega
  set x₁ := wlpRotStep ops s₀ fρ ((r.wlpPre d).map r.wlpItemPair)
  -- step 2
  have hE' : fE.node < s₀.exprs.length := hE
  obtain ⟨g₂, l₂, v₂, n₂, e₂⟩ := wlpJuxtStep_val ops hK g₁ fE x₁.2 (by omega) n₁
  set x₂ := wlpJuxtStep ops x₁.1 fE x₁.2
  -- step 3
  have hext₂ : ∃ m, x₂.1.program = r.program ++ m := by
    obtain ⟨⟨a, ha⟩, -⟩ := (wlpRotStep_ext ops s₀ fρ _).trans (wlpJuxtStep_ext ops x₁.1 fE x₁.2)
    exact ⟨lk.prog r d ++ a, by rw [ha, List.append_assoc]⟩
  obtain ⟨m₂, hm₂⟩ := hext₂
  obtain ⟨g₃, l₃, v₃, n₃, e₃⟩ := wlpCloseStep_val hK g₂ x₂.2 n₂ (itemsLetters s₀.program new) U
    fun k p inv hk => by have := hU k p inv hk; rw [hm₂, List.length_append]; omega
  set x₃ := wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) U
  have hext₃ : ∃ m, x₃.1.program = (r.program ++ lk.prog r d) ++ m := by
    obtain ⟨⟨a, ha⟩, -⟩ := ((wlpRotStep_ext ops s₀ fρ _).trans (wlpJuxtStep_ext ops x₁.1 fE x₁.2)).trans
      (wlpCloseStep_ext x₂.1 x₂.2 (itemsLetters s₀.program new) U)
    exact ⟨a, ha⟩
  obtain ⟨m₃, hm₃⟩ := hext₃
  -- step 4
  obtain ⟨-, -, -, -, e₄⟩ := wlpRotStep_val ops hK g₃ x₃.2 n₃ ((new ++ r.wlpSuf d U).map r.wlpItemPair)
    fun x hx => by
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
      have := hsuf it hit
      show it.node < _
      rw [hm₃, List.length_append]; omega
  have hstr' : ∀ (ws m : WordProgram) (l : List RItem), (∀ it ∈ l, it.node < ws.length) →
      itemsString (ws ++ m) (l.map r.wlpItemPair) = itemsString ws (l.map r.wlpItemPair) :=
    fun ws m l hl => by
      unfold itemsString
      refine List.flatMap_congr fun x hx => ?_
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
      simp only [crossWord]
      rw [show (r.wlpItemPair it).1 = it.node from rfl, WordProgram.word_append _ _ (hl it hit)]
  have hstr : ∀ (m : WordProgram) (l : List RItem), (∀ it ∈ l, it.node < r.program.length) →
      itemsString (r.program ++ m) (l.map r.wlpItemPair) = itemsString r.program (l.map r.wlpItemPair) :=
    fun m l hl => hstr' r.program m l hl
  have hu : (wlpULen x₂.1.program U) =
      (wlpULen r.program U) := by
    rcases U with _ | ⟨k, p, inv⟩
    · rfl
    · show (x₂.1.program.word p).length = (r.program.word p).length
      rw [hm₂, WordProgram.word_append _ _ (hU k p inv rfl)]
  have hk₁ : (itemsString s₀.program ((r.wlpPre d).map r.wlpItemPair)).length =
      (itemsString r.program ((r.wlpPre d).map r.wlpItemPair)).length := by
    show (itemsString (r.program ++ lk.prog r d) _).length = _
    rw [hstr _ _ hpre]
  have hv₁t : (nodeValue K x₁.1 x₁.2.node).tgt.length = (nodeValue K r ρ).tgt.length := by
    rw [e₁.2.1, hfρ, hvρ]; simp [NVal.rotateOut]; omega
  have A₃ : (nodeValue K x₃.1 x₃.2.node).Agree (NVal.closeOut K.A.dim (itemsLetters s₀.program new)
      (wlpULen r.program U)
      ((nodeValue K s₀ fE.node).tensor (NVal.rotateOut (itemsString r.program ((r.wlpPre d).map r.wlpItemPair)).length
        (nodeValue K r ρ)))) := by
    rw [e₃, e₂, v₁ _ hE', hu]
    refine NVal.Agree.closeOut (NVal.Agree.tensor (NVal.Agree.refl _) ?_) _ _ _ ?_
    · rw [← hk₁, ← hvρ, ← hfρ]; exact e₁
    · simp only [NVal.tensor, List.length_append, hv₁t]; exact hcl
  show (nodeValue K (wlpRotStep ops x₃.1 x₃.2 _).1 (wlpRotStep ops x₃.1 x₃.2 _).2.node).Agree _
  have A₄ := e₄.trans (A₃.rotateOut _)
  rw [hm₃, hstr' _ m₃ _ hsuf] at A₄
  exact A₄

end Content

/-- **The content at an index list of its reading**, split into the legs before, the new names, the legs of the
decoder and the legs after. -/
theorem wlp_content_at (dim : ℕ → ℕ) (Ev ρv : NVal) (k₁ k₂ k₃ u p a b s : ℕ) (hk₁ : k₁ = p) (hk₂ : k₂ = a + b)
    (hk₃ : k₃ = a + b + s) (hE : Ev.tgt.length = a + b + u) (hV : ρv.tgt.length = p + u + s) (l : List ℕ)
    (hl : l.length = p + a + b + s) :
    (NVal.rotateOut k₃ (NVal.closeOut dim k₂ u (NVal.tensor Ev (NVal.rotateOut k₁ ρv)))).f l [] =
      sumOver dim (Ev.tgt.drop (a + b)) (fun w =>
        Ev.f ((l.drop p).take a ++ (l.drop (p + a)).take b ++ w) [] * ρv.f (l.take p ++ w.reverse ++ l.drop (p + a + b)) []) := by
  rw [hk₁, hk₂, hk₃]
  have hsplit : l = l.take p ++ (l.drop p).take a ++ (l.drop (p + a)).take b ++ l.drop (p + a + b) := by
    rw [show l.drop (p + a + b) = ((l.drop p).drop a).drop b by simp [List.drop_drop, Nat.add_assoc],
      show l.drop (p + a) = (l.drop p).drop a by simp [List.drop_drop]]
    simp only [List.append_assoc, List.take_append_drop]
  conv_lhs => rw [hsplit]
  exact beyond_value dim Ev ρv a b u p s hE hV _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega)
    (by simp; omega)

end SymPlGH.Paper.Section14Record
