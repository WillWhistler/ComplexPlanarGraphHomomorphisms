module

public import SymPlGH.Paper.Section14RecordMoveWLPEmissionRun
public import SymPlGH.Paper.Section14RecordMoveWLPMembers
public import SymPlGH.Paper.Section14RecordMoveWLPDeadLeaf
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Covered
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCovered
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvInputs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtend
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCovered
public import SymPlGH.Paper.Section14RecordMoveClearVertexCoreVerts
public import SymPlGH.Paper.Section14RecordMoveWLPInvLegs

/-!
# The move for one term at an unshaded doubled leaf keeps the record covered (Lemma 14.11, proof of Lemma 14.23)

The move for one term at an unshaded doubled leaf (`wlpStep` with the emission of the kit `leafEmission`) appends
nodes to the program and to the expressions. Following its steps against the record `F` after the move, every
expression of a step is covered over the program of `F` (`WLPCovIn`): the old ones through the growth of the program
(`PlusCatalogue.nodeCovered_ext`), the transports of the rotations (`PlusCatalogue.RotCovered`), the base vector of
the other wire of the emission, the box `1` and the gathering map of the juxtaposition (`PlusCatalogue.FormsCovered`);
the other new nodes refer only to nodes of the program of `F`. So the move keeps the record covered
(`wlpStep_covered`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {letters : List ℕ}

/-- **A step of the move covered against the record `F`**: it extends to `F`, every expression is covered over the
program of `F`, and the form has bank wires. -/
structure WLPCovIn (Cat : PlusCatalogue Pd) (K : RecordKit) (F : Record) (rf : Record × BVForm) : Prop where
  ext : WlpExt rf.1 F
  cov : ∀ e ∈ rf.1.exprs, Cat.NodeCovered F.program K e
  right : OptBank (fun s b => K.bank s (K.wire b)) true rf.2.right
  left : OptBank (fun s b => K.bank s (K.wire b)) false rf.2.left

/-! ## Extensions -/

theorem WlpExt.length_le {s F : Record} (h : WlpExt s F) : s.program.length ≤ F.program.length := by
  obtain ⟨⟨m, hm⟩, -⟩ := h
  rw [hm, List.length_append]; omega

theorem WlpExt.legWord {s F : Record} (h : WlpExt s F) {l : List ℕ} (hl : ∀ p ∈ l, p < s.program.length) :
    legWord F.program l = legWord s.program l := by
  obtain ⟨⟨m, hm⟩, -⟩ := h
  rw [hm]; exact legWord_append _ _ _ hl

theorem WlpExt.mem {s F : Record} (h : WlpExt s F) {e : ENode} (he : e ∈ s.exprs) : e ∈ F.exprs := by
  obtain ⟨-, ⟨m, hm⟩⟩ := h
  rw [hm]; exact List.mem_append_left _ he

theorem WlpExt.refl (s : Record) : WlpExt s s := ⟨⟨[], (List.append_nil _).symm⟩, ⟨[], (List.append_nil _).symm⟩⟩

/-! ## The written strings -/

/-- The node written for a string lies on the grown program, when the items lie on the program. -/
theorem pushAll_fst_lt (ws : WordProgram) : ∀ (l : List (ℕ × Bool)), (∀ x ∈ l, x.1 < ws.length) →
    ∀ P, (pushAll ws l).1 = some P → P < (pushAll ws l).2.length
  | [], _, P, h => by simp [pushAll] at h
  | (p, b) :: xs, hl, P, h => by
    have hx : p < ws.length := hl (p, b) List.mem_cons_self
    obtain ⟨m, hm⟩ := pushAll_ext ws xs
    have hle : ws.length ≤ (pushAll ws xs).2.length := by rw [hm, List.length_append]; omega
    simp only [pushAll, Option.some.injEq] at h
    subst h
    show (pushNodeS (pushAll ws xs).2 (pushAll ws xs).1 p b).1 < (pushNodeS (pushAll ws xs).2 (pushAll ws xs).1 p b).2.length
    generalize (pushAll ws xs).1 = acc
    generalize (pushAll ws xs).2 = ws' at hle
    rcases acc with _ | Q <;> cases b <;> simp only [pushNodeS, List.length_append, List.length_cons,
      List.length_nil] <;> omega

theorem wlpDualNode_lt (ws : WordProgram) {l : List (ℕ × Bool)} (hne : l ≠ []) (hl : ∀ x ∈ l, x.1 < ws.length) :
    (wlpDualNode ws l).1 < (wlpDualNode ws l).2.length := by
  have hl' : ∀ x ∈ wlpDualPairs l, x.1 < ws.length := fun x hx => by
    simp only [wlpDualPairs, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hl y hy
  obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil (show wlpDualPairs l ≠ [] by simp [wlpDualPairs, hne])
  unfold wlpDualNode
  rw [hy] at hl' ⊢
  exact pushAll_fst_lt ws (y :: ys) hl' _ rfl

/-- The letters of the wires written after a program, at their addresses. -/
theorem legWord_wlpWires (K : RecordKit) (ws : WordProgram) (C : List ℕ) :
    ∀ (A B : List ℕ) (base : ℕ), base = ws.length + A.length →
      legWord (ws ++ wlpWireNodes K (A ++ B ++ C)) ((List.range B.length).map fun j => base + j) = B.map K.wire
  | _, [], _, _ => by simp [legWord]
  | A, b :: B, base, hb => by
    have ih := legWord_wlpWires K ws C (A ++ [b]) B (base + 1) (by simp [hb]; omega)
    rw [show A ++ [b] ++ B ++ C = A ++ b :: B ++ C by simp] at ih
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [legWord, List.flatMap_cons] at ih ⊢
    have e₁ : (List.map ((fun j => base + j) ∘ Nat.succ) (List.range B.length)) =
        List.map (fun j => base + 1 + j) (List.range B.length) :=
      List.map_congr_left fun j _ => by simp only [Function.comp]; omega
    rw [e₁, ih]
    have e₂ : ws ++ wlpWireNodes K (A ++ b :: B ++ C) =
        (ws ++ wlpWireNodes K A) ++ (.letter (K.wire b).1 (K.wire b).2 :: wlpWireNodes K (B ++ C)) := by
      simp [wlpWireNodes, List.append_assoc]
    have e₃ : base + 0 = (ws ++ wlpWireNodes K A).length + 0 := by simp [hb, wlpWireNodes]
    rw [e₂, e₃, word_at _ _ 0 (by simp)]
    simp [WordNode.read]

/-! ## The steps -/

section Steps

variable {Kt' : OpenKit}
  (ops : KitFormOps K Kt' letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {F : Record}

/-- The nodes of a rotation across the string of a node of the program of `F` are covered. -/
theorem rotateNodes_covF (hrc : Cat.RotCovered K ops) {r : Record} {fm : BVForm} {P k : ℕ}
    (hP : P < F.program.length) (hw : r.program.word P = F.program.word P)
    (hon : MagicBlocks.OnWord letters (F.program.word P))
    (hR : OptBank (fun s b => K.bank s (K.wire b)) true fm.right)
    (hL : OptBank (fun s b => K.bank s (K.wire b)) false fm.left) :
    ∀ e ∈ rotateNodes ops r fm P k, Cat.NodeCovered F.program K e := by
  intro e he
  simp only [rotateNodes, hw, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact rotSideNode_covered ops hrc hP hon true _ hR
  · exact rotSideNode_covered ops hrc hP hon false _ hL
  · exact hrc.1
  · trivial
  · trivial

/-- **A rotation by the letters of a list of items keeps the steps covered.** -/
theorem WLPCovIn.rot (hrc : Cat.RotCovered K ops)
    (hon : ∀ p < F.program.length, MagicBlocks.OnWord letters (F.program.word p)) {rf : Record × BVForm}
    (h : WLPCovIn Cat K F rf) (l : List (ℕ × Bool)) (hl : ∀ x ∈ l, x.1 < rf.1.program.length)
    (hext : WlpExt (wlpRotStep ops rf.1 rf.2 l).1 F) : WLPCovIn Cat K F (wlpRotStep ops rf.1 rf.2 l) := by
  cases l with
  | nil => exact h
  | cons x l =>
    have hP : (wlpDualNode rf.1.program (x :: l)).1 < (wlpDualNode rf.1.program (x :: l)).2.length :=
      wlpDualNode_lt _ (List.cons_ne_nil x l) hl
    have hprog : (wlpRotStep ops rf.1 rf.2 (x :: l)).1.program = (wlpDualNode rf.1.program (x :: l)).2 :=
      Record.pushExprs_program' _ _
    have hPF : (wlpDualNode rf.1.program (x :: l)).1 < F.program.length :=
      lt_of_lt_of_le hP (hprog ▸ hext.length_le)
    have hw : F.program.word (wlpDualNode rf.1.program (x :: l)).1 =
        (wlpDualNode rf.1.program (x :: l)).2.word (wlpDualNode rf.1.program (x :: l)).1 := by
      rw [← hprog]; exact hext.word (by rw [hprog]; exact hP)
    have honP := hon _ hPF
    have honP' : MagicBlocks.OnWord letters
        (({ rf.1 with program := (wlpDualNode rf.1.program (x :: l)).2 } : Record).program.word
          (wlpDualNode rf.1.program (x :: l)).1) := by
      show MagicBlocks.OnWord letters ((wlpDualNode rf.1.program (x :: l)).2.word _)
      rw [← hw]; exact honP
    have hex : (wlpRotStep ops rf.1 rf.2 (x :: l)).1.exprs = rf.1.exprs ++
        rotateNodes ops { rf.1 with program := (wlpDualNode rf.1.program (x :: l)).2 } rf.2
          (wlpDualNode rf.1.program (x :: l)).1 (itemsString rf.1.program (x :: l)).length :=
      Record.pushExprs_exprs _ _
    refine ⟨hext, fun e he => ?_, optBank_rotWire ops honP' h.right, optBank_rotWire ops honP' h.left⟩
    rw [hex] at he
    rcases List.mem_append.mp he with he | he
    · exact h.cov e he
    · exact rotateNodes_covF ops hrc hPF hw.symm honP h.right h.left e he

/-- An emission only appends to the program and to the expressions. -/
theorem emitStep_wext (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm) :
    WlpExt s (emitStep ops cT side s f).1 := by
  unfold emitStep
  split
  · exact WlpExt.refl s
  · exact ⟨⟨_, Record.pushExprs_program' _ _⟩, ⟨_, Record.pushExprs_exprs _ _⟩⟩

/-- The word of the third node of the emission. -/
theorem emitWords_word_two (ws : WordProgram) (m a : ℕ) (more : WordProgram) :
    (ws ++ emitWords K ws.length m (some a) ++ more).word (ws.length + 2) = [K.wire a] := by
  have e : ws ++ emitWords K ws.length m (some a) ++ more =
      ws ++ ([.letter (K.wire m).1 (K.wire m).2, .dual ws.length, .letter (K.wire a).1 (K.wire a).2] ++ more) := by
    simp [emitWords, List.append_assoc]
  rw [e, word_at _ _ 2 (by simp)]
  simp [WordNode.read]

/-- **The emission keeps the steps covered**: the base vector of the other wire is in the catalogue, the box `1`
too, and the other nodes refer to the program of `F`. -/
theorem WLPCovIn.emit (hFC : Cat.FormsCovered K ops) (cT : ℕ → ℕ) (side : Bool)
    (hbel : ∀ e ∈ F.exprs, e.NodesBelow F.program.length) {rf : Record × BVForm} (h : WLPCovIn Cat K F rf)
    (hext : WlpExt (emitStep ops cT side rf.1 rf.2).1 F) : WLPCovIn Cat K F (emitStep ops cT side rf.1 rf.2) := by
  rcases hm : rf.2.sideWire side with _ | m
  · have e : emitStep ops cT side rf.1 rf.2 = rf := by simp only [emitStep, hm]
    rw [e]; exact h
  have hsd : ∀ a, rf.2.sideWire (!side) = some a → K.bank (!side) (K.wire a) := by
    intro a ha
    cases side
    · exact h.right a ha
    · exact h.left a ha
  set n := rf.1.program.length with hn
  set o := rf.2.sideWire (!side) with ho
  have hstep : emitStep ops cT side rf.1 rf.2 =
      ((({ rf.1 with program := rf.1.program ++ emitWords K n m o } : Record)).pushExprs
        (emitNodes ops side (cT m) rf.1.exprs.length rf.2.map n (n + 1) (n + 2) o),
        emitForm side rf.1.exprs.length o) := by
    simp only [emitStep, hm]; rfl
  rw [hstep] at hext ⊢
  have hex : ((({ rf.1 with program := rf.1.program ++ emitWords K n m o } : Record)).pushExprs
      (emitNodes ops side (cT m) rf.1.exprs.length rf.2.map n (n + 1) (n + 2) o)).exprs =
      rf.1.exprs ++ emitNodes ops side (cT m) rf.1.exprs.length rf.2.map n (n + 1) (n + 2) o :=
    Record.pushExprs_exprs _ _
  have hprog : ((({ rf.1 with program := rf.1.program ++ emitWords K n m o } : Record)).pushExprs
      (emitNodes ops side (cT m) rf.1.exprs.length rf.2.map n (n + 1) (n + 2) o)).program =
      rf.1.program ++ emitWords K n m o := Record.pushExprs_program' _ _
  refine ⟨hext, fun e he => ?_, ?_, ?_⟩
  · have hb := hbel e (hext.mem he)
    rw [hex] at he
    rcases List.mem_append.mp he with he | he
    · exact h.cov e he
    rcases ho' : o with _ | a
    · rw [ho'] at he
      cases side <;> simp only [emitNodes, List.mem_cons, List.not_mem_nil, or_false, Bool.false_eq_true,
        ite_false, ite_true] at he <;> rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact hb
        | trivial
        | (show (Cat.fixed ops.unitTag (legWord F.program []) (legWord F.program [])).isSome
           simpa [legWord] using hFC.unit)
    · rw [ho'] at he
      have hpA : n + 2 < (rf.1.program ++ emitWords K n m o).length := by
        rw [ho']; simp [emitWords, hn]
      have hwA : F.program.word (n + 2) = [K.wire a] := by
        have := hext.word (p := n + 2) (by rw [hprog]; exact hpA)
        rw [this, hprog, ho', ← List.append_nil (rf.1.program ++ _), hn]
        exact emitWords_word_two rf.1.program m a []
      have hfix : Cat.NodeCovered F.program K (.fixed (ops.baseTag a) [] [n + 2]) := by
        show (Cat.fixed (ops.baseTag a) (legWord F.program []) (legWord F.program [n + 2])).isSome
        simp only [legWord, List.flatMap_nil, List.flatMap_cons, List.append_nil, hwA]
        exact hFC.base (!side) a (hsd a ho')
      have hhold : Cat.NodeCovered F.program K (.fixedMap (ops.holdTag (!side) a) [n + 2] [n + 2]) := by
        show (Cat.fixed (ops.holdTag (!side) a) (legWord F.program [n + 2]) (legWord F.program [n + 2])).isSome
        simp only [legWord, List.flatMap_nil, List.flatMap_cons, List.append_nil, hwA]
        have hb := hsd a ho'
        have hR : OptBank (fun s b => K.bank s (K.wire b)) true (holdR (!side) a) := by
          intro b hb'; cases side <;> simp [holdR] at hb' <;> subst hb' <;> exact hb
        have hL : OptBank (fun s b => K.bank s (K.wire b)) false (holdL (!side) a) := by
          intro b hb'; cases side <;> simp [holdL] at hb' <;> subst hb' <;> exact hb
        have hg := hFC.gather (holdR (!side) a) (holdL (!side) a) none none hR hL (fun b hb => by simp at hb)
          (fun b hb => by simp at hb)
        obtain ⟨g₁, g₂, -⟩ := ops.gather_one (!side) a hb
        rw [g₁, g₂] at hg
        have hw : K.baseWordOf (holdR (!side) a) (holdL (!side) a) = [K.wire a] := by
          cases side <;> simp [RecordKit.baseWordOf, holdR, holdL]
        unfold KitFormOps.holdTag
        simpa only [hw, baseWordOf_none_none, List.append_nil] using hg
      cases side <;> simp only [emitNodes, List.mem_cons, List.not_mem_nil, or_false, Bool.false_eq_true,
        ite_false, ite_true] at he <;> rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact hb
        | trivial
        | exact hfix
        | exact hhold
  · show OptBank _ true (emitForm side rf.1.exprs.length o).right
    rcases ho' : o with _ | a
    · simp [emitForm, OptBank]
    · have hb := hsd a ho'
      cases side
      · intro b hb'; simp [emitForm] at hb'; subst hb'; exact hb
      · intro b hb'; simp [emitForm] at hb'
  · show OptBank _ false (emitForm side rf.1.exprs.length o).left
    rcases ho' : o with _ | a
    · simp [emitForm, OptBank]
    · have hb := hsd a ho'
      cases side
      · intro b hb'; simp [emitForm] at hb'
      · intro b hb'; simp [emitForm] at hb'; subst hb'; exact hb

/-- **The closing along `U` keeps the steps covered.** -/
theorem WLPCovIn.close (hbel : ∀ e ∈ F.exprs, e.NodesBelow F.program.length) {rf : Record × BVForm}
    (h : WLPCovIn Cat K F rf) (pos : ℕ) (U : Option (ℕ × ℕ × Bool))
    (hext : WlpExt (wlpCloseStep rf.1 rf.2 pos U).1 F) : WLPCovIn Cat K F (wlpCloseStep rf.1 rf.2 pos U) := by
  rcases U with _ | ⟨k, p, inv⟩
  · exact h
  refine ⟨hext, fun e he => ?_, h.right, h.left⟩
  have hb := hbel e (hext.mem he)
  cases inv <;> simp only [wlpCloseStep, Bool.false_eq_true, ite_false, ite_true, Record.pushExprs_exprs,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with he | rfl | rfl <;> first | exact h.cov e he | exact hb

/-- **The juxtaposition with the gathering map keeps the steps covered.** -/
theorem WLPCovIn.juxt (hFC : Cat.FormsCovered K ops) {rf : Record × BVForm} (h : WLPCovIn Cat K F rf)
    {f₁ : BVForm} (h₁R : OptBank (fun s b => K.bank s (K.wire b)) true f₁.right)
    (h₁L : OptBank (fun s b => K.bank s (K.wire b)) false f₁.left)
    (hext : WlpExt (wlpJuxtStep ops rf.1 f₁ rf.2).1 F) : WLPCovIn Cat K F (wlpJuxtStep ops rf.1 f₁ rf.2) := by
  set R := ops.gatherR f₁.right f₁.left rf.2.right rf.2.left with hR
  set L := ops.gatherL f₁.right f₁.left rf.2.right rf.2.left with hL
  set src := wlpOptWires R L with hsrc
  set tgt := wlpOptWires f₁.right f₁.left ++ wlpOptWires rf.2.right rf.2.left with htgt
  set n₀ := rf.1.program.length with hn₀
  have bR := ops.gather_bankR _ _ _ _ h₁R h₁L h.right h.left
  have bL := ops.gather_bankL _ _ _ _ h₁R h₁L h.right h.left
  have hprog : (wlpJuxtStep ops rf.1 f₁ rf.2).1.program = rf.1.program ++ wlpWireNodes K (src ++ tgt) :=
    Record.pushExprs_program' _ _
  have hex : (wlpJuxtStep ops rf.1 f₁ rf.2).1.exprs = rf.1.exprs ++
      ([.fixedMap (ops.gatherTag f₁.right f₁.left rf.2.right rf.2.left) ((List.range src.length).map (n₀ + ·))
          ((List.range tgt.length).map (n₀ + src.length + ·))] ++
        juxtNodes (rf.1.exprs.length + 1) f₁ rf.2 rf.1.exprs.length
          (ops.gatherConst f₁.right f₁.left rf.2.right rf.2.left)) :=
    Record.pushExprs_exprs _ _
  have hlen : (wlpJuxtStep ops rf.1 f₁ rf.2).1.program.length = n₀ + src.length + tgt.length := by
    rw [hprog]; simp [wlpWireNodes, hn₀]; omega
  have hS : legWord F.program ((List.range src.length).map (n₀ + ·)) = K.baseWordOf R L := by
    rw [hext.legWord (fun p hp => by
      simp only [List.mem_map, List.mem_range] at hp; obtain ⟨j, hj, rfl⟩ := hp; rw [hlen]; omega), hprog]
    have := legWord_wlpWires K rf.1.program tgt [] src n₀ (by simp [hn₀])
    rw [List.nil_append] at this
    rw [this, hsrc]; simp [wlpOptWires, RecordKit.baseWordOf]
  have hT : legWord F.program ((List.range tgt.length).map (n₀ + src.length + ·)) =
      K.baseWordOf f₁.right f₁.left ++ K.baseWordOf rf.2.right rf.2.left := by
    rw [hext.legWord (fun p hp => by
      simp only [List.mem_map, List.mem_range] at hp; obtain ⟨j, hj, rfl⟩ := hp; rw [hlen]; omega), hprog]
    have := legWord_wlpWires K rf.1.program [] src tgt (n₀ + src.length) (by simp [hn₀])
    rw [List.append_nil] at this
    rw [this, htgt]; simp [wlpOptWires, RecordKit.baseWordOf]
  refine ⟨hext, fun e he => ?_, bR, bL⟩
  rw [hex] at he
  rcases List.mem_append.mp he with he | he
  · exact h.cov e he
  rcases List.mem_append.mp he with he | he
  · simp only [List.mem_singleton] at he
    subst he
    show (Cat.fixed _ (legWord F.program _) (legWord F.program _)).isSome
    rw [hS, hT]
    exact hFC.gather _ _ _ _ h₁R h₁L h.right h.left
  · simp only [juxtNodes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> trivial

end Steps

/-! ## The items of a record -/

section Items

variable {r : Record}

theorem allItems_of_faceWith (j : ℕ) {it : RItem} (h : it ∈ (r.faceWith j).2.1.flatten) : it ∈ r.allItems := by
  unfold Record.faceWith at h
  rcases hf : r.faces.find? (fun f => decide (j ∈ f.1)) with _ | f
  · rw [hf] at h; simp at h
  · rw [hf] at h
    exact List.mem_flatMap.mpr ⟨f, List.mem_of_find?_eq_some hf, h⟩

theorem node_lt_of_faceWith (hS : StageInv K letters r) (j : ℕ) {it : RItem}
    (h : it ∈ (r.faceWith j).2.1.flatten) : it.node < r.program.length :=
  vac_item_node_lt hS (allItems_of_faceWith j h)

theorem node_lt_of_stretchAt (hS : StageInv K letters r) {j : ℕ} {t : Bool × RTree} (ht : t ∈ r.stretchAt j)
    {it : RItem} (hit : it ∈ t.2.ritems) : it.node < r.program.length := by
  unfold Record.stretchAt at ht
  rcases hl : r.stretches.lookup j with _ | l
  · rw [hl] at ht; simp at ht
  · rw [hl] at ht
    obtain ⟨s, hs, rfl⟩ := lookup_some_mem_cv hl
    have hmem : t.2 ∈ r.trees :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨t, ht, rfl⟩⟩)
    exact RTree.node_lt_of_ritems_vi t.2 (hS.treesBelow _ hmem) it hit

theorem node_lt_of_stretchItems (hS : StageInv K letters r) {j : ℕ} {it : RItem} (h : it ∈ r.stretchItems j) :
    it.node < r.program.length := by
  obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp h
  exact node_lt_of_stretchAt hS ht hit

theorem vertexTreeAt_below (hS : StageInv K letters r) (j : ℕ) :
    (r.vertexTreeAt j).NodesBelow r.program.length := by
  unfold Record.vertexTreeAt
  rcases hl : r.vertexTrees.lookup j with _ | t
  · simp [RTree.NodesBelow, RForest.NodesBelow]
  · obtain ⟨s, hs, rfl⟩ := lookup_some_mem_cv hl
    exact hS.treesBelow _ (List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩))

theorem node_lt_of_vertexTreeAt (hS : StageInv K letters r) {j : ℕ} {it : RItem}
    (hit : it ∈ (r.vertexTreeAt j).ritems) : it.node < r.program.length :=
  RTree.node_lt_of_ritems_vi _ (vertexTreeAt_below hS j) it hit

theorem hubSplit_node_lt {b : ℕ} {t : RTree} {k p : ℕ} {inv : Bool} {cz : ℕ} {th : RForest}
    (h : hubSplit t = some (some (k, p, inv), cz, th)) (hb : t.NodesBelow b) : p < b := by
  unfold hubSplit at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h
  · obtain ⟨⟨rfl, rfl, rfl⟩, -, -⟩ := h
    exact hb.1.1
  · obtain ⟨⟨rfl, rfl, rfl⟩, -, -⟩ := h
    exact hb.1

theorem node_lt_of_leafU (hS : StageInv K letters r) (d : ℕ) :
    ∀ x ∈ r.leafUPairs d, x.1 < r.program.length := by
  intro x hx
  unfold Record.leafUPairs Record.leafU at hx
  rcases hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) with _ | ⟨U, cz, th⟩
  · rw [hs] at hx; simp [leafNear] at hx
  · rw [hs] at hx
    rcases U with _ | ⟨k, p, inv⟩
    · simp [leafNear] at hx
    · simp only [leafNear, List.map_cons, List.map_nil, List.mem_singleton] at hx
      subst hx
      exact hubSplit_node_lt hs (vertexTreeAt_below hS _)

theorem node_lt_of_leafInterval (hS : StageInv K letters r) (d : ℕ) {it : RItem}
    (h : it ∈ (r.leafInterval d).flatMap (fun t => t.2.ritems)) : it.node < r.program.length := by
  obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp h
  unfold Record.leafInterval at ht
  rcases List.mem_append.mp ht with ht | ht
  · exact node_lt_of_stretchAt hS ht hit
  rcases List.mem_cons.mp ht with rfl | ht
  · exact node_lt_of_vertexTreeAt hS hit
  · exact node_lt_of_stretchAt hS ht hit

theorem node_lt_of_bigonPre (hS : StageInv K letters r) (d : ℕ) {it : RItem} (h : it ∈ r.bigonPre d) :
    it.node < r.program.length := by
  unfold Record.bigonPre at h
  split at h
  · simp at h
  · have h' := List.mem_of_mem_take h
    exact node_lt_of_faceWith hS d ((faceReading_mem_iff _ _).mp h')

theorem node_lt_of_wlpPre (hS : StageInv K letters r) (d : ℕ) {it : RItem} (h : it ∈ r.wlpPre d) :
    it.node < r.program.length := by
  unfold Record.wlpPre at h
  rcases List.mem_append.mp h with h | h
  · refine node_lt_of_faceWith hS (r.graph.leafKi d) ?_
    simp only [List.mem_flatten, List.mem_reverse] at h ⊢
    obtain ⟨l, hl, hit⟩ := h
    exact ⟨l, List.mem_of_mem_drop hl, hit⟩
  · exact node_lt_of_stretchItems hS h

theorem node_lt_of_wlpSuf (hS : StageInv K letters r) (d : ℕ) (U : Option (ℕ × ℕ × Bool)) {it : RItem}
    (h : it ∈ r.wlpSuf d U) : it.node < r.program.length := by
  unfold Record.wlpSuf at h
  refine node_lt_of_faceWith hS (r.graph.leafKi d) ?_
  rcases List.mem_append.mp h with h | h
  · have h' := List.mem_of_mem_drop (List.mem_of_mem_drop h)
    rw [List.mem_flatten]
    by_cases hi : (r.faceWith (r.graph.leafKi d)).1.idxOf (r.graph.leafKi d) < (r.faceWith (r.graph.leafKi d)).2.1.length
    · rw [List.getD_eq_getElem _ _ hi] at h'
      exact ⟨_, List.getElem_mem hi, h'⟩
    · rw [List.getD_eq_default _ _ (by omega)] at h'
      simp at h'
  · simp only [List.mem_flatten, List.mem_reverse] at h ⊢
    obtain ⟨l, hl, hit⟩ := h
    exact ⟨l, List.mem_of_mem_take hl, hit⟩

/-- The forms of a record have bank wires, and so has the default form. -/
theorem banks_find (hS : StageInv K letters r) (p : BVForm → Bool) (n : ℕ) :
    OptBank (fun s b => K.bank s (K.wire b)) true ((r.forms.find? p).getD ⟨n, none, none, 0⟩).right ∧
      OptBank (fun s b => K.bank s (K.wire b)) false ((r.forms.find? p).getD ⟨n, none, none, 0⟩).left := by
  rcases hf : r.forms.find? p with _ | fm
  · exact ⟨fun b hb => by simp at hb, fun b hb => by simp at hb⟩
  · have hm := hS.formsInBanks fm (List.mem_of_find?_eq_some hf)
    exact ⟨fun b hb => hm.1 b hb, fun b hb => hm.2 b hb⟩

end Items

/-! ## The move -/

section Move

variable {Kt' : OpenKit}
  (ops : KitFormOps K Kt' letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {F : Record}

/-- The record with the program and the expressions of the emitted vector written after those of `r`. -/
def wlpEmitStart (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (r : Record) (d : ℕ) : Record :=
  { r with program := r.program ++ (leafEmission ops cT dT).prog r d
           exprs := r.exprs ++ (leafEmission ops cT dT).exprs r d }

/-- With an exposed wire, the emission writes the node of the dual of its letter before the end of the program. -/
theorem leafAligned_lt_emit (cT : ℕ → ℕ) (r : Record) (d : ℕ) {m : ℕ}
    (hm : (r.leafAligned ops d).2.sideWire (r.hubSide d) = some m) :
    (r.leafAligned ops d).1.program.length + 1 <
      (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1.program.length := by
  have e : (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1.program =
      (r.leafAligned ops d).1.program ++ emitWords K (r.leafAligned ops d).1.program.length m
        ((r.leafAligned ops d).2.sideWire (!(r.hubSide d))) := by
    simp only [emitStep, hm]; exact Record.pushExprs_program' _ _
  rw [e]; simp [emitWords]

theorem leafAligned_lt_leafRun (cT : ℕ → ℕ) (r : Record) (d : ℕ) {m : ℕ}
    (hm : (r.leafAligned ops d).2.sideWire (r.hubSide d) = some m) :
    (r.leafAligned ops d).1.program.length + 1 < (r.leafRun ops cT d).1.program.length :=
  lt_of_lt_of_le (leafAligned_lt_emit ops cT r d hm) (WlpExt.length_le (wlpRotStep_ext ops _ _ _))

theorem leafRun_wext (cT : ℕ → ℕ) (r : Record) (d : ℕ) : WlpExt r (r.leafRun ops cT d).1 := by
  unfold Record.leafRun Record.leafAligned
  exact ((wlpRotStep_ext ops _ _ _).trans (emitStep_wext ops _ _ _ _)).trans (wlpRotStep_ext ops _ _ _)

/-- **The run of the emission keeps the steps covered.** -/
theorem leafRun_covIn (hrc : Cat.RotCovered K ops) (hFC : Cat.FormsCovered K ops) (hCat : Cat.FlatRename)
    (hK : K.DetachedLocal) (cT : ℕ → ℕ)
    (hon : ∀ p < F.program.length, MagicBlocks.OnWord letters (F.program.word p))
    (hbel : ∀ e ∈ F.exprs, e.NodesBelow F.program.length) {r : Record} (d : ℕ) (hS : StageInv K letters r)
    (hcov : Record.Covered Cat K r) (hext : WlpExt (r.leafRun ops cT d).1 F) :
    WLPCovIn Cat K F (r.leafRun ops cT d) := by
  have hrF : WlpExt r F := (leafRun_wext ops cT r d).trans hext
  have c₀ : WLPCovIn Cat K F (r, r.bigonForm d) :=
    ⟨hrF, fun e he => PlusCatalogue.nodeCovered_ext Cat (progExt_of_extends Cat hCat hS.backward ⟨hrF.1, hrF.2⟩)
      K hK e (hS.exprsBelow e he) (hcov e he), (banks_find hS _ _).1, (banks_find hS _ _).2⟩
  have hAr : WlpExt r (r.leafAligned ops d).1 := wlpRotStep_ext ops _ _ _
  have hAE : WlpExt (r.leafAligned ops d).1
      (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 := emitStep_wext ops _ _ _ _
  have hER : WlpExt (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1
      (r.leafRun ops cT d).1 := wlpRotStep_ext ops _ _ _
  have cA : WLPCovIn Cat K F (r.leafAligned ops d) := by
    refine WLPCovIn.rot ops hrc hon c₀ _ ?_ (hAE.trans (hER.trans hext))
    intro x hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    exact node_lt_of_bigonPre hS d hit
  have cE := WLPCovIn.emit ops hFC cT (r.hubSide d) hbel cA (hER.trans hext)
  unfold Record.leafRun at hext ⊢
  refine WLPCovIn.rot ops hrc hon cE _ ?_ hext
  intro x hx
  unfold Record.emitMoved at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases hm : (r.leafAligned ops d).2.sideWire (r.hubSide d) with _ | m
    · rw [hm] at hx; simp at hx
    · rw [hm] at hx
      have hlt := leafAligned_lt_emit ops cT r d hm
      cases hsd : r.hubSide d
      · rw [hsd] at hx; simp at hx
      · rw [hsd] at hx hlt
        simp only [Bool.true_and, Option.isSome_some, ite_true, List.mem_singleton] at hx
        subst hx
        exact hlt
  · exact lt_of_lt_of_le (node_lt_of_leafU hS d x hx) ((hAr.trans hAE).length_le)

/-- **The content of the face beyond keeps the steps covered.** -/
theorem wlpContent_covIn (hrc : Cat.RotCovered K ops) (hFC : Cat.FormsCovered K ops) (hCat : Cat.FlatRename)
    (hK : K.DetachedLocal) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    (hon : ∀ p < F.program.length, MagicBlocks.OnWord letters (F.program.word p))
    (hbel : ∀ e ∈ F.exprs, e.NodesBelow F.program.length) {r : Record} (d : ℕ) (hS : StageInv K letters r)
    (hcov : Record.Covered Cat K r) (U : Option (ℕ × ℕ × Bool)) (new : List RItem)
    (hnew : ∀ it ∈ new, it.node < (r.leafRun ops cT d).1.program.length)
    (hext : WlpExt (wlpContent ops (leafEmission ops cT dT) r d U new).1 F) :
    WLPCovIn Cat K F (wlpContent ops (leafEmission ops cT dT) r d U new) := by
  obtain ⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩ := leafRun_wext ops cT r d
  have hp₀ : (wlpEmitStart ops cT dT r d).program = (r.leafRun ops cT d).1.program := by
    show r.program ++ ((r.leafRun ops cT d).1.program.drop r.program.length) = _
    rw [hmp, List.drop_left]
  have he₀ : (wlpEmitStart ops cT dT r d).exprs = (r.leafRun ops cT d).1.exprs := by
    show r.exprs ++ ((r.leafRun ops cT d).1.exprs.drop r.exprs.length) = _
    rw [hme, List.drop_left]
  have hL₀ : WlpExt (r.leafRun ops cT d).1 (wlpEmitStart ops cT dT r d) :=
    ⟨⟨[], by rw [hp₀, List.append_nil]⟩, ⟨[], by rw [he₀, List.append_nil]⟩⟩
  have hrL : r.program.length ≤ (r.leafRun ops cT d).1.program.length := by
    rw [hmp, List.length_append]; omega
  unfold wlpContent at hext ⊢
  dsimp only at hext ⊢
  have h₀F := (wlpRotStep_ext ops _ _ _).trans ((wlpJuxtStep_ext ops _ _ _).trans
    ((wlpCloseStep_ext _ _ _ _).trans ((wlpRotStep_ext ops _ _ _).trans hext)))
  have cL := leafRun_covIn ops hrc hFC hCat hK cT hon hbel d hS hcov (hL₀.trans h₀F)
  have c₀ : WLPCovIn Cat K F ((wlpEmitStart ops cT dT r d),
      (r.forms.find? fun h => decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2)).getD
        ⟨(r.faceWith (r.graph.leafKi d)).2.2, none, none, 0⟩) :=
    ⟨h₀F, fun e he => cL.cov e (he₀ ▸ he), (banks_find hS _ _).1, (banks_find hS _ _).2⟩
  refine WLPCovIn.rot ops hrc hon ?_ _ ?_ hext
  · refine WLPCovIn.close hbel ?_ _ _ ((wlpRotStep_ext ops _ _ _).trans hext)
    refine WLPCovIn.juxt ops hFC ?_ cL.right cL.left
      ((wlpCloseStep_ext _ _ _ _).trans ((wlpRotStep_ext ops _ _ _).trans hext))
    refine WLPCovIn.rot ops hrc hon c₀ _ ?_ ((wlpJuxtStep_ext ops _ _ _).trans
      ((wlpCloseStep_ext _ _ _ _).trans ((wlpRotStep_ext ops _ _ _).trans hext)))
    intro x hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    show it.node < (wlpEmitStart ops cT dT r d).program.length
    rw [hp₀]
    exact lt_of_lt_of_le (node_lt_of_wlpPre hS d hit) hrL
  · intro x hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    show it.node < _
    refine lt_of_lt_of_le ?_ (((wlpRotStep_ext ops _ _ _).trans ((wlpJuxtStep_ext ops _ _ _).trans
      (wlpCloseStep_ext _ _ _ _))).length_le)
    show it.node < (wlpEmitStart ops cT dT r d).program.length
    rw [hp₀]
    rcases List.mem_append.mp hit with hit | hit
    · exact hnew it hit
    · exact lt_of_lt_of_le (node_lt_of_wlpSuf hS d U hit) hrL

/-- **The move for one term at an unshaded doubled leaf keeps the record covered** (Lemma 14.11, proof of
Lemma 14.23), with the emission of the kit. -/
theorem wlpStep_covered (hrc : Cat.RotCovered K ops) (hFC : Cat.FormsCovered K ops) (hCat : Cat.FlatRename)
    (hK : K.DetachedLocal) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) {r₁ r' : Record} {i : ℕ}
    (hS : StageInv K letters r₁) (hstep : (wlpStep ops (leafEmission ops cT dT) r₁ i).map (wlpDead r₁ i) = some r')
    (hS' : StageInv K letters r') (hcov : Record.Covered Cat K r₁) : Record.Covered Cat K r' := by
  obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp hstep
  unfold wlpStep at hR
  rcases hs : hubSplit (r₁.vertexTreeAt (r₁.graph.leafR₂ i)) with _ | ⟨U, cz, th⟩
  · simp [hs] at hR
  simp only [hs, Option.some.injEq] at hR
  subst hR
  intro e he
  refine (wlpContent_covIn ops hrc hFC hCat hK cT dT hS'.programOn hS'.exprsBelow i hS hcov U _ ?_
    ⟨⟨[], (List.append_nil _).symm⟩, ⟨[], (List.append_nil _).symm⟩⟩).cov e he
  intro it hit
  rcases List.mem_append.mp hit with hit | hit
  · exact lt_of_lt_of_le (node_lt_of_leafInterval hS i hit) (leafRun_wext ops cT r₁ i).length_le
  · rcases hro : (leafEmission ops cT dT).readout r₁ i with _ | ⟨k, p⟩
    · rw [hro] at hit; simp [readoutItems] at hit
    · rw [hro] at hit
      simp only [Option.map_some, readoutItems, List.mem_singleton] at hit
      subst hit
      show p < _
      simp only [leafEmission, Option.map_eq_some_iff] at hro
      obtain ⟨m, hm, hkp⟩ := hro
      simp only [Prod.mk.injEq] at hkp
      rw [← hkp.2]
      exact leafAligned_lt_leafRun ops cT r₁ i hm

end Move

end SymPlGH.Paper.Section14Record
