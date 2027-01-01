module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafFormJuxt
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeAt
public import SymPlGH.Paper.Section14RecordPlusRunsFormCodesBox

/-!
# The forms of the pipeline of the shaded doubled leaf with their codes (Lemma 14.22, Lemma 14.23, Lemma 14.40)

On the expansions of a later record `R` the form of the pipeline keeps, besides the runs of its map against its node
(`Record.FormAtX`), the items of its node nodes of the program (`Record.TgtNodesAt`) and the codes of the markers of
its map distinct, naming nodes in a range `[lo, hi)` (`Record.FormInvAt`). The steps of the pipeline keep this
(`FormStepI`): the rotations by the letters of an item (through `Record.RotRunsAt`), the closings, the cups and the
regrouping of the box. The box of a closed tree writes a new form whose codes name its detached node
(`formStartI_slBoxOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable (Cat K) in
/-- **The invariant of the form of the pipeline at `R`** (see the head of the file). -/
def Record.FormInvAt (R : Record) (fm : BVForm) (lo hi : ℕ) : Prop :=
  Record.FormAtX Cat K R fm.map fm.node ∧ Record.TgtNodesAt K R fm.node ∧
    (codesAt (Record.nodeTagged Cat K R fm.map) 0).Nodup ∧
    ∀ x ∈ codesAt (Record.nodeTagged Cat K R fm.map) 0, lo ≤ (legOfCode x).1 ∧ (legOfCode x).1 < hi

theorem Record.FormInvAt.mono {R : Record} {fm : BVForm} {lo hi lo' hi' : ℕ}
    (h : Record.FormInvAt Cat K R fm lo hi) (h₁ : lo' ≤ lo) (h₂ : hi ≤ hi') : Record.FormInvAt Cat K R fm lo' hi' :=
  ⟨h.1, h.2.1, h.2.2.1, fun x hx => by have := h.2.2.2 x hx; omega⟩

variable (Cat K) in
/-- **The records at which the pipeline is read**: their nodes have their expansions, and the rotation maps carry the
runs of the forms. -/
structure Record.PipeOK (R : Record) : Prop extends Record.ExpOKP Cat K R where
  rot : Record.RotRunsAt Cat K R

variable (Cat K) in
/-- **A step of the pipeline on the invariant of the form**. -/
structure FormStepI (rf rf' : Record × BVForm) : Prop where
  ext : rf.1.Extends rf'.1
  runs : ∀ R : Record, rf'.1.Extends R → Record.PipeOK Cat K R →
    Record.NoShOcc Cat K R (Record.nodeTagged Cat K R rf'.2.node) →
      Record.NoShOcc Cat K R (Record.nodeTagged Cat K R rf.2.node) ∧
        ∀ lo hi, Record.FormInvAt Cat K R rf.2 lo hi → Record.FormInvAt Cat K R rf'.2 lo hi

variable (Cat K) in
/-- **A pipeline that writes a new form**, with the codes of its map in `[lo, hi)`. -/
def FormStartI (rf : Record × BVForm) (lo hi : ℕ) : Prop :=
  ∀ R : Record, rf.1.Extends R → Record.PipeOK Cat K R →
    Record.NoShOcc Cat K R (Record.nodeTagged Cat K R rf.2.node) → Record.FormInvAt Cat K R rf.2 lo hi

/-- A target of nodes of the program, at a well-typed record. -/
theorem tgtNodesAt_of {R : Record} (hT : R.WellTyped K) {c : ℕ} {s t : List Item}
    (hl : R.exprLegs K c = some (s, t)) (ht : ∀ it ∈ t, ∃ i b, it = Item.node i b) : Record.TgtNodesAt K R c := by
  intro s' t' h it hit
  rw [hl] at h; cases h
  have hc : c < R.exprs.length := lt_of_exprLegs_some hl
  obtain ⟨s'', t'', hl', -, -, hin⟩ := hT c hc
  rw [hl] at hl'; cases hl'
  obtain ⟨i, b, rfl⟩ := ht it hit
  have := hin _ (List.mem_append_right _ hit)
  simp only [Item.InProgram] at this
  simp [itemIsNode, this]

namespace FormStepI

theorem refl (rf : Record × BVForm) : FormStepI Cat K rf rf :=
  ⟨⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩, fun _ _ _ h => ⟨h, fun _ _ x => x⟩⟩

theorem trans {rf rf' rf'' : Record × BVForm} (h₁ : FormStepI Cat K rf rf') (h₂ : FormStepI Cat K rf' rf'') :
    FormStepI Cat K rf rf'' := by
  refine ⟨slExt_trans h₁.ext h₂.ext, fun R hR hE hsh => ?_⟩
  obtain ⟨hsh', h₂'⟩ := h₂.runs R hR hE hsh
  obtain ⟨hsh'', h₁'⟩ := h₁.runs R (slExt_trans h₂.ext hR) hE hsh'
  exact ⟨hsh'', fun lo hi h => h₂' lo hi (h₁' lo hi h)⟩

theorem grow {rf : Record × BVForm} {r' : Record} (h : rf.1.Extends r') : FormStepI Cat K rf (r', rf.2) :=
  ⟨h, fun _ _ _ hsh => ⟨hsh, fun _ _ x => x⟩⟩

theorem near (p : ℕ) (inv : Bool) (rf : Record × BVForm) :
    FormStepI Cat K rf ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2) := by
  obtain ⟨more, hm⟩ := slNearNode_grow rf.1.program p inv
  exact grow ⟨⟨more, hm⟩, ⟨[], by simp⟩⟩

theorem closeStep (i p : ℕ) {rf : Record × BVForm} (hb : FormBelow rf) :
    FormStepI Cat K rf (Section14Record.closeStep i p rf) := by
  have e0 : (Section14Record.closeStep i p rf).1.exprs[rf.1.exprs.length]? = some (.close rf.2.map i p) :=
    pushExprs_getElem? rf.1 [.close rf.2.map i p, .close rf.2.node i p] 0 _ rfl
  have e1 : (Section14Record.closeStep i p rf).1.exprs[rf.1.exprs.length + 1]? = some (.close rf.2.node i p) :=
    pushExprs_getElem? rf.1 [.close rf.2.map i p, .close rf.2.node i p] 1 _ rfl
  refine ⟨pushExprs_extends_sl rf.1 _, fun R hR hE hsh => ?_⟩
  have en : (Section14Record.closeStep i p rf).2.node = rf.1.exprs.length + 1 := rfl
  have em : (Section14Record.closeStep i p rf).2.map = rf.1.exprs.length := rfl
  rw [en] at hsh
  have h0 := hR.getElem?_mg e0
  have h1 := hR.getElem?_mg e1
  refine ⟨Record.noShOcc_of_close hE.toExpOK h1 (by have := hb.2; omega) hsh, fun lo hi H => ?_⟩
  obtain ⟨X, hT, hnd, hcd⟩ := H
  obtain ⟨X', hc, hT', -⟩ := Record.formAtX_closeNodes hE.toExpOK h0 h1 (by have := hb.1; omega)
    (by have := hb.2; omega) X hT hsh
  refine ⟨X', hT', ?_, ?_⟩
  · show (codesAt (Record.nodeTagged Cat K R rf.1.exprs.length) 0).Nodup; rw [hc]; exact hnd
  · show ∀ x ∈ codesAt (Record.nodeTagged Cat K R rf.1.exprs.length) 0, _; rw [hc]; exact hcd

/-- The items of a target of nodes of the program are nodes. -/
theorem TgtNodesAt.nodes {R : Record} {c : ℕ} (h : Record.TgtNodesAt K R c) {s t : List Item}
    (hl : R.exprLegs K c = some (s, t)) : ∀ it ∈ t, ∃ i b, it = Item.node i b := by
  intro it hit
  have := h s t hl it hit
  cases it with
  | node i b => exact ⟨i, b, rfl⟩
  | wire a => simp [itemIsNode] at this

theorem cupAtStep (k p : ℕ) {rf : Record × BVForm} (hb : FormBelow rf) :
    FormStepI Cat K rf (Section14Record.cupAtStep k p rf) := by
  have X₀ := FormStepX.cupAtStep (Cat := Cat) (K := K) k p hb.1 hb.2
  have e0 : (Section14Record.cupAtStep k p rf).1.exprs[rf.1.exprs.length]? = some (.placeCup p rf.2.map k) :=
    pushExprs_getElem? rf.1 (cupNodes rf.2 k p) 0 _ rfl
  have e1 : (Section14Record.cupAtStep k p rf).1.exprs[rf.1.exprs.length + 1]? = some (.placeCup p rf.2.node k) :=
    pushExprs_getElem? rf.1 (cupNodes rf.2 k p) 1 _ rfl
  refine ⟨X₀.ext, fun R hR hE hsh => ?_⟩
  obtain ⟨hsh', hX⟩ := X₀.runs R hR hE.toExpOKP hsh
  refine ⟨hsh', fun lo hi H => ?_⟩
  obtain ⟨X, hT, hnd, hcd⟩ := H
  have X' := hX X
  have h0 := hR.getElem?_mg e0
  have h1 := hR.getElem?_mg e1
  obtain ⟨⟨sa, ta, hlm, hlc⟩, -⟩ := id X
  obtain ⟨c₁, c₂, hs, hl'⟩ := exprLegs_placeCup_of hE.typed h1 (by have := hb.2; omega) hlc
  have hcodes : codesAt (Record.nodeTagged Cat K R rf.1.exprs.length) 0 =
      codesAt (Record.nodeTagged Cat K R rf.2.map) 0 := by
    rw [nodeTagged_placeCup hE.toExpOK h0 (by have := hb.1; omega) hlm hs, codesAt_comp,
      codesAt_nil_of_noTable (cupStepM_leaves_noTable Cat R.program _ _ _), List.append_nil]
  refine ⟨X', tgtNodesAt_of hE.typed hl' fun it hit => ?_, by
    show (codesAt (Record.nodeTagged Cat K R rf.1.exprs.length) 0).Nodup; rw [hcodes]; exact hnd, fun x hx => ?_⟩
  · have e1 := (splitItems_spec' R.program _ ta _ hs).1
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (hit | hit | hit) | hit
    · exact TgtNodesAt.nodes hT hlc it (by rw [e1]; exact List.mem_append_left _ hit)
    · exact ⟨_, _, hit⟩
    · exact ⟨_, _, hit⟩
    · exact TgtNodesAt.nodes hT hlc it (by rw [e1]; exact List.mem_append_right _ hit)
  · change x ∈ codesAt (Record.nodeTagged Cat K R rf.1.exprs.length) 0 at hx
    rw [hcodes] at hx; exact hcd x hx

/-- **The regrouping of a box along a list of entries** keeps the invariant of the form. -/
theorem slRegroup (cs : List (ℕ × Bool)) {rf : Record × BVForm} (h : FormBelow rf) :
    FormStepI Cat K rf (Section14Record.slRegroup cs rf) := by
  obtain ⟨X₀, -⟩ := FormStepX.slRegroup (Cat := Cat) (K := K) cs h
  by_cases hcs : cs = []
  · have e : Section14Record.slRegroup cs rf = rf := by unfold Section14Record.slRegroup; rw [if_pos hcs]
    rw [e]; exact refl _
  refine ⟨X₀.ext, fun R hR hE hsh => ?_⟩
  obtain ⟨hsh', hX⟩ := X₀.runs R hR hE.toExpOKP hsh
  refine ⟨hsh', fun lo hi H => ?_⟩
  obtain ⟨X, hT, hnd, hcd⟩ := H
  have X' := hX X
  set qs := (slRegroupNodes rf.1.program cs).1 with hqs
  have hqne : qs ≠ [] := by
    intro h'; have := slRegroupNodes_fst_length rf.1.program cs; rw [← hqs, h'] at this
    exact hcs (List.length_eq_zero_iff.mp this.symm)
  set r₁ : Record := { rf.1 with program := (slRegroupNodes rf.1.program cs).2 } with hr₁
  set g := r₁.exprs.length with hg
  set n₁ := (slIdents g qs).length with hn₁
  set n₂ := (slIdents (g + n₁) qs).length with hn₂
  set N : List ENode := slIdents g qs ++ slIdents (g + n₁) qs ++ [.mcomp rf.2.map (g + n₁ - 1),
    .mcomp rf.2.node (g + n₁ + n₂ - 1)] with hN
  have e : Section14Record.slRegroup cs rf =
      (r₁.pushExprs N, ⟨g + n₁ + n₂ + 1, rf.2.right, rf.2.left, g + n₁ + n₂⟩) := by
    unfold Section14Record.slRegroup; rw [if_neg hcs]
  have hm : (r₁.pushExprs N).exprs[g + (n₁ + n₂)]? = some (.mcomp rf.2.map (g + n₁ - 1)) := by
    refine pushExprs_getElem? r₁ N _ _ ?_
    rw [hN, List.getElem?_append_right (by simp [← hn₁, ← hn₂])]
    simp [← hn₁, ← hn₂]
  have hc : (r₁.pushExprs N).exprs[g + (n₁ + n₂ + 1)]? = some (.mcomp rf.2.node (g + n₁ + n₂ - 1)) := by
    refine pushExprs_getElem? r₁ N _ _ ?_
    rw [hN, List.getElem?_append_right (by simp [← hn₁, ← hn₂])]
    simp [← hn₁, ← hn₂]
  have hA : ∀ i (e : ENode), (slIdents g qs)[i]? = some e → (r₁.pushExprs N).exprs[g + i]? = some e := by
    intro i e hi
    refine pushExprs_getElem? r₁ N _ _ ?_
    rw [hN, List.getElem?_append_left (by simp [← hn₁]; have := (List.getElem?_eq_some_iff.mp hi).1; omega),
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
    exact hi
  have hB : ∀ i (e : ENode), (slIdents (g + n₁) qs)[i]? = some e → (r₁.pushExprs N).exprs[g + n₁ + i]? = some e := by
    intro i e hi
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    rw [show g + n₁ + i = g + (n₁ + i) by omega]
    refine pushExprs_getElem? r₁ N _ _ ?_
    rw [hN, List.getElem?_append_left (by simp [← hn₁]; omega), List.getElem?_append_right (by omega)]
    have h' : n₁ + i - (slIdents g qs).length = i := by rw [← hn₁]; omega
    rw [h']; exact hi
  rw [e] at hR X' ⊢
  obtain ⟨hl₁, hp₁⟩ := plusAt_slIdents Cat K qs g hqne fun i e hi => hR.getElem?_mg (hA i e hi)
  obtain ⟨hl₂, hp₂⟩ := plusAt_slIdents Cat K qs (g + n₁) hqne fun i e hi => hR.getElem?_mg (hB i e hi)
  rw [← hn₁] at hl₁ hp₁
  rw [← hn₂] at hl₂ hp₂
  have hm' := hR.getElem?_mg hm
  have hc' := hR.getElem?_mg hc
  obtain ⟨⟨sa, ta, hlm, hlc⟩, -⟩ := id X
  have hgl : g = rf.1.exprs.length := rfl
  have hn₁p : 0 < n₁ := by
    obtain ⟨q₀, qs₀, hq₀⟩ := List.exists_cons_of_ne_nil hqne
    rw [hn₁, hq₀]; exact slIdents_length_pos g q₀ qs₀
  obtain ⟨-, hpm⟩ := plusAt_mcomp_sl Cat K hE.typed hm' (by have := h.1; omega) (by omega) (hE.plusAt hlm) hp₁ hlm hl₁
  obtain ⟨hlc', -⟩ := plusAt_mcomp_sl Cat K hE.typed hc' (by have := h.2; omega) (by omega) (hE.plusAt hlc) hp₂ hlc hl₂
  obtain ⟨q₀, qs₀, hq₀⟩ := List.exists_cons_of_ne_nil hqne
  have hcodes : codesAt (Record.nodeTagged Cat K R (g + (n₁ + n₂))) 0 =
      codesAt (Record.nodeTagged Cat K R rf.2.map) 0 := by
    rw [nodeTagged_eq_of_plusAt hpm, codesAt_comp, hq₀, identChainE_eq_idPorts, codesAt_idPorts, List.append_nil]
  refine ⟨X', tgtNodesAt_of (c := g + n₁ + n₂ + 1) hE.typed
    (by rw [show g + n₁ + n₂ + 1 = g + (n₁ + n₂ + 1) by omega]; exact hlc') fun it hit => ?_, ?_, ?_⟩
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit; exact ⟨q, false, rfl⟩
  · show (codesAt (Record.nodeTagged Cat K R (g + n₁ + n₂)) 0).Nodup
    rw [show g + n₁ + n₂ = g + (n₁ + n₂) by omega, hcodes]; exact hnd
  · show ∀ x ∈ codesAt (Record.nodeTagged Cat K R (g + n₁ + n₂)) 0, _
    rw [show g + n₁ + n₂ = g + (n₁ + n₂) by omega, hcodes]; exact hcd

/-- **The closings of a list of items against their duals** keep the invariant of the form. -/
theorem slCloseItems (i₀ : ℕ) : ∀ (l : List (ℕ × Bool)) {rf : Record × BVForm}, FormBelow rf →
    FormStepI Cat K rf (Section14Record.slCloseItems i₀ l rf) ∧ FormBelow (Section14Record.slCloseItems i₀ l rf)
  | [], _, h => ⟨refl _, h⟩
  | x :: xs, rf, h => by
    simp only [Section14Record.slCloseItems]
    have h₀ := near (Cat := Cat) (K := K) x.1 x.2 rf
    have hb : FormBelow ({ rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 }, rf.2) := h
    have h₁ := closeStep (Cat := Cat) (K := K) (i₀ + slLetters rf.1.program xs) (slNearNode rf.1.program x.1 x.2).1 hb
    obtain ⟨h₂, hb₂⟩ := slCloseItems i₀ xs (FormStepX.closeStep_below (i₀ + slLetters rf.1.program xs)
      (slNearNode rf.1.program x.1 x.2).1 hb)
    exact ⟨h₀.trans (h₁.trans h₂), hb₂⟩

/-- **The closings of the removed crossings** keep the invariant of the form. -/
theorem slStubCloses : ∀ (cs : List (ℕ × ℕ × Bool)) (its : List RItem) {rf : Record × BVForm}, FormBelow rf →
    FormStepI Cat K rf ((Section14Record.slStubCloses cs its rf).1, (Section14Record.slStubCloses cs its rf).2.1) ∧
      FormBelow ((Section14Record.slStubCloses cs its rf).1, (Section14Record.slStubCloses cs its rf).2.1)
  | [], _, _, h => ⟨refl _, h⟩
  | (key, p, inv) :: rest, its, rf, h => by
    simp only [Section14Record.slStubCloses]
    have h₀ := near (Cat := Cat) (K := K) p inv rf
    have hb : FormBelow ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2) := h
    set i := slLetters rf.1.program ((its.takeWhile fun it => decide (it.key ≠ key)).map fun it =>
        ({ rf.1 with program := rf.1.program } : Record).slItemFlag it)
    have h₁ := closeStep (Cat := Cat) (K := K) i (slNearNode rf.1.program p inv).1 hb
    obtain ⟨h₂, hb₂⟩ := slStubCloses rest (its.filter fun it => decide (it.key ≠ key))
      (FormStepX.closeStep_below i (slNearNode rf.1.program p inv).1 hb)
    exact ⟨h₀.trans (h₁.trans h₂), hb₂⟩

/-- **The cups of the removed crossings** keep the invariant of the form. -/
theorem slCupChain (ws : WordProgram) : ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) {rf : Record × BVForm}, FormBelow rf →
    FormStepI Cat K rf (Section14Record.slCupChain ws cs rf) ∧ FormBelow (Section14Record.slCupChain ws cs rf)
  | [], _, h => ⟨refl _, h⟩
  | (_, k, p, inv) :: rest, rf, h => by
    simp only [Section14Record.slCupChain]
    have h₀ := near (Cat := Cat) (K := K) p inv rf
    have hb : FormBelow ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2) := h
    have h₁ := cupAtStep (Cat := Cat) (K := K) k (slNearNode rf.1.program p inv).1 hb
    obtain ⟨h₂, hb₂⟩ := slCupChain ws rest (FormStepX.cupAtStep_below k (slNearNode rf.1.program p inv).1 hb)
    exact ⟨h₀.trans (h₁.trans h₂), hb₂⟩

/-- **A rotation by the letters of one item** keeps the invariant of the form, through the rotation maps of `R`. -/
theorem slRotItem {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (x : ℕ × Bool) {rf : Record × BVForm} (hb : FormBelow rf) :
    FormStepI Cat K rf (Section14Record.slRotItem ops x rf) := by
  set q := slNearNode rf.1.program x.1 x.2 with hq
  set r₁ : Record := { rf.1 with program := q.2 } with hr₁
  have e : Section14Record.slRotItem ops x rf =
      (r₁.pushExprs (rotateNodes ops r₁ rf.2 q.1 (r₁.program.word q.1).length), rotateForm ops r₁ rf.2 q.1) := rfl
  have hext : rf.1.Extends (Section14Record.slRotItem ops x rf).1 := by
    obtain ⟨more, hm⟩ := slNearNode_grow rf.1.program x.1 x.2
    rw [e]
    exact slExt_trans (r' := r₁) ⟨⟨more, hm⟩, ⟨[], (List.append_nil _).symm⟩⟩ (pushExprs_extends_sl r₁ _)
  refine ⟨hext, fun R hR hE hsh => ?_⟩
  rw [e] at hR hsh ⊢
  have hx : ∀ i (en : ENode), (rotateNodes ops r₁ rf.2 q.1 (r₁.program.word q.1).length)[i]? = some en →
      R.exprs[r₁.exprs.length + i]? = some en := fun i en hi => hR.getElem?_mg (pushExprs_getElem? r₁ _ i en hi)
  have hsh' : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (r₁.exprs.length + 4)) := hsh
  have h4 : R.exprs[r₁.exprs.length + 4]? = some (.rotate rf.2.node (r₁.program.word q.1).length) := hx 4 _ rfl
  refine ⟨Record.noShOcc_of_rotate hE.toExpOK h4 (by have := hb.2; show rf.2.node < rf.1.exprs.length + 4; omega)
    hsh', fun lo hi H => ?_⟩
  obtain ⟨X, hT, hnd, hcd⟩ := H
  obtain ⟨X', hc, hT', -⟩ := Record.formAtX_rotNodes ops hE.toExpOK hE.rot hx hb.1 hb.2 X hT hsh'
  refine ⟨X', hT', ?_, ?_⟩
  · show (codesAt (Record.nodeTagged Cat K R (r₁.exprs.length + 3)) 0).Nodup; rw [hc]; exact hnd
  · show ∀ x ∈ codesAt (Record.nodeTagged Cat K R (r₁.exprs.length + 3)) 0, _; rw [hc]; exact hcd

theorem slRotItem_below' {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (x : ℕ × Bool) (rf : Record × BVForm) :
    FormBelow (Section14Record.slRotItem ops x rf) := slRotItem_below ops x rf

/-- **The rotations by the letters of a list of items** keep the invariant of the form. -/
theorem slRotItems {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) : ∀ (l : List (ℕ × Bool)) {rf : Record × BVForm}, FormBelow rf →
      FormStepI Cat K rf (Section14Record.slRotItems ops l rf) ∧ FormBelow (Section14Record.slRotItems ops l rf)
  | [], _, h => ⟨refl _, h⟩
  | x :: xs, rf, h => by
    obtain ⟨h₂, hb⟩ := slRotItems ops xs (slRotItem_below ops x rf)
    exact ⟨(slRotItem ops x h).trans h₂, hb⟩

end FormStepI

mutual
theorem RTree.items_nodes : ∀ (t : RTree) (l : List Item), t.items = some l → ∀ it ∈ l, ∃ i b, it = Item.node i b
  | .equality cs, l, h => RForest.items_nodes cs l h
  | .crossing _ p inv c, l, h => by
    simp only [RTree.items, Option.map_eq_some_iff] at h
    obtain ⟨l₀, h₀, rfl⟩ := h
    intro it hit
    split at hit <;>
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with (rfl | hit) | rfl
      · exact ⟨_, _, rfl⟩
      · exact RTree.items_nodes c l₀ h₀ it hit
      · exact ⟨_, _, rfl⟩
  | .readout _ _ p _, l, h => by
    simp only [RTree.items, Option.some.injEq] at h
    subst h
    intro it hit
    simp only [List.mem_singleton] at hit
    exact ⟨_, _, hit⟩
  | .corner _, l, h => by simp [RTree.items] at h

theorem RForest.items_nodes : ∀ (cs : RForest) (l : List Item), cs.items = some l → ∀ it ∈ l, ∃ i b, it = Item.node i b
  | .nil, l, h => by
    simp only [RForest.items, Option.some.injEq] at h
    subst h; intro it hit; cases hit
  | .cons t rest, l, h => by
    simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨l₁, h₁, l₂, h₂, rfl⟩ := h
    intro it hit
    rcases List.mem_append.mp hit with hit | hit
    · exact RTree.items_nodes t l₁ h₁ it hit
    · exact RForest.items_nodes rest l₂ h₂ it hit
end

theorem dualItems_nodes {l : List Item} (h : ∀ it ∈ l, ∃ i b, it = Item.node i b) :
    ∀ it ∈ dualItems l, ∃ i b, it = Item.node i b := by
  intro it hit
  simp only [dualItems, List.mem_map, List.mem_reverse] at hit
  obtain ⟨it₀, h₀, rfl⟩ := hit
  obtain ⟨i, b, rfl⟩ := h it₀ h₀
  exact ⟨i, !b, rfl⟩

/-- **The box of a closed tree with a leg writes a new form** whose map carries the codes of its detached node. -/
theorem formStartI_slBoxStep {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record) :
    FormStartI Cat K (slBoxStep ops scale s t N r) r.exprs.length (r.exprs.length + 2) := by
  set r₁ : Record := { r with program := r.program ++ [.letter (K.wire N).1 (K.wire N).2] } with hr₁
  set n := r.exprs.length with hn
  set L : List ENode := [.fixed (ops.baseTag N) [] [r.program.length], .detached t N, .scalar (scale N) (n + 1),
    .apply (n + 2) n] with hL
  have e : slBoxStep ops scale s t N r =
      (r₁.pushExprs L, ⟨n + 3, if s then some N else none, if s then none else some N, n + 2⟩) := rfl
  rw [e]
  intro R hR hE hsh
  have g : ∀ i (e : ENode), L[i]? = some e → R.exprs[n + i]? = some e := fun i e hi =>
    hR.getElem?_mg (pushExprs_getElem? r₁ L i e hi)
  have e0 : R.exprs[n]? = some (.fixed (ops.baseTag N) [] [r.program.length]) := g 0 _ rfl
  have e1 := g 1 _ rfl
  have e2 := g 2 _ rfl
  have e3 := g 3 _ rfl
  have X := formAtX_box hE.toExpOK e0 e1 e2 e3 hE.pos hsh
  obtain ⟨hj1, hej1⟩ := List.getElem?_eq_some_iff.mp e1
  obtain ⟨s1, t1, hl1, -⟩ := hE.typed (n + 1) hj1
  obtain ⟨hl2, hp2⟩ := plusAt_scalar_sl Cat K e2 (by omega)
  have e2' : Record.nodeTagged Cat K R (n + 2) = Record.nodeTagged Cat K R (n + 1) := by
    unfold Record.nodeTagged; unfold Record.plusAt at hp2; rw [hp2]
  obtain ⟨hcnd, hcn⟩ := codes_detached (Cat := Cat) e1 (hE.plusAt hl1)
  have hl0 : R.exprLegs K n = some ([], [Item.node r.program.length false]) := by
    obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp e0
    rw [exprLegs_eq K R n hj, hej]; rfl
  rw [hl1] at hl2
  obtain ⟨hl3, -⟩ := plusAt_apply_sl Cat K hE.typed e3 (by omega) (by omega) (hE.plusAt hl0)
    (hp2.trans (hE.plusAt hl1)) hl0 hl2
  have ht1 : ∀ it ∈ t1, ∃ i b, it = Item.node i b := by
    have h := hl1
    rw [exprLegs_eq K R _ hj1, hej1] at h
    simp only [ENode.legs, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, he⟩ := h
    simp only [Prod.mk.injEq] at he
    rw [← he.2]
    exact dualItems_nodes (RTree.items_nodes t l hl)
  refine ⟨X, tgtNodesAt_of hE.typed hl3 ht1, ?_, ?_⟩
  · show (codesAt (Record.nodeTagged Cat K R (n + 2)) 0).Nodup; rw [e2']; exact hcnd
  · show ∀ x ∈ codesAt (Record.nodeTagged Cat K R (n + 2)) 0, _
    rw [e2']; intro x hx; rw [hcn x hx]; omega

/-- **The box of a closed tree with no legs writes a new form** with no codes. -/
theorem formStartI_slUnitBox {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (r : Record) (lo hi : ℕ) :
    FormStartI Cat K (slUnitBox ops r) lo hi := by
  set n := r.exprs.length with hn
  set L : List ENode := [.fixed ops.unitTag [] [], .scalar ops.qConst n, .fixed ops.unitTag [] [],
    .scalar ops.qConst (n + 2)] with hL
  have e : slUnitBox ops r = (r.pushExprs L, ⟨n + 3, none, none, n + 1⟩) := rfl
  rw [e]
  intro R hR hE _
  have g : ∀ i (e : ENode), L[i]? = some e → R.exprs[n + i]? = some e := fun i e hi =>
    hR.getElem?_mg (pushExprs_getElem? r L i e hi)
  have e0 : R.exprs[n]? = some (.fixed ops.unitTag [] []) := g 0 _ rfl
  have e1 := g 1 _ rfl
  have e2 := g 2 _ rfl
  have e3 := g 3 _ rfl
  have X := formAtX_unitBox hE.toExpOK e0 e1 e2 e3 hE.pos
  have hl : ∀ {j}, R.exprs[j]? = some (.fixed ops.unitTag [] []) → R.exprLegs K j = some ([], []) := by
    intro j h
    obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp h
    rw [exprLegs_eq K R j hj, hej]; rfl
  obtain ⟨hl1, hp1⟩ := plusAt_scalar_sl Cat K e1 (by omega)
  obtain ⟨hl3, -⟩ := plusAt_scalar_sl Cat K e3 (by omega)
  rw [hl e2] at hl3
  have e1' : Record.nodeTagged Cat K R (n + 1) = Record.nodeTagged Cat K R n := by
    unfold Record.nodeTagged; unfold Record.plusAt at hp1; rw [hp1]
  obtain ⟨k, -, eA⟩ := plusAt_fixed_shape e0 (hE.plusAt (hl e0))
  have hc0 : codesAt (Record.nodeTagged Cat K R (n + 1)) 0 = [] := by
    rw [e1', nodeTagged_eq_of_plusAt (hE.plusAt (hl e0)), eA]
    simp only [PlusCatalogue.wrapOcc, codesAt_comp, codesAt_readsAt_legTag, codesAt_occ]
    rfl
  refine ⟨X, tgtNodesAt_of hE.typed hl3 (fun it hit => by cases hit), ?_, ?_⟩
  · show (codesAt (Record.nodeTagged Cat K R (n + 1)) 0).Nodup; rw [hc0]; exact List.nodup_nil
  · show ∀ x ∈ codesAt (Record.nodeTagged Cat K R (n + 1)) 0, _; rw [hc0]; intro x hx; cases hx

/-- **The box of a closed tree writes a new form** whose codes name nodes after the record before it. -/
theorem formStartI_slBoxOf {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record) :
    FormStartI Cat K (slBoxOf ops scale s t N r) r.exprs.length (r.exprs.length + 2) := by
  unfold slBoxOf
  split
  · exact formStartI_slUnitBox ops r _ _
  · exact formStartI_slBoxStep ops scale s t N r

theorem FormStartI.then {rf rf' : Record × BVForm} {lo hi : ℕ} (h : FormStartI Cat K rf lo hi)
    (s : FormStepI Cat K rf rf') : FormStartI Cat K rf' lo hi := fun R hR hE hsh => by
  obtain ⟨hsh', hs⟩ := s.runs R hR hE hsh
  exact hs lo hi (h R (slExt_trans s.ext hR) hE hsh')

/-! ## The juxtaposition and the retirement -/

variable (Cat K) in
/-- **A step of the pipeline on the invariant of the form, the codes named below the expressions.** -/
structure FormStepJ (rf rf' : Record × BVForm) : Prop where
  ext : rf.1.Extends rf'.1
  runs : ∀ R : Record, rf'.1.Extends R → Record.PipeOK Cat K R →
    Record.NoShOcc Cat K R (Record.nodeTagged Cat K R rf'.2.node) →
      Record.NoShOcc Cat K R (Record.nodeTagged Cat K R rf.2.node) ∧
        ∀ lo, lo ≤ rf.1.exprs.length → Record.FormInvAt Cat K R rf.2 lo rf.1.exprs.length →
          Record.FormInvAt Cat K R rf'.2 lo rf'.1.exprs.length

theorem FormStepI.toJ {rf rf' : Record × BVForm} (h : FormStepI Cat K rf rf') : FormStepJ Cat K rf rf' :=
  ⟨h.ext, fun R hR hE hsh => by
    obtain ⟨hsh', hs⟩ := h.runs R hR hE hsh
    exact ⟨hsh', fun lo _ H => (hs lo _ H).mono le_rfl h.ext.length_le⟩⟩

theorem FormStepJ.trans {rf rf' rf'' : Record × BVForm} (h₁ : FormStepJ Cat K rf rf') (h₂ : FormStepJ Cat K rf' rf'') :
    FormStepJ Cat K rf rf'' := by
  refine ⟨slExt_trans h₁.ext h₂.ext, fun R hR hE hsh => ?_⟩
  obtain ⟨hsh', h₂'⟩ := h₂.runs R hR hE hsh
  obtain ⟨hsh'', h₁'⟩ := h₁.runs R (slExt_trans h₂.ext hR) hE hsh'
  exact ⟨hsh'', fun lo hlo h => h₂' lo (le_trans hlo h₁.ext.length_le) (h₁' lo hlo h)⟩

/-- **The juxtaposition with the box keeps the invariant of the form**: the codes of the content name nodes before
`m`, those of the box nodes from `m` on, and those of the gathering map its node. -/
theorem slJuxtStep_inv (hinj : Cat.LettersApart) (htr : Cat.TransColour)
    (hcolW : ∀ ws : List ℕ, (∀ b ∈ ws, ∃ s, K.bank s (K.wire b)) →
      ∀ a ∈ Cat.flatW (ws.map K.wire), Cat.isColour a = false)
    {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (f₂ : BVForm) {rf : Record × BVForm} (hb : FormBelow rf)
    (hb₂ : FormBelow (rf.1, f₂))
    (hbank : ∀ b ∈ slOptWires rf.2.right rf.2.left ++ slOptWires f₂.right f₂.left, ∃ s, K.bank s (K.wire b))
    (m : ℕ) (hmg : m ≤ rf.1.exprs.length)
    (H₂ : ∀ R : Record, (Section14Record.slJuxtStep ops f₂ rf).1.Extends R → Record.PipeOK Cat K R →
      Record.NoShOcc Cat K R (Record.nodeTagged Cat K R f₂.node) →
        Record.FormInvAt Cat K R f₂ m rf.1.exprs.length) :
    rf.1.Extends (Section14Record.slJuxtStep ops f₂ rf).1 ∧ FormBelow (Section14Record.slJuxtStep ops f₂ rf) ∧
      ∀ R : Record, (Section14Record.slJuxtStep ops f₂ rf).1.Extends R → Record.PipeOK Cat K R →
        Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (Section14Record.slJuxtStep ops f₂ rf).2.node) →
          Record.NoShOcc Cat K R (Record.nodeTagged Cat K R rf.2.node) ∧
            ∀ lo, lo ≤ m → Record.FormInvAt Cat K R rf.2 lo m →
              Record.FormInvAt Cat K R (Section14Record.slJuxtStep ops f₂ rf).2 lo (rf.1.exprs.length + 1) := by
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
  rw [e] at H₂ ⊢
  refine ⟨hext, by show g + 3 < _ ∧ g + 4 < _; rw [hlen]; omega, fun R hR hE hsh => ?_⟩
  have gt : ∀ i (e : ENode), L[i]? = some e → R.exprs[g + i]? = some e := fun i e hi =>
    hR.getElem?_mg (pushExprs_getElem? r₁ L i e hi)
  have e0 : R.exprs[g]? = some (.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left) A B) := gt 0 _ rfl
  have e1 : R.exprs[g + 1]? = some (.mtensor f₁.map f₂.map) := gt 1 _ rfl
  have e2 : R.exprs[g + 2]? = some (.mcomp g (g + 1)) := gt 2 _ rfl
  have e3 : R.exprs[g + 3]? = some (.scalar (ops.gatherConst f₁.right f₁.left f₂.right f₂.left) (g + 2)) :=
    gt 3 _ rfl
  have e4 : R.exprs[g + 4]? = some (.juxt f₁.node f₂.node) := gt 4 _ rfl
  have hsh' : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (g + 4)) := hsh
  obtain ⟨hsh₁, hsh₂⟩ := Record.noShOcc_of_juxt hE.toExpOK e4 (by omega) (by omega) hsh'
  refine ⟨hsh₁, fun lo hlo H₁ => ?_⟩
  obtain ⟨X₂, hT₂, hnd₂, hcd₂⟩ := H₂ R hR hE hsh₂
  obtain ⟨X₁, hT₁, hnd₁, hcd₁⟩ := H₁
  have hcov := hE.cov _ (List.mem_of_getElem? e0)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hcov
  have hwB : legWord R.program B = tgt.map K.wire := by
    obtain ⟨more, hmore⟩ := hR.program
    have hp : (r₁.pushExprs L).program = rf.1.program ++ Record.sbWireNodes K (src ++ tgt) := by
      rw [Record.pushExprs_program]; rfl
    rw [hmore, hp, hB, legWord_slWireNodes_append K (src ++ tgt) rf.1.program more src.length tgt.length
      (by simp)]
    simp
  have hcol : ∀ a ∈ Cat.flatW (legWord R.program B), Cat.isColour a = false := by
    rw [hwB]; exact hcolW tgt hbank
  have Y := Record.formRunsX_gather_at hinj htr hE.toExpOK hE.pos e0 e1 e2 hm₁ hm₂ hk hcol X₁ X₂
  obtain ⟨X', hc, hT'⟩ := Record.formAtX_juxtNodes hE.toExpOK e0 e1 e2 e3 e4 hm₁ hm₂ hn₁ hn₂ hk Y X₁ X₂ hT₁ hT₂
  have hG := legCodesIn_wrapOcc (Cat := Cat) R.program g 0 k (Cat.flatW (legWord R.program A))
    (Cat.flatW (legWord R.program B))
  refine ⟨X', hT', ?_, ?_⟩
  · show (codesAt (Record.nodeTagged Cat K R (g + 3)) 0).Nodup
    rw [hc]
    refine List.nodup_append.mpr ⟨hG.1, List.nodup_append.mpr ⟨hnd₁, hnd₂, fun x hx y hy hxy => ?_⟩,
      fun x hx y hy hxy => ?_⟩
    · subst hxy
      obtain ⟨a1, a2⟩ := hcd₁ x hx
      obtain ⟨b1, b2⟩ := hcd₂ x hy
      omega
    · obtain ⟨jj, o, -, -, rfl⟩ := hG.2 x hx
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨a1, a2⟩ := hcd₁ y hy
        rw [← hxy, legOfCode_legCode] at a2
        simp only at a2
        omega
      · obtain ⟨a1, a2⟩ := hcd₂ y hy
        rw [← hxy, legOfCode_legCode] at a2
        simp only at a2
        omega
  · show ∀ x ∈ codesAt (Record.nodeTagged Cat K R (g + 3)) 0, _
    rw [hc]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨jj, o, -, -, rfl⟩ := hG.2 x hx
      rw [legOfCode_legCode]
      exact ⟨by omega, by omega⟩
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨a1, a2⟩ := hcd₁ x hx; exact ⟨a1, by omega⟩
      · obtain ⟨a1, a2⟩ := hcd₂ x hx; exact ⟨by omega, by omega⟩

end SymPlGH.Paper.Section14Record
