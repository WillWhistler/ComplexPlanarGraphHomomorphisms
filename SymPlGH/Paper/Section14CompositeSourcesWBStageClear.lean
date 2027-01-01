module

public import SymPlGH.Paper.Section14CompositeSourcesMoveWB
public import SymPlGH.Paper.Section14RecordRotSidesStageWBClear

/-!
# The sources at the clearing of the unshaded bigon (Theorem 14.10, `Clearing`; Section 14.10, Lemma 14.43)

Every step of the clearing (`Record.wbClearRec`) extends the record and writes no critical node
(`Record.CGrow`): the clearing of a vertex places cups (the program of the bare trees grows,
`RTree.bare_programGrow`), a pass writes chains of cups, the listing of a face from another dart rotates its content
and sets the form of the rotated content aside, and the crossing on the stem read by the passage writes the dual of
its node (`wbClearRec_cGrow`). The stored forms of a record with the invariants between the stages and sound forms
have their sources in every record that extends it (`formW_of_stageInv`); so a step that writes no critical node and
gives such a record grows it (`sGrow_of_cGrow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

/-! ## Steps that write no critical node -/

/-- **A step extends a record and writes no critical node.** -/
def Record.CGrow (s s' : Record) : Prop :=
  (∃ more, s'.program = s.program ++ more) ∧ ∃ new, s'.exprs = s.exprs ++ new ∧ ∀ e ∈ new, ¬ ENode.Critical e

theorem Record.CGrow.refl (s : Record) : Record.CGrow s s := ⟨⟨[], by simp⟩, [], by simp, by simp⟩

theorem Record.CGrow.trans {s s' s'' : Record} (h : Record.CGrow s s') (h' : Record.CGrow s' s'') :
    Record.CGrow s s'' := by
  obtain ⟨⟨m, hm⟩, n, hn, hc⟩ := h
  obtain ⟨⟨m', hm'⟩, n', hn', hc'⟩ := h'
  refine ⟨⟨m ++ m', by rw [hm', hm, List.append_assoc]⟩, n ++ n', by rw [hn', hn, List.append_assoc], fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact hc e he
  · exact hc' e he

theorem Record.CGrow.of_eq {s s' : Record} (hp : s'.program = s.program) (he : s'.exprs = s.exprs) :
    Record.CGrow s s' :=
  ⟨⟨[], by simp [hp]⟩, [], by simp [he], by simp⟩

theorem Record.CGrow.plain {s s' : Record} {more : WordProgram} (hp : s'.program = s.program ++ more)
    {new : List ENode} (he : s'.exprs = s.exprs ++ new) (hc : ∀ e ∈ new, ¬ ENode.Critical e) : Record.CGrow s s' :=
  ⟨⟨more, hp⟩, new, he, hc⟩

theorem Record.CGrow.ext {s s' : Record} (h : Record.CGrow s s') : s.Extends s' := by
  obtain ⟨hp, n, hn, -⟩ := h
  exact ⟨hp, n, hn⟩

/-! ## The clearing of a vertex -/

theorem pushNode_programGrow (ws : WordProgram) (acc : Option ℕ) (p : ℕ) (inv : Bool) :
    ∃ more, (pushNode ws acc p inv).2 = ws ++ more := by
  rcases acc with _ | P <;> cases inv
  · exact ⟨[], by simp [pushNode]⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

mutual
/-- **The program of the bare chains of a tree extends the program.** -/
theorem RTree.bare_programGrow : ∀ (t : RTree) (acc : Option ℕ) (s : BState), ∃ more, (t.bare acc s).2.1 = s.1 ++ more
  | .equality .nil, none, s => ⟨[], by simp [RTree.bare]⟩
  | .equality .nil, some P, s => ⟨[], by simp [RTree.bare]⟩
  | .equality (.cons t rest), acc, s => by
    rw [RTree.bare_equality_cons]; exact RForest.bare_programGrow (.cons t rest) acc s
  | .crossing _ p inv c, acc, s => by
    rw [RTree.bare_crossing]
    obtain ⟨m₁, h₁⟩ := pushNode_programGrow s.1 acc p inv
    obtain ⟨m₂, h₂⟩ := RTree.bare_programGrow c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2)
    exact ⟨m₁ ++ m₂, by rw [h₂]; show (pushNode s.1 acc p inv).2 ++ m₂ = _; rw [h₁, List.append_assoc]⟩
  | .readout _ _ _ _, none, s => ⟨[], by simp [RTree.bare]⟩
  | .readout _ k z _, some P, s => ⟨absorbNodes s.1 P z false, rfl⟩
  | .corner _, none, s => ⟨[], by simp [RTree.bare]⟩
  | .corner _, some P, s => ⟨[], by simp [RTree.bare]⟩

theorem RForest.bare_programGrow : ∀ (cs : RForest) (acc : Option ℕ) (s : BState),
    ∃ more, (cs.bare acc s).2.1 = s.1 ++ more
  | .nil, _, s => ⟨[], by simp [RForest.bare]⟩
  | .cons t rest, acc, s => by
    rw [RForest.bare_cons]
    obtain ⟨m₁, h₁⟩ := RTree.bare_programGrow t acc s
    obtain ⟨m₂, h₂⟩ := RForest.bare_programGrow rest acc (t.bare acc s).2
    exact ⟨m₁ ++ m₂, by rw [h₂, h₁, List.append_assoc]⟩
end

theorem placeCups_noCrit : ∀ (cups : List (ℕ × ℕ)) (s : CupState),
    ∃ more, (placeCups s cups).1 = s.1 ++ more ∧ ∀ e ∈ more, ¬ ENode.Critical e
  | [], s => ⟨[], by simp [placeCups], by simp⟩
  | c :: cups, s => by
    have h₁ : ∃ m, (placeOneCup s c).1 = s.1 ++ m ∧ ∀ e ∈ m, ¬ ENode.Critical e := by
      unfold placeOneCup
      split
      · refine ⟨_, rfl, ?_⟩
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp [ENode.Critical]
      · refine ⟨_, rfl, ?_⟩
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; simp [ENode.Critical]
    obtain ⟨m, hm, hmd⟩ := h₁
    obtain ⟨m', hm', hmd'⟩ := placeCups_noCrit cups (placeOneCup s c)
    refine ⟨m ++ m', ?_, ?_⟩
    · show (placeCups (placeOneCup s c) cups).1 = _
      rw [hm', hm, List.append_assoc]
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hmd e he
      · exact hmd' e he

theorem clearFaces_noCrit (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (s : List ENode × List BVForm),
      ∃ more, (clearFaces r ws x secs fs s).2.1 = s.1 ++ more ∧ ∀ e ∈ more, ¬ ENode.Critical e
  | [], s => ⟨[], by simp [clearFaces], by simp⟩
  | f :: fs, s => by
    obtain ⟨m, hm, hmd⟩ := placeCups_noCrit (clearFaceCups r ws x secs f) (s.1, s.2, f.2.2)
    obtain ⟨m', hm', hmd'⟩ := clearFaces_noCrit r ws x secs fs
      ((placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).1,
        (placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).2.1)
    refine ⟨m ++ m', ?_, ?_⟩
    · show (clearFaces r ws x secs fs _).2.1 = _
      rw [hm']
      simp only at hm
      rw [hm, List.append_assoc]
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hmd e he
      · exact hmd' e he

/-- **The clearing of a vertex writes no critical node.** -/
theorem clearVertex_cGrow (r : Record) (x : ℕ) : Record.CGrow r (r.clearVertex x) := by
  cases hd : r.clearData x with
  | none =>
    have e : r.clearVertex x = r := by unfold Record.clearVertex; rw [hd]
    rw [e]; exact Record.CGrow.refl r
  | some v =>
    obtain ⟨ρ, ch, gp, ws⟩ := v
    obtain ⟨hi, hρ, hch, hws⟩ := Record.clearData_some hd
    have hp : (r.clearVertex x).program = ws := by unfold Record.clearVertex; rw [hd]
    have hx : (r.clearVertex x).exprs =
        (clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)).2.1 := by
      unfold Record.clearVertex; rw [hd]
    obtain ⟨m, hmx, hmc⟩ := clearFaces_noCrit r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)
    refine ⟨?_, m, by rw [hx, hmx], hmc⟩
    rw [hp, hws]
    exact RTree.bare_programGrow _ _ _

/-! ## The passes and the listings -/

/-- **A pass writes no critical node**: it writes chains of cups. -/
theorem passRec_cGrow (r : Record) (k : ℕ) : Record.CGrow r (r.passRec k) := by
  unfold Record.passRec
  dsimp only
  split
  · exact Record.CGrow.refl r
  · obtain ⟨m₁, h₁⟩ := writePieces_grow r.program (intervalPieces (r.stretchOf (r.graph.L k)))
    obtain ⟨m₂, h₂⟩ := Record.passCrossing_grow (writePieces r.program (intervalPieces (r.stretchOf (r.graph.L k)))).1
      (writePieces r.program (intervalPieces (r.stretchOf (r.graph.L k)))).2 r.keyBound
      ((r.vertexTrees.map fun v => v.2.cornerCrossing (r.graph.cornerNames.getD k 0)).findSome? id)
    refine Record.CGrow.plain (more := m₁ ++ m₂) (by rw [h₂, h₁, List.append_assoc]) (List.append_assoc _ _ _) ?_
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact cupChain_not_critical _ _ _ _ _ e he
    · exact cupChain_not_critical _ _ _ _ _ e he

theorem pushWords_cGrow (s : Record) (more : WordProgram) : Record.CGrow s (s.pushWords more) :=
  Record.CGrow.plain rfl (new := []) (by simp [Record.pushWords]) (by simp)

theorem relistPlain_cGrow (r : Record) (fi j : ℕ) : Record.CGrow r (r.relistPlain fi j) :=
  Record.CGrow.plain (more := []) (by simp [Record.relistPlain]) (new := [r.relistNode fi j]) rfl
    (by simp [Record.relistNode, ENode.Critical])

theorem relistKeep_cGrow (r : Record) (fi j : ℕ) : Record.CGrow r (r.relistKeep fi j) := Record.CGrow.of_eq rfl rfl

section Ops

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The rotated content set aside with its form writes no critical node.** -/
theorem wrapFix_cGrow (s : Record) (fm : BVForm) (n p : ℕ) : Record.CGrow s (s.wrapFix ops fm n p) :=
  Record.CGrow.plain (more := []) (by simp [Record.wrapFix]) (new := wrapNodes ops s fm p) rfl
    (fun e he => rotateNodes_not_critical ops s fm p _ e (List.mem_of_mem_take he))

theorem wrapPassRec_cGrow (r : Record) (k fi : ℕ) : Record.CGrow r (r.wrapPassRec k fi ops) := by
  unfold Record.wrapPassRec
  have g₁ : Record.CGrow r (r.wrapMid k fi) := (relistPlain_cGrow r fi (r.wrapJ fi)).trans (passRec_cGrow _ k)
  exact (g₁.trans (pushWords_cGrow _ _)).trans (wrapFix_cGrow ops _ _ _ _)

theorem passAuto_cGrow (r : Record) (k i : ℕ) : Record.CGrow r (r.passAuto ops k i) := by
  unfold Record.passAuto
  split
  · exact passRec_cGrow r k
  · exact wrapPassRec_cGrow ops r k _

theorem relistAuto_cGrow (r : Record) (fi j : ℕ) : Record.CGrow r (r.relistAuto ops fi j) := by
  unfold Record.relistAuto
  split
  · exact relistKeep_cGrow r fi j
  · unfold Record.relistFix
    exact ((relistPlain_cGrow r fi j).trans (pushWords_cGrow _ _)).trans (wrapFix_cGrow ops _ _ _ _)

theorem wbPassFirst_cGrow (s : Record) (k i : ℕ) : Record.CGrow s (s.wbPassFirst ops k i) := by
  unfold Record.wbPassFirst
  split
  · exact Record.CGrow.refl s
  · exact passAuto_cGrow ops s k i

theorem wbPassLast_cGrow (s : Record) (k i : ℕ) : Record.CGrow s (s.wbPassLast ops k i) := by
  unfold Record.wbPassLast
  split
  · split
    · exact Record.CGrow.refl s
    · exact relistAuto_cGrow ops s _ _
  · exact passAuto_cGrow ops s k i

theorem flipStem_cGrow (r : Record) (j : ℕ) : Record.CGrow r (r.flipStem j) := by
  unfold Record.flipStem
  split
  · next x _ =>
    exact (Record.CGrow.plain (s' := ({ r with program := r.program ++ [.dual x.2] } : Record)) rfl (new := [])
      (by simp) (by simp)).trans (Record.CGrow.of_eq rfl rfl)
  · exact Record.CGrow.refl r

/-- **The clearing of the unshaded bigon writes no critical node.** -/
theorem wbClearRec_cGrow (r : Record) (i : ℕ) : Record.CGrow r (Record.wbClearRec ops r i) := by
  unfold Record.wbClearRec
  exact ((((clearVertex_cGrow r i).trans (clearVertex_cGrow _ _)).trans (wbPassFirst_cGrow ops _ _ _)).trans
    (wbPassLast_cGrow ops _ _ _)).trans (flipStem_cGrow _ _)

end Ops

/-! ## Sources from the invariants between the stages -/

section Stage

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The stored forms of a record with the invariants between the stages and sound forms have their sources**, read
in every record that extends it. -/
theorem formW_of_stageInv (hK : K.DetachedLocal) (hbase : ∀ b, (K.base b).tgt = [K.wire b]) {r : Record}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) {R : Record} (h : r.Extends R) {fm : BVForm}
    (hfm : fm ∈ r.forms) : FormW K R fm := by
  obtain ⟨hn, hm, hsrc, -, -⟩ := hF.1 fm hfm
  obtain ⟨more, hmore⟩ := h.program
  refine ⟨fun S T hL => ?_, fun S T hL => ?_⟩
  · rw [exprLegs_extend hK h hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ hm] at hL
    obtain ⟨src, tgt, he, hs, -, hon⟩ := hS.typed _ hm
    rw [hL] at he; cases he
    have e : itemsWord R.program S = (fm.right.toList ++ fm.left.toList).map K.wire := by
      rw [hmore, itemsWord_append_prog _ _ _ fun it hit => hon it (List.mem_append_left _ hit), hs, hsrc,
        baseOf_tgt_wires hbase]
    refine wireSrc_of_word e ?_
    cases fm.right <;> cases fm.left <;> simp
  · rw [exprLegs_extend hK h hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ hn] at hL
    obtain ⟨src, tgt, he, he'⟩ := hS.formItems fm hfm
    rw [hL] at he; cases he
    exact wireSrc_nil K _ 0

/-- **A step that writes no critical node and gives a record with the invariants between the stages and sound forms
grows the record.** -/
theorem sGrow_of_cGrow (hK : K.DetachedLocal) (hbase : ∀ b, (K.base b).tgt = [K.wire b]) {s s' : Record}
    (h : Record.CGrow s s') (hS : StageInv K letters s') (hF : s'.FormsSound K Kt) : Record.SGrow K s s' := by
  obtain ⟨⟨more, hm⟩, new, hn, hc⟩ := h
  exact ⟨⟨⟨more, hm⟩, ⟨new, hn⟩⟩, fun Rf hR _ _ =>
    ⟨fun fm hfm => formW_of_stageInv hK hbase hS hF hR hfm, critOK_of_none hn hR hc⟩⟩

end Stage

end SymPlGH.Paper.Section14Composite
