module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveProgramPrefix
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeOcc
public import SymPlGH.Paper.Section14RecordMoveWLPContentSteps
public import SymPlGH.Paper.Section14RecordMoveWLPEmission
public import SymPlGH.Paper.Section14RecordMoveWLPMembers

/-!
# Nodes written after a prefix occur in no expansion of its nodes (Lemma 14.11, proof of Lemma 14.23)

A record `S` whose program refers backwards and whose expressions refer below its program (`WlpGood`), with program
and expressions a prefix of those of a record `T`, expands every one of its nodes on `T` as on `S`, renamed
(`Record.nodeTagged_prefix`). A node of the program of `T` written after that of `S` occurs neither in the expansion
of such a node nor in the ports of its items (`Record.absent_of_prefix`).

The record with the emitted vector of an unshaded doubled leaf (`Record.leafRun`) is such a record: the aligned form,
the emission step and the last rotation keep the program referring backwards and the expressions referring below it
(`Record.leafRun_wlpGood`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem backward_of_prefix_wlpA {ws more : WordProgram} (h : Backward (ws ++ more)) : Backward ws := by
  intro i hi
  have := h i (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left hi] at this

/-! ## The nodes of a prefix -/

/-- **The items of the nodes of a record whose expressions refer below its program lie on the program.** -/
theorem Record.exprLegs_on_wlpGood (hK : K.DetachedLocal) {S : Record} (hg : WlpGood S) :
    ∀ i x, S.exprLegs K i = some x → ItemsOn S.program x := by
  intro i x hx
  by_cases hi : i < S.exprs.length
  · exact (exprLegs_of_prefix K hK (X := { S with program := S.program ++ [] }) (Y := S) (more := []) rfl rfl hg.1
      hg.2 i hi).2 x hx
  · exfalso
    unfold Record.exprLegs at hx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
      rw [legsFrom_eq, length_foldApp]; omega)] at hx
    cases hx

/-- **A node of a prefix expands on the whole record as on the prefix, renamed.** -/
theorem Record.nodeTagged_prefix (hCat : Cat.FlatRename) (hK : K.DetachedLocal) {S T : Record} (hg : WlpGood S)
    (hext : S.Extends T) (hback : T.ExprsBackward) (hcov : Record.Covered Cat K T) {c : ℕ}
    (hc : c < S.exprs.length) :
    Record.nodeTagged Cat K T c = renameP (extRen Cat S T) (Record.nodeTagged Cat K S c) := by
  have hE := progExt_of_extends Cat hCat hg.1 hext
  have hon := Record.exprLegs_on_wlpGood hK hg
  obtain ⟨new, hn⟩ := hext.exprs
  have hbS : ∀ (i : ℕ) (hi : i < S.exprs.length), ∀ c' ∈ (S.exprs[i]).refs, c' < i := by
    intro i hi c' hc'
    have hiT : i < T.exprs.length := by rw [hn, List.length_append]; omega
    have h₁ := hback i hiT
    have e : T.exprs[i] = S.exprs[i] := by simp only [hn, List.getElem_append_left hi]
    rw [e] at h₁
    exact h₁ c' hc'
  have hcS : ∀ e ∈ S.exprs, Cat.NodeCovered S.program K e := fun e he =>
    PlusCatalogue.nodeCovered_prefix Cat hE K hK e (hg.2 e he) (hcov e (by rw [hn]; exact List.mem_append_left _ he))
  have key := PlusCatalogue.plusFrom_ren hE (PlusCatalogue.legTag_legRen Cat hE.flat) K hK (S.exprLegs K)
    (T.exprLegs K) S.exprs new
    (fun j hj => exprLegs_extend hK hext hg.1 hg.2 hon j hj)
    (fun j _ x hx => hon j x hx) hbS hg.2 hcS c hc
  unfold Record.nodeTagged
  rw [hn, key]
  cases (Cat.plusFrom S.program (Cat.legTag S.program) K (S.exprLegs K) 0 [] S.exprs).getD c none with
  | none =>
      simp only [Option.map_none, Option.getD_none, renameP, renamePort, extRen]
      rw [PlusCatalogue.plusRen_emptyAddr _ hE.flat]
  | some x => rfl

/-- A node written after the prefix is no renamed address of it. -/
theorem Record.prefix_newAddr (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) {S T : Record} (hB : Backward S.program)
    (hext : S.Extends T) {q : ℕ} (hq : S.program.length ≤ q) (hq' : q < T.program.length) (a : ℕ) :
    extRen Cat S T a ≠ Cat.flatAddr T.program q := by
  have hE := progExt_of_extends Cat hCat hB hext
  obtain ⟨more, hm⟩ := hext.program
  have hlen : T.program.length = S.program.length + more.length := by rw [hm, List.length_append]
  have hlow : (Cat.flat S.program).length ≤ Cat.flatAddr T.program q := by
    rw [hm]; exact hNew S.program more hB q hq (by omega)
  exact plusRen_ne_new Cat hE.flat hlow (Cat.flatAddr_lt T.program q hq')

/-- **A node written after the prefix occurs neither in the expansion of a node of the prefix nor in the ports of
its items.** -/
theorem Record.absent_of_prefix (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) {S T : Record}
    (hg : WlpGood S) (hext : S.Extends T) (hback : T.ExprsBackward) (hcov : Record.Covered Cat K T) {c : ℕ}
    (hc : c < S.exprs.length) {q : ℕ} (hq : S.program.length ≤ q) (hq' : q < T.program.length) :
    (∀ X, ¬ OccAt (Cat.plusProgram T.program) (Record.nodeTagged Cat K T c) (Cat.flatAddr T.program q) X) ∧
      ∀ x, T.exprLegs K c = some x → ∀ w ∈ Cat.ports T.program (x.1 ++ x.2),
        portOccs (Cat.plusProgram T.program) (Cat.flatAddr T.program q) w = [] := by
  have hE := progExt_of_extends Cat hCat hg.1 hext
  have hren : ProgRename (Cat.plusProgram S.program) (Cat.plusProgram T.program) (extRen Cat S T) :=
    PlusCatalogue.plusProgram_progRename _ hE.flat
  have hnew := Record.prefix_newAddr hCat hNew hg.1 hext hq hq'
  have hon := Record.exprLegs_on_wlpGood hK hg
  refine ⟨?_, ?_⟩
  · rw [Record.nodeTagged_prefix hCat hK hg hext hback hcov hc]
    have hW := wordsKept_of_progRename hren (Record.nodeTagged Cat K S c)
    rintro X ⟨e, he, -, bp, hbp, -, hkd⟩
    rw [leavesFrom_renameP] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    rw [leafPorts_renameP (wordsKept_of_leaf hW he₀)] at hbp
    obtain ⟨bp₀, -, rfl⟩ := List.mem_map.mp hbp
    have h0 : portOccs (Cat.plusProgram T.program) (Cat.flatAddr T.program q)
        (bp₀.1, renamePort (extRen Cat S T) bp₀.2).2 = [] := portOccs_outside hren hnew bp₀.2.1 bp₀.2.2
    rw [h0] at hkd
    exact absurd hkd List.not_mem_nil
  · intro x hx w hw
    have hx' : S.exprLegs K c = some x := by rw [← exprLegs_extend hK hext hg.1 hg.2 hon c hc]; exact hx
    have hin := hon c x hx'
    rw [PlusCatalogue.ports_ren hE _ hin] at hw
    obtain ⟨p₀, -, rfl⟩ := List.mem_map.mp hw
    exact portOccs_outside hren hnew _ _

/-! ## The record with the emitted vector -/

section Emission

variable {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The emission step keeps the program referring backwards and the expressions referring below it**, and writes
the node of its form. -/
theorem emitStep_wlpGood (cT : ℕ → ℕ) (side : Bool) {s : Record} {f : BVForm} (hg : WlpGood s)
    (hB : Backward (emitStep ops cT side s f).1.program) (hn : f.node < s.exprs.length) :
    WlpGood (emitStep ops cT side s f).1 ∧
      (emitStep ops cT side s f).2.node < (emitStep ops cT side s f).1.exprs.length := by
  cases hw : f.sideWire side with
  | none =>
    simp only [emitStep, hw]
    exact ⟨hg, hn⟩
  | some m =>
    simp only [emitStep, hw] at hB ⊢
    rw [Record.pushExprs_program'] at hB
    have hg₁ := wlpGood_progExt hg hB ⟨_, rfl⟩
    refine ⟨wlpGood_pushExprs hg₁ _ fun e he => ?_, ?_⟩
    · show e.NodesBelow (s.program ++ emitWords K s.program.length m (f.sideWire !side)).length
      cases ho : f.sideWire !side with
      | none =>
        rw [ho] at he
        simp only [emitWords, Option.toList_none, List.map_nil, List.append_nil, List.length_append,
          List.length_cons, List.length_nil]
        simp only [emitNodes, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try split) <;> simp only [ENode.NodesBelow] <;> (try simp) <;> (try omega)
      | some a =>
        rw [ho] at he
        simp only [emitWords, Option.toList_some, List.map_cons, List.map_nil, List.length_append,
          List.length_cons, List.length_nil]
        simp only [emitNodes, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try split) <;> simp only [ENode.NodesBelow] <;> (try simp) <;> (try omega)
    · rw [Record.pushExprs_length]
      cases ho : f.sideWire !side with
      | none => simp only [emitForm, emitNodes, List.length_cons, List.length_nil]; omega
      | some a =>
        cases side <;> simp only [emitForm, emitNodes, List.length_cons, List.length_nil, ite_true,
          Bool.false_eq_true, ite_false] <;> omega

theorem emitStep_program_wlpA (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm) {m : ℕ}
    (hw : f.sideWire side = some m) :
    ∃ more, (emitStep ops cT side s f).1.program = s.program ++ more ∧ 2 ≤ more.length := by
  simp only [emitStep, hw]
  refine ⟨_, Record.pushExprs_program' _ _, ?_⟩
  simp only [emitWords, List.length_append, List.length_cons, List.length_nil]
  omega

variable (hK : K.DetachedLocal)
include hK

/-- **The record with the emitted vector keeps the program referring backwards and the expressions referring below
it**, with the nodes of the forms of the emission step and of the emitted vector among its expressions. -/
theorem Record.leafRun_wlpGood (cT : ℕ → ℕ) {r : Record} {d : ℕ} (hg : WlpGood r)
    (hn : (r.bigonForm d).node < r.exprs.length)
    (hl₁ : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, x.1 < r.program.length)
    (hlU : ∀ x ∈ (leafNear (r.leafU d)).map r.wlpItemPair, x.1 < r.program.length)
    (hB : Backward (r.leafRun ops cT d).1.program) :
    WlpGood (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 ∧
      (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).2.node <
        (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1.exprs.length ∧
      WlpGood (r.leafRun ops cT d).1 ∧ (r.leafRun ops cT d).2.node < (r.leafRun ops cT d).1.exprs.length := by
  set A := r.leafAligned ops d with hA
  set E := emitStep ops cT (r.hubSide d) A.1 A.2 with hEdef
  have hExtA : WlpExt r A.1 := wlpRotStep_ext ops r (r.bigonForm d) _
  have hExtE : WlpExt A.1 E.1 := by
    show WlpExt A.1 (emitStep ops cT (r.hubSide d) A.1 A.2).1
    unfold emitStep
    split
    · exact ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩
    · exact ⟨⟨_, Record.pushExprs_program' _ _⟩, ⟨_, Record.pushExprs_exprs _ _⟩⟩
  have hExtL : WlpExt E.1 (r.leafRun ops cT d).1 := wlpRotStep_ext ops E.1 E.2 _
  have hBE : Backward E.1.program := by
    obtain ⟨m, hm⟩ := hExtL.1
    rw [hm] at hB; exact backward_of_prefix_wlpA hB
  have hBA : Backward A.1.program := by
    obtain ⟨m, hm⟩ := hExtE.1
    rw [hm] at hBE; exact backward_of_prefix_wlpA hBE
  obtain ⟨gA, -, -, nA, -⟩ := wlpRotStep_val ops hK hg (r.bigonForm d) hn ((r.bigonPre d).map r.wlpItemPair) hl₁
  obtain ⟨gE, nE⟩ := emitStep_wlpGood ops cT (r.hubSide d) gA hBE nA
  have hrA : r.program.length ≤ A.1.program.length := by
    obtain ⟨m, hm⟩ := hExtA.1; rw [hm, List.length_append]; omega
  have hAE : A.1.program.length ≤ E.1.program.length := by
    obtain ⟨m, hm⟩ := hExtE.1; rw [hm, List.length_append]; omega
  have hlE : ∀ x ∈ r.emitMoved d (r.hubSide d) (A.2.sideWire (r.hubSide d)) (A.1.program.length + 1),
      x.1 < E.1.program.length := by
    intro x hx
    unfold Record.emitMoved at hx
    rcases List.mem_append.mp hx with hx | hx
    · cases hs : r.hubSide d
      · rw [hs] at hx; simp at hx
      · rw [hs] at hx
        cases hw : A.2.sideWire true with
        | none => rw [hw] at hx; simp at hx
        | some m =>
          rw [hw] at hx
          simp only [Bool.true_and, Option.isSome_some, ite_true, List.mem_singleton] at hx
          subst hx
          have hw' : A.2.sideWire (r.hubSide d) = some m := by rw [hs]; exact hw
          obtain ⟨more, hm, hl⟩ := emitStep_program_wlpA ops cT (r.hubSide d) A.1 A.2 hw'
          show A.1.program.length + 1 < E.1.program.length
          rw [hEdef, hm, List.length_append]; omega
    · have := hlU x hx; omega
  obtain ⟨gL, -, -, nL, -⟩ := wlpRotStep_val ops hK gE E.2 nE _ hlE
  exact ⟨gE, nE, gL, nL⟩

end Emission

end SymPlGH.Paper.Section14Record
