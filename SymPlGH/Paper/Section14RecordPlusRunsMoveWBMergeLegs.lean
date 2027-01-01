module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeShared

/-!
# The legs of the old local tensors after the merge (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

A record whose program and expressions extend those of `r` keeps the words and the leaf letters of the legs of the
local tensors of the old nodes (`legWords_extends`, `legLeaf_extends`), hence, at a marker of an old node, the leaf
letter, the auxiliary flag and the start (`markerLeaf_extends`, `markerAux_extends`, `runStarts_extends`). The merge
extends the program and the expressions (`mergeOp_extends`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- A node of the expressions with no local tensor of its own: no fixed tensor or map, no detached tree. -/
def ENode.NoLegs : ENode → Prop
  | .fixed _ _ _ => False
  | .fixedMap _ _ _ => False
  | .detached _ _ => False
  | _ => True

section Extends

variable {Cat K} {r s : Record} (hK : K.DetachedLocal) (hB : Backward r.program)
  (hE : ∀ e ∈ r.exprs, e.NodesBelow r.program.length) {more : WordProgram} {es : List ENode}
  (hp : s.program = r.program ++ more) (he : s.exprs = r.exprs ++ es)
include hK hB hE hp he

omit hK hB hE hp in
theorem exprs_getD_extends {i : ℕ} (hi : i < r.exprs.length) : s.exprs.getD i (.cup 0) = r.exprs.getD i (.cup 0) := by
  rw [he]; exact List.getD_append _ _ _ _ hi

/-- **The words of the legs of an old local tensor stay.** -/
theorem legWords_extends {i : ℕ} (hi : i < r.exprs.length) (j : ℕ) :
    Record.legWords Cat K s i j = Record.legWords Cat K r i j := by
  unfold Record.legWords
  rw [exprs_getD_extends he hi, hp]
  have hmem : r.exprs.getD i (.cup 0) ∈ r.exprs := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hbe := hE _ hmem
  generalize r.exprs.getD i (.cup 0) = e at hbe
  cases e with
  | fixed t s g => simp only [legWord_append _ _ _ hbe.1, legWord_append _ _ _ hbe.2]
  | fixedMap t s g => simp only [legWord_append _ _ _ hbe.1, legWord_append _ _ _ hbe.2]
  | detached t w => simp only [hK t r.program more w hB hbe]
  | _ => rfl

omit hK in
/-- **The leaf letters of the legs of an old local tensor stay.** -/
theorem legLeaf_extends {i : ℕ} (hi : i < r.exprs.length) (j o : ℕ) :
    Record.legLeaf Cat s i j o = Record.legLeaf Cat r i j o := by
  unfold Record.legLeaf
  rw [exprs_getD_extends he hi, hp]
  have hmem : r.exprs.getD i (.cup 0) ∈ r.exprs := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hbe := hE _ hmem
  generalize r.exprs.getD i (.cup 0) = e at hbe
  cases e with
  | fixed t s g =>
    simp only [legWord_append _ _ _ hbe.1, traceList_prefix Cat hB _ _ hbe.1, traceList_prefix Cat hB _ _ hbe.2]
  | fixedMap t s g =>
    simp only [legWord_append _ _ _ hbe.1, traceList_prefix Cat hB _ _ hbe.1, traceList_prefix Cat hB _ _ hbe.2]
  | detached t w =>
    simp only [RTree.readoutLegs_prefix hB t 2 hbe]
    cases hf : (RTree.readoutLegs r.program t 2).1.find? (fun jp => jp.1 = j) with
    | none => rfl
    | some jp =>
      have hjp := RTree.readoutLegs_lt hB t 2 hbe jp (List.mem_of_find?_eq_some hf)
      simp only []
      rw [flatLen_prefix Cat hjp, traceLeaf_prefix Cat hB _ _ _ hjp]
  | _ => rfl

theorem runStarts_extends {i : ℕ} (hi : i < r.exprs.length) (j o : ℕ) :
    Record.runStarts Cat K s i j o = Record.runStarts Cat K r i j o := by
  unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter
  rw [legWords_extends hK hB hE hp he hi]

theorem legAux_extends {i : ℕ} (hi : i < r.exprs.length) (j o : ℕ) :
    Record.legAux Cat K s i j o = Record.legAux Cat K r i j o := by
  unfold Record.legAux Record.legLetter
  rw [legWords_extends hK hB hE hp he hi]

omit hK in
/-- **At a marker of an old local tensor the leaf letter, the auxiliary flag and the start stay.** -/
theorem markerLeaf_extends {e : ℕ × ℕ × (ℕ × Bool)} (hi : (legOfCode e.2.1).1 < r.exprs.length) :
    Record.markerLeaf Cat s e = Record.markerLeaf Cat r e :=
  legLeaf_extends hB hE hp he hi _ _

theorem markerAux_extends {e : ℕ × ℕ × (ℕ × Bool)} (hi : (legOfCode e.2.1).1 < r.exprs.length) :
    Record.markerAux Cat K s e = Record.markerAux Cat K r e :=
  legAux_extends hK hB hE hp he hi _ _

/-- **With nodes appended that have no local tensor, the words of all legs stay.** -/
theorem legWords_noLegs (hes : ∀ e ∈ es, e.NoLegs) : Record.legWords Cat K s = Record.legWords Cat K r := by
  funext i j
  by_cases hi : i < r.exprs.length
  · exact legWords_extends hK hB hE hp he hi j
  · unfold Record.legWords
    rw [List.getD_eq_default _ _ (by omega : r.exprs.length ≤ i)]
    by_cases hi' : i < s.exprs.length
    · have hmem : s.exprs.getD i (.cup 0) ∈ es := by
        rw [he, List.getD_append_right _ _ _ _ (by omega)]
        rw [he, List.length_append] at hi'
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have hl := hes _ hmem
      generalize s.exprs.getD i (.cup 0) = e at hl ⊢
      cases e <;> first | exact absurd hl id | rfl
    · rw [List.getD_eq_default _ _ (by omega)]

omit hK in
/-- **With nodes appended that have no local tensor, the leaf letters of all legs stay.** -/
theorem legLeaf_noLegs (hes : ∀ e ∈ es, e.NoLegs) : Record.legLeaf Cat s = Record.legLeaf Cat r := by
  funext i j o
  by_cases hi : i < r.exprs.length
  · exact legLeaf_extends hB hE hp he hi j o
  · unfold Record.legLeaf
    rw [List.getD_eq_default _ _ (by omega : r.exprs.length ≤ i)]
    by_cases hi' : i < s.exprs.length
    · have hmem : s.exprs.getD i (.cup 0) ∈ es := by
        rw [he, List.getD_append_right _ _ _ _ (by omega)]
        rw [he, List.length_append] at hi'
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have hl := hes _ hmem
      generalize s.exprs.getD i (.cup 0) = e at hl ⊢
      cases e <;> first | exact absurd hl id | rfl
    · rw [List.getD_eq_default _ _ (by omega)]

/-- **With nodes appended that have no local tensor, the leaf letters, auxiliary flags and starts of all markers
stay.** -/
theorem markers_noLegs (hes : ∀ e ∈ es, e.NoLegs) :
    Record.markerLeaf Cat s = Record.markerLeaf Cat r ∧ Record.runStarts Cat K s = Record.runStarts Cat K r ∧
      Record.markerAux Cat K s = Record.markerAux Cat K r := by
  have hw := legWords_noLegs (Cat := Cat) hK hB hE hp he hes
  refine ⟨?_, ?_, ?_⟩
  · funext e; unfold Record.markerLeaf; rw [legLeaf_noLegs (Cat := Cat) hB hE hp he hes]
  · funext i j o; unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter; rw [hw]
  · funext e; unfold Record.markerAux Record.legAux Record.legLetter; rw [hw]

end Extends

/-- **The merge extends the program and the expressions.** -/
theorem mergeOp_extends {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) {letters' : List ℕ} {r : Record}
    (hI : StageInv K letters' r) (i : ℕ) (vis : Bool) :
    (∃ more, (r.mergeOp i vis ops).program = r.program ++ more) ∧
      ∃ es, (r.mergeOp i vis ops).exprs = r.exprs ++ es :=
  ⟨(mgContent_agree ops r i vis).program, (mgPortInv_mgContent ops hI i vis).exprs⟩

end SymPlGH.Paper.Section14Record
