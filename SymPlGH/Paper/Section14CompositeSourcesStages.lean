module

public import SymPlGH.Paper.Section14CompositeSourcesRun
public import SymPlGH.Paper.Section14RecordMoveShadedFormsJuxt
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvSwapOps
public import SymPlGH.Paper.Section14RecordRotSidesFaces
public import SymPlGH.Paper.Section14RecordProgramOpsM2Cups

/-!
# The sources along the steps of a move (Section 14.10, Lemma 14.43, 'A port is bounded')

A move is a sequence of steps on records with stored forms. Read in a final record `Rf`, a step **grows** a record
(`Record.SGrow`) when it extends it and, whenever the stored forms have their sources (`FW`: the map at most two
displacement wires, the node the empty source, `FormW`), the forms after the step have theirs and the new critical
nodes are checked (`CritOK`). The maps of rotations are read with their sides in `Rf` (`RotAt`). Steps that grow
compose (`Record.SGrow.trans`). The rotation of the content of a face (`rotFace`, `rotItemFace`, `rotItems`), a cup
placed in it (`cupFace`), its closing and a juxtaposition with the gathering map (`juxtNodes`) grow the record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

variable (K : RecordKit)

/-- **The stored forms of `s` have their sources**, read in `Rf`. -/
def FW (Rf s : Record) : Prop := ∀ fm ∈ s.forms, FormW K Rf fm

/-- **The new critical nodes of a step are checked**, read in `Rf`. -/
def CritOK (Rf s s' : Record) : Prop :=
  ∀ j, s.exprs.length ≤ j → j < s'.exprs.length → ∀ e, Rf.exprs[j]? = some e → ENode.Critical e →
    Record.SrcOK K Rf j

/-- **The map of a rotation at `i` reads its sides in `Rf`.** -/
def RotAt (Rf : Record) (i : ℕ) : Prop :=
  ∀ tR tL m k, Rf.exprs[i]? = some (.rotMap tR tL m k) → RSide Rf i k tR ∧ RSide Rf i k tL

/-- **A step grows a record**, read in every final record. -/
structure Record.SGrow (s s' : Record) : Prop where
  ext : s.Extends s'
  step : ∀ Rf, s'.Extends Rf → (∀ i, i < s'.exprs.length → RotAt Rf i) → FW K Rf s → FW K Rf s' ∧ CritOK K Rf s s'

variable {K}

theorem Record.SGrow.refl (s : Record) : Record.SGrow K s s :=
  ⟨extends_refl s, fun _ _ _ h => ⟨h, fun _ h1 h2 => absurd h2 (by omega)⟩⟩

theorem Record.SGrow.trans {s s' s'' : Record} (h : Record.SGrow K s s') (h' : Record.SGrow K s' s'') :
    Record.SGrow K s s'' := by
  refine ⟨extends_trans h.ext h'.ext, fun Rf hR hrot hF => ?_⟩
  have hR' := extends_trans h'.ext hR
  have hl := h'.ext.length_le
  obtain ⟨hF', hc⟩ := h.step Rf hR' (fun i hi => hrot i (by omega)) hF
  obtain ⟨hF'', hc'⟩ := h'.step Rf hR hrot hF'
  refine ⟨hF'', fun j hj1 hj2 e he hce => ?_⟩
  by_cases hj : j < s'.exprs.length
  · exact hc j hj1 hj e he hce
  · exact hc' j (by omega) hj2 e he hce

/-- A step that keeps the expressions and the forms and extends the program. -/
theorem sGrow_of_same {s s' : Record} (hp : ∃ more, s'.program = s.program ++ more) (he : s'.exprs = s.exprs)
    (hf : s'.forms = s.forms) : Record.SGrow K s s' := by
  refine ⟨⟨hp, ⟨[], by simp [he]⟩⟩, fun Rf _ _ hF => ⟨fun fm hfm => hF fm (by rw [← hf]; exact hfm), ?_⟩⟩
  intro j h1 h2; rw [he] at h2; omega

theorem Record.SGrow.of_eq {s s' s'' : Record} (h : Record.SGrow K s s') (e : s'' = s') : Record.SGrow K s s'' := by
  subst e; exact h

/-! ## Addresses of the new nodes -/

theorem at_new {s s' Rf : Record} {L : List ENode} (hn : s'.exprs = s.exprs ++ L) (h : s'.Extends Rf) {i : ℕ}
    (hi : i < L.length) : Rf.exprs[s.exprs.length + i]? = some L[i] := by
  rw [extends_getElem? h (by rw [hn, List.length_append]; omega), hn, List.getElem?_append_right (by omega)]
  simp

theorem new_mem {s s' Rf : Record} {L : List ENode} (hn : s'.exprs = s.exprs ++ L) (h : s'.Extends Rf) {j : ℕ}
    (hj1 : s.exprs.length ≤ j) (hj2 : j < s'.exprs.length) {e : ENode} (he : Rf.exprs[j]? = some e) :
    ∃ i, ∃ hi : i < L.length, j = s.exprs.length + i ∧ L[i] = e := by
  refine ⟨j - s.exprs.length, by rw [hn, List.length_append] at hj2; omega, by omega, ?_⟩
  have := at_new hn h (i := j - s.exprs.length) (by rw [hn, List.length_append] at hj2; omega)
  rw [show s.exprs.length + (j - s.exprs.length) = j by omega, he] at this
  exact (Option.some.inj this).symm

/-- No critical new node. -/
theorem critOK_of_none {Rf s s' : Record} {L : List ENode} (hn : s'.exprs = s.exprs ++ L) (h : s'.Extends Rf)
    (hc : ∀ e ∈ L, ¬ ENode.Critical e) : CritOK K Rf s s' := by
  intro j h1 h2 e he hce
  obtain ⟨i, hi, -, rfl⟩ := new_mem hn h h1 h2 he
  exact absurd hce (hc _ (List.getElem_mem hi))

/-! ## Simple steps -/

theorem sGrow_pushWord (s : Record) (n : WordNode ℕ ℕ) : Record.SGrow K s (s.pushWord n) :=
  sGrow_of_same ⟨[n], rfl⟩ rfl rfl

theorem sGrow_setContent (s : Record) (fi c : ℕ) : Record.SGrow K s (s.setContent fi c) :=
  sGrow_of_same ⟨[], by simp [Record.setContent]⟩ rfl rfl

theorem sGrow_dropFace (s : Record) (fi : ℕ) : Record.SGrow K s (s.dropFace fi) :=
  sGrow_of_same ⟨[], by simp [Record.dropFace]⟩ rfl rfl

/-! ## The rotation of a content -/

section Rot

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem rotSideNode_not_critical (ops : KitFormOps K Kt letters bank Gen) (s : Bool) (Q : Word) (p : ℕ)
    (o : Option ℕ) : ¬ ENode.Critical (rotSideNode ops s Q p o) := by
  cases o <;> simp [rotSideNode, ENode.Critical]

theorem rotateNodes_not_critical (ops : KitFormOps K Kt letters bank Gen) (r : Record) (f : BVForm) (p k : ℕ) :
    ∀ e ∈ rotateNodes ops r f p k, ¬ ENode.Critical e := by
  intro e he
  simp only [rotateNodes, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact rotSideNode_not_critical ops _ _ _ _
  · exact rotSideNode_not_critical ops _ _ _ _
  all_goals simp [ENode.Critical]

theorem cupChain_not_critical (ws : WordProgram) (ps : List ℕ) (a i n : ℕ) :
    ∀ e ∈ cupChain ws ps a i n, ¬ ENode.Critical e := by
  intro e he
  rw [cupChain_eq] at he
  simp only [List.mem_map] at he
  obtain ⟨j, -, rfl⟩ := he
  simp [ENode.Critical]

variable (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q)
include hrot

/-- **The rotation of the content of a face grows the record.** -/
theorem sGrow_rotFace (s : Record) (fi p k : ℕ) : Record.SGrow K s (s.rotFace ops fi p k) := by
  unfold Record.rotFace
  split
  · exact Record.SGrow.refl s
  next fm hfo =>
  have hn : ((((s.pushExprs (rotateNodes ops s fm p k)).setContent fi (s.exprs.length + 4)).setForm fm.node
      (rotateForm ops s fm p))).exprs = s.exprs ++ rotateNodes ops s fm p k := by
    simp [Record.setForm, Record.setContent, Record.pushExprs_exprs]
  refine ⟨⟨⟨[], by simp [Record.setForm, Record.setContent, Record.pushExprs_program]⟩, ⟨_, hn⟩⟩,
    fun Rf hR hrA hF => ⟨?_, critOK_of_none hn hR (fun e he => ?_)⟩⟩
  · intro g hg
    simp only [Record.setForm, Record.setContent, Record.pushExprs_forms, List.mem_map] at hg
    obtain ⟨h, hh, rfl⟩ := hg
    split_ifs
    · have a2 := at_new hn hR (i := 2) (by simp [rotateNodes])
      have a3 := at_new hn hR (i := 3) (by simp [rotateNodes])
      have a4 := at_new hn hR (i := 4) (by simp [rotateNodes])
      simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at a2 a3 a4
      have hlt : s.exprs.length + 2 < ((((s.pushExprs (rotateNodes ops s fm p k)).setContent fi
          (s.exprs.length + 4)).setForm fm.node (rotateForm ops s fm p))).exprs.length := by
        rw [hn]; simp [rotateNodes]
      obtain ⟨h1, h2⟩ := hrA _ hlt _ _ _ _ a2
      refine ⟨mapW_scalar (mapW_rotMap hrot a2 h1 h2) a3, mapW_rotate a4⟩
    · exact hF h hh
  · exact rotateNodes_not_critical ops s fm p k e he

theorem sGrow_rotItemFace (s : Record) (fi : ℕ) (it : Item) : Record.SGrow K s (s.rotItemFace ops fi it) := by
  unfold Record.rotItemFace
  split
  · exact sGrow_rotFace ops hrot s fi _ _
  · exact (sGrow_pushWord s _).trans (sGrow_rotFace ops hrot _ fi _ _)
  · exact (sGrow_pushWord s _).trans (sGrow_rotFace ops hrot _ fi _ _)

theorem sGrow_rotItems (fi : ℕ) : ∀ (its : List Item) (s : Record), Record.SGrow K s (Record.rotItems ops fi its s)
  | [], s => Record.SGrow.refl s
  | it :: its, s => (sGrow_rotItemFace ops hrot s fi it).trans (sGrow_rotItems fi its _)

end Rot

/-! ## Cups and closings in the content of a face -/

/-- **A cup placed in the content of a face grows the record.** -/
theorem sGrow_cupFace (s : Record) (P fi pos : ℕ) : Record.SGrow K s (s.cupFace P fi pos) := by
  unfold Record.cupFace
  split
  · exact Record.SGrow.refl s
  next fm hfo =>
  have hn : (((s.pushExprs [.placeCup P fm.map pos, .placeCup P fm.node pos]).setContent fi
      (s.exprs.length + 1)).setForm fm.node ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩).exprs =
      s.exprs ++ [.placeCup P fm.map pos, .placeCup P fm.node pos] := by
    simp [Record.setForm, Record.setContent, Record.pushExprs_exprs]
  refine ⟨⟨⟨[], by simp [Record.setForm, Record.setContent, Record.pushExprs_program]⟩, ⟨_, hn⟩⟩,
    fun Rf hR _ hF => ⟨?_, critOK_of_none hn hR (fun e he => ?_)⟩⟩
  · intro g hg
    simp only [Record.setForm, Record.setContent, Record.pushExprs_forms, List.mem_map] at hg
    obtain ⟨h, hh, rfl⟩ := hg
    split_ifs
    · have a0 := at_new hn hR (i := 0) (by simp)
      have a1 := at_new hn hR (i := 1) (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a1
      obtain ⟨hfm, -⟩ := Record.formOfNode_mem_node hfo
      exact ⟨mapW_placeCup (hF fm hfm).1 a0, mapW_placeCup (hF fm hfm).2 a1⟩
    · exact hF h hh
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp [ENode.Critical]

theorem sGrow_cupsAt (P fi : ℕ) : ∀ (ps : List ℕ) (s : Record), Record.SGrow K s (Record.cupsAt P fi ps s)
  | [], s => Record.SGrow.refl s
  | pos :: ps, s => (sGrow_cupFace s P fi pos).trans (sGrow_cupsAt P fi ps _)

end SymPlGH.Paper.Section14Composite
