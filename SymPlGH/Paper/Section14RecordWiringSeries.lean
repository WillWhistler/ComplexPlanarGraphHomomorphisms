module

public import SymPlGH.Paper.Section14RecordWiringSeriesBelow
public import SymPlGH.Paper.Section14RecordPlusRunsNodeShapeSpec
public import SymPlGH.Paper.Section14RecordProgramOpsGuard

/-!
# The operations of a move act on the runs in series (Lemma 14.39 (b) and (d))

An operation of the moves, from `r` to `r'`, is a step of the wiring record (`Record.RunStep`) when it writes the
program of `r'` after that of `r`, leaving the nodes of `r` as they are (Lemma 14.39 (b): every node is written once),
and acts on the runs in series below the length of the program of `r` (`Record.RunSeriesBelow`, Lemma 14.39 (d);
an operation in series `Record.RunSeries` is one, `Record.RunSeries.below`, and so is a row of operations whose nodes
written on the way are new for the whole row, `Record.RunSeriesBelow.trans`): a subdivision, a removal, a regrouping or an
addition, joining no two runs and copying no wire; an occurrence of an old node of the program lies on the run of a
placed letter whose place is an occurrence of the same node (Lemma 14.39 (b): a node is used afterwards only for its
items, its crossings and its cups).

`Record.RunRow r r'`: a row of such steps from `r` to `r'`. `MoveSpecSeries kind op`: on a record of the run where the
configuration of the move applies, the move is a row of steps. The steps keep the runs of the diagram
(`Record.RunRow.plusRunInvW`) and write the program after the first record (`Record.RunRow.program_prefix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **A step of the wiring record** (Lemma 14.39 (b), (d)): the program of `r'` is written after that of `r`, and
the operations act on the runs in series, the nodes of `r` being the old ones. -/
def Record.RunStep (r r' : Record) : Prop :=
  r.program <+: r'.program ∧ Record.RunSeriesBelow Cat K r.program.length r r'

/-- **A row of steps of the wiring record** from `r` to `r'`. -/
def Record.RunRow (r r' : Record) : Prop :=
  ∃ rs : List Record, List.IsChain (Record.RunStep Cat K) (r :: rs) ∧ rs.getLastD r = r'

variable {Cat K}

namespace Record.RunRow

theorem refl (r : Record) : Record.RunRow Cat K r r := ⟨[], List.isChain_singleton r, rfl⟩

theorem of_step {r r' : Record} (h : Record.RunStep Cat K r r') : Record.RunRow Cat K r r' :=
  ⟨[r'], List.IsChain.cons_cons h (List.isChain_singleton r'), rfl⟩

theorem cons {r s r' : Record} (h : Record.RunStep Cat K r s) (h' : Record.RunRow Cat K s r') :
    Record.RunRow Cat K r r' := by
  obtain ⟨rs, hc, hl⟩ := h'
  refine ⟨s :: rs, List.IsChain.cons_cons h hc, ?_⟩
  rw [List.getLastD_cons]; exact hl

theorem trans {r s r' : Record} (h : Record.RunRow Cat K r s) (h' : Record.RunRow Cat K s r') :
    Record.RunRow Cat K r r' := by
  obtain ⟨rs, hc, rfl⟩ := h
  induction rs generalizing r with
  | nil => exact h'
  | cons t rest ih =>
      rw [List.isChain_cons_cons] at hc
      rw [List.getLastD_cons] at h'
      exact cons hc.1 (ih hc.2 h')

/-- **A row of steps writes the program after the first one.** -/
theorem program_prefix {r r' : Record} (h : Record.RunRow Cat K r r') : r.program <+: r'.program := by
  obtain ⟨rs, hc, rfl⟩ := h
  induction rs generalizing r with
  | nil => exact List.prefix_refl _
  | cons t rest ih =>
      rw [List.isChain_cons_cons] at hc
      rw [List.getLastD_cons]
      exact hc.1.1.trans (ih hc.2)

/-- **A row of steps keeps the runs of the diagram.** -/
theorem plusRunInvW {r r' : Record} (h : Record.RunRow Cat K r r') (hr : PlusRunInvW Cat K r) :
    PlusRunInvW Cat K r' := by
  obtain ⟨rs, hc, rfl⟩ := h
  induction rs generalizing r with
  | nil => exact hr
  | cons t rest ih =>
      rw [List.isChain_cons_cons] at hc
      rw [List.getLastD_cons]
      exact ih (plusRunInvW_of_seriesBelow hr hc.1.2) hc.2

end Record.RunRow

section Specs

variable (Cat K) {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **A move is a row of steps of the wiring record** (Lemma 14.39 (b), (d)): at a record of the run keeping the
invariant of the expansion, the cover of its faces, split readout leaves with their node shape, the shape of its
expressions for their targets and the sides of its rotations, where the configuration of the move applies, the record
that the move produces is reached by a row of steps. -/
def MoveSpecSeries (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
    PlusInv Cat K r ∧ FaceCover Cat K r ∧ r.ReadoutsSplit ∧ r.ReadoutsNodeShape → ExprsTgtShape r.exprs →
      r.RotSides → ∀ r', op r d = some r' → Record.RunRow Cat K r r'

variable {Cat K D Kt letters decs PM}

/-- **The guarded move is a row of steps** where the move is. -/
theorem moveSpecSeries_shapedOp {kind : MoveKind} {op : Record → ℕ → Option Record}
    (h : MoveSpecSeries Cat K D Kt letters decs PM kind op) :
    MoveSpecSeries Cat K D Kt letters decs PM kind (shapedOp op) := by
  intro x r d hH hA hp hT hR r' hop
  rw [hH.shapedOp op d] at hop
  exact h x r d hH hA hp hT hR r' hop

end Specs

namespace Record.RunStep

/-- **A step from a row of operations in series** below the length of the program of its first record, which they
write after. -/
theorem of_below {r r' : Record} (hp : r.program <+: r'.program)
    (h : Record.RunSeriesBelow Cat K r.program.length r r') : Record.RunStep Cat K r r' := ⟨hp, h⟩

/-- **A step from one operation in series.** -/
theorem of_series {r r' : Record} (hp : r.program <+: r'.program) (h : Record.RunSeries Cat K r r') :
    Record.RunStep Cat K r r' := ⟨hp, h.below⟩

end Record.RunStep

end SymPlGH.Paper.Section14Record
