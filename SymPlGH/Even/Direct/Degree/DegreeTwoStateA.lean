module

public import SymPlGH.Even.Direct.Degree.DegreeTwoHistoryA
public import SymPlGH.Even.Direct.MoveCreated
public import SymPlGH.Even.Direct.ShapeHistory

/-!
# The degree-two move of case A on the replay state

Lemmas 14.8 and 14.23. The move of case A writes the
drawing `tag0WriteASwept` with the names of the sweep from the base of the state and appends the events of the pass
and the two clearings to the wiring record; the strand starts and the island probes stay, and the nesting record is
that of the new drawing (`ReplayTable.tag0StateA`, by `MacroState.afterMove`). The record stays well formed and every
name of the record stays named (`ReplayTable.tag0StateA_record`). The replay of the record from the words of the
starts, emptied above the base, reproduces every ribbon of old letters of the new drawing, the starts staying the
positions of these words (`ReplayTable.tag0StateA_history`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- **A vertex of more than one COPY leg has other legs after its root** (for Lemma 14.13): the
rotation of the legs of the
vertex of a black dart to its root has a nonempty tail. -/
theorem WrittenData.rotateAt_tail_ne_nil {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap}
    {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {j : ℕ} (hj : j ∈ M.blackDarts)
    (hl : (legs (M.vertex j)).length ≠ 1) : (rotateAt (root j) (legs (M.vertex j))).tail ≠ [] := by
  intro e
  have p := W.copyLegs (M.vertex j) (W.coloured.vertex_mem_reps j ((M.mem_blackDarts j).mp hj).1)
  have mem : root j ∈ legs (M.vertex j) :=
    p.symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨hj,by simp⟩))
  have := List.length_erase_of_mem mem
  rw [← (rotateAt_tail_perm mem).length_eq] at this
  have pos := List.length_pos_of_mem mem
  rw [e] at this
  simp only [List.length_nil] at this
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The move of case A on the replay state** (for Lemma 14.13): the drawing of `tag0WriteASwept` and
the events of `tag0EventsA`, named above the fresh base of the state. -/
def tag0StateA (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState) : MacroState :=
  s.afterMove (T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1)
    (T.tag0EventsA M hostIn legs root stem fringe d s.freshBase s.1)

/-- The drawing after the move of case A is the swept write of the move. -/
theorem tag0StateA_drawing (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState) :
    (T.tag0StateA M hostIn legs root stem fringe d s).1 =
      T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1 :=
  rfl

/-- The wiring after the move of case A appends the events of the move. -/
theorem tag0StateA_wiring (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState) :
    (T.tag0StateA M hostIn legs root stem fringe d s).wiring =
      s.wiring ++ T.tag0EventsA M hostIn legs root stem fringe d s.freshBase s.1 :=
  rfl

variable {T}

/-- **The record clauses after the move of case A** (for Lemma 14.13): on a written state whose COPY
nodes at the two black
darts of the cut have other legs, the wiring record stays well formed and every name of the record stays named. -/
theorem tag0StateA_record (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) (z : M.DegreeTwoAt d)
    (s : MacroState) (W : WrittenData T M s.1 hostIn legs physical old root stem fringe)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1) (wiring : WiringWellFormed s.wiring) :
    WiringWellFormed (T.tag0StateA M hostIn legs root stem fringe d s).wiring ∧
      ∀ e ∈ recordNames s.wiring, e ∈ recordNames (T.tag0StateA M hostIn legs root stem fringe d s).wiring := by
  have hb : ∀ e ∈ s.1.2.1.map Prod.fst, e < s.freshBase := fun e he => s.drawingName_lt_freshBase he
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,-⟩ := D
  obtain ⟨wE,-,above⟩ := T.tag0EventsA_wf M s.1 hostIn legs physical old root stem fringe W d z
    (W.rotateAt_tail_ne_nil dxB h₁) (W.rotateAt_tail_ne_nil dx'B h₂) s.freshBase hb
  exact ⟨afterMove_wiring s _ _ wiring wE fun ev hev out hout => Or.inr (above ev hev out hout),
    fun e he => afterMove_recordNames s _ _ e he⟩

/-- **The history after the move of case A** (Lemma 14.23): the replay of the record of the state after the
move, from the words of the starts emptied above the base, reproduces the ribbons of old letters of the new drawing;
the starts stay the positions of these words. -/
theorem tag0StateA_history (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1) :
    ∃ Wh : ℕ → Word, (∀ e ∈ entrance.1.2.1.map Prod.fst, Wh e = entranceWords entrance e) ∧
      (T.tag0StateA M hostIn legs root stem fringe d s).StartsOf Wh ∧
      (T.tag0StateA M hostIn legs root stem fringe d s).ReplaysOld T.oldLetters
        (replayRecord (entranceLabel Wh) (T.tag0StateA M hostIn legs root stem fringe d s).wiring) := by
  obtain ⟨Wh,agree,hstarts,hist,empty⟩ := shape.history_starts
  refine ⟨Wh,agree,hstarts.of_strands (by unfold tag0StateA; rw [MacroState.afterMove_strands]),?_⟩
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,-⟩ := D
  have r := T.tag0WriteASwept_history M s.1 hostIn legs physical old root stem fringe W d z
    (W.rotateAt_tail_ne_nil dxB h₁) (W.rotateAt_tail_ne_nil dx'B h₂) s.freshBase
    (fun _ hx => s.drawingName_lt_freshBase hx) _ hist empty
  unfold MacroState.ReplaysOld
  rw [tag0StateA_wiring, tag0StateA_drawing, replayRecord_append]
  exact r

end ReplayTable

end SymPlGH.Record.Direct
