module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerGuardedTrace

/-!
# Physical provenance of a unit raw Gram selection

The dense scan has a default zero position when no source cell is
available. A unit selected value cannot be this default. It must
come from a literal framed row and column, which lets the
automatic-pivot soundness theorem certify the guarded unit branch.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.Structured

/-- Every row-major nested position names a literal source cell. -/
theorem nestedFramedPositions_mem_physical
    (rows : List (List ℕ))
    (selected : ℕ × (ℕ × ℕ))
    (hmem : selected ∈ nestedFramedPositions rows) :
    ∃ (i : ℕ) (hi : i < rows.length)
      (j : ℕ) (hj : j < rows[i].length),
      selected = (i, (j, rows[i][j])) := by
  unfold nestedFramedPositions at hmem
  obtain ⟨row, hrow, hentry⟩ :=
    List.mem_flatten.mp hmem
  obtain ⟨i, hi, hrowEq⟩ :=
    List.mem_mapIdx.mp hrow
  have hrowEq' : row =
      rows[i].mapIdx (fun j value =>
        (i, (j, value))) := hrowEq.symm
  rw [hrowEq'] at hentry
  obtain ⟨j, hj, hentryEq⟩ :=
    List.mem_mapIdx.mp hentry
  exact ⟨i, hi, j, hj, hentryEq.symm⟩

/-- A unit value returned by the raw minimum-valuation scan is a
literal source cell. The zero default cannot be a unit modulo a
positive prime power. -/
theorem primePowerRawGramSelectProgram_unit_physical
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (rows : List (List ℕ))
    (hunit : IsUnit
      (((primePowerRawGramSelectProgram p a).run
        rows).2.2.2 : ZMod (p ^ a))) :
    ∃ (i : ℕ) (hi : i < rows.length)
      (j : ℕ) (hj : j < rows[i].length),
      ((primePowerRawGramSelectProgram p a).run
        rows).2 = (i, (j, rows[i][j])) ∧
      IsUnit (rows[i][j] : ZMod (p ^ a)) := by
  let tags : List (ℕ × (ℕ × (ℕ × ℕ))) :=
    (nestedFramedPositions rows).map fun entry =>
      (densePivotTag p a 0 entry, entry)
  let least := (tags.map Prod.fst).foldl min a
  let index := (tags.map Prod.fst).idxOf least
  have hresult :
      ((primePowerRawGramSelectProgram p a).run rows).2 =
        (tags[index]?.getD
          (a, (0, (0, 0)))).2 := by
    simp [primePowerRawGramSelectProgram_run,
      densePivotSelectProgram_run,
      denseCoefficientPositions,
      rawPrimePowerGramDenseSystem,
      tags, least, index,
      List.map_map, Function.comp_def]
  cases hget : tags[index]? with
  | none =>
      have hzero :
          ((primePowerRawGramSelectProgram p a).run
            rows).2.2.2 = 0 := by
        rw [hresult]
        simp [hget]
      have hunitZero : IsUnit
          ((0 : ℕ) : ZMod (p ^ a)) := by
        simpa only [hzero] using hunit
      exact False.elim
        (((ZMod.isUnit_natCast_iff_not_dvd_pow
          hp ha).1 hunitZero) (dvd_zero p))
  | some tagged =>
      have hmem : tagged ∈ tags :=
        List.mem_of_getElem? hget
      obtain ⟨entry, hentry, rfl⟩ :=
        List.mem_map.mp hmem
      obtain ⟨i, hi, j, hj, hphysical⟩ :=
        nestedFramedPositions_mem_physical
          rows entry hentry
      have hselected :
          ((primePowerRawGramSelectProgram p a).run
            rows).2 = entry := by
        rw [hresult, hget]
        rfl
      rw [hphysical] at hselected
      refine ⟨i, hi, j, hj, hselected, ?_⟩
      have hvalue := congrArg
        (fun selected : ℕ × (ℕ × ℕ) =>
          selected.2.2) hselected
      simpa only [hvalue] using hunit

end SymPlGH.Bridge.FiniteNetworkCyclicSmith

namespace SymPlGH.Statement

open SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- A unit result from the paid raw scan suffices for one physical
cyclic-or-pair deletion. No full Gram determinant is assumed. -/
theorem Presentation.quadraticAutomaticStepProgram_shape_of_selectedUnit
    {d : ℕ} (P : Presentation d)
    (p a width : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (rows : List (List ℕ)) (phases : List P.K)
    (hrows : PrimePowerSquareGramWord
      (p ^ a) width rows)
    (hphases : phases.length = width)
    (hunit : IsUnit
      (((primePowerRawGramSelectProgram p a).run
        rows).2.2.2 : ZMod (p ^ a))) :
    let output :=
      (P.quadraticAutomaticStepProgram
        p a hp ha root).run (rows, phases)
    ∃ newWidth : ℕ,
      newWidth < width ∧
      PrimePowerSquareGramWord
        (p ^ a) newWidth output.1 ∧
      output.2.length = newWidth := by
  obtain ⟨first, hfirst, second, hsecond,
      hposition, hcross⟩ :=
    primePowerRawGramSelectProgram_unit_physical
      p a hp ha rows hunit
  rcases primePowerAutomaticPivotProgram_sound_of_unitEntry
      p a width hp ha rows hrows
      first hfirst second hsecond
      hposition hcross with hcyclic | hpair
  · obtain ⟨pivot, hpivot, htag, -⟩ := hcyclic
    have hshape :=
      P.quadraticSchurCyclicStepProgram_shape
        p a hp ha root width pivot rows phases
        hrows hphases hpivot
    rw [P.quadraticAutomaticStepProgram_run, htag]
    refine ⟨width - 1, ?_, hshape.1, hshape.2⟩
    omega
  · obtain ⟨htag, hfirstWidth, hsecondWidth,
      hdistinct, -⟩ := hpair
    have hshape :=
      P.quadraticSchurPairStepProgram_shape
        p a hp ha root width first second
        rows phases hrows hphases
        hfirstWidth hsecondWidth hdistinct
    rw [P.quadraticAutomaticStepProgram_run, htag]
    refine ⟨width - 2, ?_, hshape.1, hshape.2⟩
    omega

/-- Shape and aligned phase rows are the syntactic invariant needed
for the guarded mixed-order clock; full-matrix invertibility is not
part of this state. -/
def Presentation.PrimePowerMixedOrderShapeValid
    {d : ℕ} (P : Presentation d)
    (p a : ℕ)
    (state : List (List ℕ) × List P.K) : Prop :=
  PrimePowerSquareGramWord
      (p ^ a) state.1.length state.1 ∧
    state.2.length = state.1.length

/-- Each guarded tick preserves canonical square shape and phase
alignment. The unit branch uses the physical selected cell; the
nonunit branch is an identity. -/
theorem Presentation.quadraticGuardedBlockTraceTick_shape
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (state : List (List ℕ) × List P.K)
    (values : List P.K)
    (hvalid : P.PrimePowerMixedOrderShapeValid
      p a state) :
    P.PrimePowerMixedOrderShapeValid p a
      ((P.quadraticGuardedBlockTraceTickProgram
        p a hp ha root).run
          ((state, values), ())).1 := by
  by_cases hunit : IsUnit
      (((primePowerRawGramSelectProgram p a).run
        state.1).2.2.2 : ZMod (p ^ a))
  · obtain ⟨newWidth, hlt, hnewRows,
        hnewPhases⟩ :=
      P.quadraticAutomaticStepProgram_shape_of_selectedUnit
        p a state.1.length hp ha root
        state.1 state.2 hvalid.1 hvalid.2 hunit
    rw [P.quadraticGuardedBlockTraceTickProgram_unit
      p a hp ha root state values () hunit]
    rcases state with ⟨rows, phases⟩
    rw [P.quadraticAutomaticBlockTraceTickProgram_run]
    have hnonempty : rows.length ≠ 0 := by
      have hlt' : newWidth < rows.length := by
        simpa using hlt
      omega
    have hdec : decide (rows.length = 0) = false := by
      simp [hnonempty]
    rw [hdec]
    change P.PrimePowerMixedOrderShapeValid p a
      ((P.quadraticAutomaticStepProgram
        p a hp ha root).run (rows, phases))
    change PrimePowerSquareGramWord (p ^ a)
        ((P.quadraticAutomaticStepProgram
          p a hp ha root).run (rows, phases)).1.length
        ((P.quadraticAutomaticStepProgram
          p a hp ha root).run (rows, phases)).1 ∧
      ((P.quadraticAutomaticStepProgram
        p a hp ha root).run (rows, phases)).2.length =
        ((P.quadraticAutomaticStepProgram
          p a hp ha root).run (rows, phases)).1.length
    rw [hnewRows.1]
    exact ⟨hnewRows, hnewPhases⟩
  · rw [P.quadraticGuardedBlockTraceTickProgram_noUnit
      p a hp ha root state values () hunit]
    exact hvalid

/-- A unit-guarded tick deletes one or two physical rows under the
canonical square-word invariant. -/
theorem Presentation.quadraticGuardedBlockTraceTick_shrinks
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (state : List (List ℕ) × List P.K)
    (values : List P.K)
    (hvalid : P.PrimePowerMixedOrderShapeValid p a state)
    (hguard :
      (primePowerRawSelectedDivisibleProgram p a).run
        state.1 = false) :
    ((P.quadraticGuardedBlockTraceTickProgram
      p a hp ha root).run
        ((state, values), ())).1.1.length <
      state.1.length := by
  have hunit : IsUnit
      (((primePowerRawGramSelectProgram p a).run
        state.1).2.2.2 : ZMod (p ^ a)) := by
    by_contra hnoUnit
    have htrue :=
      (primePowerRawSelectedDivisibleProgram_true_iff
        p a hp ha state.1).2 hnoUnit
    rw [hguard] at htrue
    cases htrue
  obtain ⟨newWidth, hlt, hnewRows, -⟩ :=
    P.quadraticAutomaticStepProgram_shape_of_selectedUnit
      p a state.1.length hp ha root
      state.1 state.2 hvalid.1 hvalid.2 hunit
  rw [P.quadraticGuardedBlockTraceTickProgram_unit
    p a hp ha root state values () hunit]
  rcases state with ⟨rows, phases⟩
  rw [P.quadraticAutomaticBlockTraceTickProgram_run]
  have hnonempty : rows.length ≠ 0 := by
    have hlt' : newWidth < rows.length := by
      simpa using hlt
    omega
  have hdec : decide (rows.length = 0) = false := by
    simp [hnonempty]
  rw [hdec]
  change ((P.quadraticAutomaticStepProgram
    p a hp ha root).run (rows, phases)).1.length <
      rows.length
  rw [hnewRows.1]
  exact hlt

/-- The actual paid guarded clock exhausts every unit block at a
fixed exponent after one tick per initial Gram row. Its final Gram
is either empty or certified for the paid exponent-level drop. -/
theorem Presentation.quadraticGuardedBlockTraceFold_stops_of_square
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (state : List (List ℕ) × List P.K)
    (values : List P.K)
    (hvalid : P.PrimePowerMixedOrderShapeValid p a state) :
    let final := SymPlGH.Complexity.TM2ThreadedListFold.foldWords
      (P.quadraticGuardedBlockTraceTickProgram
        p a hp ha root).run
      ((state, values),
        List.replicate state.1.length ())
    final.1.1.length = 0 ∨
      (primePowerRawSelectedDivisibleProgram p a).run
        final.1.1 = true := by
  exact P.quadraticGuardedBlockTraceFold_stops
    p a hp ha root
    (P.PrimePowerMixedOrderShapeValid p a)
    (fun current values hcurrent =>
      P.quadraticGuardedBlockTraceTick_shape
        p a hp ha root current values hcurrent)
    (fun current values hcurrent hguard =>
      P.quadraticGuardedBlockTraceTick_shrinks
        p a hp ha root current values
        hcurrent hguard)
    state.1.length state values hvalid le_rfl

end SymPlGH.Statement
