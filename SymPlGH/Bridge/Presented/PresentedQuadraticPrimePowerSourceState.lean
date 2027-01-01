module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerTopSourceDescent

/-!
# Recursive source state for a fixed prime-power quadratic sum

The carrier can change after a unit Gram split, while the physical
rows stay finite lists. This record keeps the surjective coefficient
word, primitive root, normalized quadratic phase, trivial radical,
and exact field phase and numeric Gram interpretations together.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core SymPlGH.Statement
open scoped Classical Matrix

/-- A recursive source state for a fixed prime-power quadratic sum. -/
structure PrimePowerSourceState
    {d : ℕ} (P : Presentation d)
    (embedding : P.K →+* ℂ)
    (p a width : ℕ)
    {A : Type*} [AddCommGroup A]
    (phase : A → ℂ) where
  root : P.K
  primitive : IsPrimitiveRoot root (p ^ a)
  generatorMap :
    (Fin width → ZMod (p ^ a)) →+ A
  surjective : Function.Surjective generatorMap
  rows : List (List ℕ)
  phases : List P.K
  square : PrimePowerSquareGramWord
    (p ^ a) width rows
  symmetric : PrimePowerSymmetricGramWord rows
  phaseLength : phases.length = width
  quadratic : GroupCopyQuadraticPhase
    (⊤ : AddSubgroup A) (fun x => phase x.val)
  radicalZero : quadratic.radical = ⊥
  phaseRows : ∀ i : Fin width,
    embedding phases[i.val] =
      phase (generatorMap
        (groupCopyCyclicUnit (p ^ a) width i))
  gramRows : ∀ i j : Fin width,
    groupCopyPolarization
      (⊤ : AddSubgroup A)
      (fun x => phase x.val)
      ⟨generatorMap
        (groupCopyCyclicUnit (p ^ a) width i),
        trivial⟩
      ⟨generatorMap
        (groupCopyCyclicUnit (p ^ a) width j),
        trivial⟩ =
      (embedding root) ^
        primePowerGramRead rows i.val j.val

/-- Convert the physical list-of-generators phase equality into the
indexed source-state invariant. -/
theorem sourcePhaseRows_of_list
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    (phase : A → ℂ)
    (embedding : P.K →+* ℂ)
    (modulus width : ℕ)
    (generatorMap :
      (Fin width → ZMod modulus) →+ A)
    (phases : List P.K)
    (hphaseLength : phases.length = width)
    (hrows : phases.map embedding =
      List.ofFn (fun i : Fin width =>
        phase (generatorMap
          (groupCopyCyclicUnit modulus width i)))) :
    ∀ i : Fin width,
      embedding phases[i.val] =
        phase (generatorMap
          (groupCopyCyclicUnit modulus width i)) := by
  intro i
  have hi : i.val < phases.length :=
    hphaseLength ▸ i.isLt
  have h := congrArg
    (fun xs : List ℂ => xs[i.val]?) hrows
  simpa [hi] using h

/-- The group carrying a prime-power source state is killed by `p ^ a`: every element `x` satisfies
    `p ^ a • x = 0`. -/
theorem PrimePowerSourceState.killed
    {d : ℕ} {P : Presentation d}
    {embedding : P.K →+* ℂ}
    {p a width : ℕ}
    {A : Type*} [AddCommGroup A]
    {phase : A → ℂ}
    (state : PrimePowerSourceState P embedding
      p a width phase) :
    ∀ x : A, (p ^ a) • x = 0 :=
  sourceZModWord_killed (p ^ a) width
    state.generatorMap state.surjective

/-- Each phase entry is a root of unity of order dividing `2 * p ^ a`. -/
theorem PrimePowerSourceState.phaseEntry_torsion
    {d : ℕ} {P : Presentation d}
    {embedding : P.K →+* ℂ}
    {p a width : ℕ}
    {A : Type*} [AddCommGroup A]
    {phase : A → ℂ}
    (state : PrimePowerSourceState P embedding
      p a width phase)
    (i : Fin width) :
    state.phases[i.val]'(
      by simpa only [state.phaseLength] using i.isLt) ^
      (2 * (p ^ a)) = 1 := by
  have hkill : (p ^ a) •
      (⟨state.generatorMap
        (groupCopyCyclicUnit (p ^ a) width i),
        trivial⟩ : (⊤ : AddSubgroup A)) = 0 := by
    apply Subtype.ext
    exact state.killed _
  have hcomplex :=
    state.quadratic.pow_two_of_nsmul_eq_zero
      (p ^ a) _ hkill
  apply RingHom.injective embedding
  rw [map_pow, map_one, state.phaseRows i]
  exact hcomplex

/-- Every phase of a source state is a root of unity of order dividing `2 * p ^ a`. -/
theorem PrimePowerSourceState.phases_torsion
    {d : ℕ} {P : Presentation d}
    {embedding : P.K →+* ℂ}
    {p a width : ℕ}
    {A : Type*} [AddCommGroup A]
    {phase : A → ℂ}
    (state : PrimePowerSourceState P embedding
      p a width phase) :
    ∀ q ∈ state.phases,
      q ^ (2 * (p ^ a)) = 1 := by
  rw [List.forall_mem_iff_get]
  intro i
  have hi : i.val < width := by
    calc
      i.val < state.phases.length := i.isLt
      _ = width := state.phaseLength
  let j : Fin width :=
    ⟨i.val, hi⟩
  simpa only [j, List.get_eq_getElem] using
    state.phaseEntry_torsion j

/-- A source state with a unit Gram entry has a cyclic successor. -/
theorem PrimePowerSourceState.exists_cyclic_next
    {d : ℕ} {P : Presentation d}
    {embedding : P.K →+* ℂ}
    {p a n : ℕ}
    {A : Type*} [AddCommGroup A]
    {phase : A → ℂ}
    (state : PrimePowerSourceState P embedding
      p a (n + 1) phase)
    (hp : p.Prime) (ha : 0 < a)
    (pivot : Fin (n + 1))
    (hself : IsUnit
      (primePowerGramRead state.rows pivot.val
        pivot.val : ZMod (p ^ a))) :
    ∃ projection : A →+ (Fin 1 → ZMod (p ^ a)),
      ∃ hshiftKer : ∀ c : Fin n → ZMod (p ^ a),
        projection
          ((primePowerCyclicSourceWord
            (p ^ a) n pivot state.generatorMap)
            (primePowerPhysicalCyclicShiftVectorHom
              p a hp ha n pivot state.rows c, c)) = 0,
      ∃ nextState : PrimePowerSourceState P embedding
          p a n (fun x : projection.ker => phase x.val),
        nextState.root = state.root ∧
        nextState.generatorMap =
          unitGramShiftedSurvivorHom
            (primePowerCyclicSourceWord
              (p ^ a) n pivot state.generatorMap)
            projection
            (primePowerPhysicalCyclicShiftVectorHom
              p a hp ha n pivot state.rows)
            hshiftKer ∧
        (nextState.rows, nextState.phases) =
          (P.quadraticSchurCyclicStepProgram
            p a hp ha state.root).run
              (pivot.val, (state.rows, state.phases)) := by
  obtain ⟨projection, hshiftKer,
      hshape, hphaseLength, hsymm,
      hquadratic, hzeroRadical, hsurj,
      hphaseList, hgramRows⟩ :=
    Presentation.exists_cyclicSource_kernelState P
      phase state.quadratic state.radicalZero
      embedding p a n hp ha state.root
      state.primitive pivot state.generatorMap
      state.surjective state.rows state.phases
      state.square state.phaseLength
      state.symmetric hself
      state.phaseRows state.gramRows
  let nextWord := unitGramShiftedSurvivorHom
    (primePowerCyclicSourceWord
      (p ^ a) n pivot state.generatorMap)
    projection
    (primePowerPhysicalCyclicShiftVectorHom
      p a hp ha n pivot state.rows) hshiftKer
  let next := (P.quadraticSchurCyclicStepProgram
    p a hp ha state.root).run
      (pivot.val, (state.rows, state.phases))
  let nextState : PrimePowerSourceState P embedding
      p a n (fun x : projection.ker => phase x.val) := {
    root := state.root
    primitive := state.primitive
    generatorMap := nextWord
    surjective := hsurj
    rows := next.1
    phases := next.2
    square := hshape
    symmetric := hsymm
    phaseLength := hphaseLength
    quadratic := hquadratic
    radicalZero := hzeroRadical
    phaseRows := sourcePhaseRows_of_list P
      (fun x : projection.ker => phase x.val)
      embedding (p ^ a) n nextWord next.2
      hphaseLength hphaseList
    gramRows := hgramRows
  }
  exact ⟨projection, hshiftKer, nextState,
    rfl, rfl, rfl⟩

/-- A source state with a unit pair has a pair successor. -/
theorem PrimePowerSourceState.exists_pair_next
    {d : ℕ} {P : Presentation d}
    {embedding : P.K →+* ℂ}
    {p a n : ℕ}
    {A : Type*} [AddCommGroup A]
    {phase : A → ℂ}
    (state : PrimePowerSourceState P embedding
      p a (n + 2) phase)
    (hp : p.Prime) (ha : 0 < a)
    (first second : Fin (n + 2))
    (hdistinct : first ≠ second)
    (hdet : IsUnit
      ((primePowerGramRead state.rows
          first.val first.val : ZMod (p ^ a)) *
        primePowerGramRead state.rows
          second.val second.val -
        (primePowerGramRead state.rows
          first.val second.val : ZMod (p ^ a)) *
        primePowerGramRead state.rows
          first.val second.val)) :
    ∃ projection : A →+ (Fin 2 → ZMod (p ^ a)),
      ∃ hshiftKer : ∀ c : Fin n → ZMod (p ^ a),
        projection
          ((primePowerPairSourceWord
            (p ^ a) n first second hdistinct
            state.generatorMap)
            (primePowerPhysicalPairShiftHom
              p a hp ha n first second hdistinct
              state.rows c, c)) = 0,
      ∃ nextState : PrimePowerSourceState P embedding
          p a n (fun x : projection.ker => phase x.val),
        nextState.root = state.root ∧
        nextState.generatorMap =
          unitGramShiftedSurvivorHom
            (primePowerPairSourceWord
              (p ^ a) n first second hdistinct
              state.generatorMap)
            projection
            (primePowerPhysicalPairShiftHom
              p a hp ha n first second hdistinct
              state.rows)
            hshiftKer ∧
        (nextState.rows, nextState.phases) =
          (P.quadraticSchurPairStepProgram
            p a hp ha state.root).run
              ((first.val, second.val),
                (state.rows, state.phases)) := by
  obtain ⟨projection, hshiftKer,
      hshape, hphaseLength, hsymm,
      hquadratic, hzeroRadical, hsurj,
      hphaseList, hgramRows⟩ :=
    Presentation.exists_pairSource_kernelState P
      phase state.quadratic state.radicalZero
      embedding p a n hp ha state.root
      state.primitive first second hdistinct
      state.generatorMap state.surjective
      state.rows state.phases state.square
      state.phaseLength state.symmetric hdet
      state.phaseRows state.gramRows
  let nextWord := unitGramShiftedSurvivorHom
    (primePowerPairSourceWord
      (p ^ a) n first second hdistinct
      state.generatorMap)
    projection
    (primePowerPhysicalPairShiftHom
      p a hp ha n first second hdistinct
      state.rows) hshiftKer
  let next := (P.quadraticSchurPairStepProgram
    p a hp ha state.root).run
      ((first.val, second.val),
        (state.rows, state.phases))
  let nextState : PrimePowerSourceState P embedding
      p a n (fun x : projection.ker => phase x.val) := {
    root := state.root
    primitive := state.primitive
    generatorMap := nextWord
    surjective := hsurj
    rows := next.1
    phases := next.2
    square := hshape
    symmetric := hsymm
    phaseLength := hphaseLength
    quadratic := hquadratic
    radicalZero := hzeroRadical
    phaseRows := sourcePhaseRows_of_list P
      (fun x : projection.ker => phase x.val)
      embedding (p ^ a) n nextWord next.2
      hphaseLength hphaseList
    gramRows := hgramRows
  }
  exact ⟨projection, hshiftKer, nextState,
    rfl, rfl, rfl⟩

/-- A source state with no unit entry descends to a lower exponent. -/
theorem PrimePowerSourceState.exists_noUnit_lower
    {d : ℕ} {P : Presentation d}
    {embedding : P.K →+* ℂ}
    {p a width : ℕ}
    {A : Type*} [AddCommGroup A]
    {phase : A → ℂ}
    (state : PrimePowerSourceState P embedding
      p a width phase)
    (hp : p.Prime) (ha : 0 < a)
    (hselected : ¬ IsUnit
      (((primePowerRawGramSelectProgram p a).run
        state.rows).2.2.2 : ZMod (p ^ a))) :
    ∃ nextState : PrimePowerSourceState P embedding
        p (a - 1) width phase,
      nextState.root = state.root ^ p ∧
      nextState.rows =
        (primePowerGramLevelDropProgram p).run
          state.rows ∧
      nextState.phases = state.phases ∧
      (∀ i : Fin width,
        nextState.generatorMap
          (groupCopyCyclicUnit
            (p ^ (a - 1)) width i) =
          state.generatorMap
            (groupCopyCyclicUnit
              (p ^ a) width i)) ∧
      ∀ i : Fin width,
        nextState.phases[i.val]'(
          by rw [nextState.phaseLength]; exact i.isLt) ^
          (2 * (p ^ (a - 1))) = 1 := by
  obtain ⟨lowerMap, hlowerSurj, hshape,
      hsymmLower, hphaseLength, hrootLower,
      hgenerators, hphaseRowsLower, htorsion,
      hgramLower⟩ :=
    Presentation.primePowerNoUnit_topSourceDescent P
      phase state.quadratic state.radicalZero
      embedding p a width hp ha state.root
      state.primitive state.generatorMap
      state.surjective state.rows state.phases
      state.square state.symmetric state.phaseLength
      state.phaseRows state.gramRows hselected
  let nextState : PrimePowerSourceState P embedding
      p (a - 1) width phase := {
    root := state.root ^ p
    primitive := hrootLower
    generatorMap := lowerMap
    surjective := hlowerSurj
    rows := (primePowerGramLevelDropProgram p).run
      state.rows
    phases := state.phases
    square := hshape
    symmetric := hsymmLower
    phaseLength := hphaseLength
    quadratic := state.quadratic
    radicalZero := state.radicalZero
    phaseRows := hphaseRowsLower
    gramRows := hgramLower
  }
  exact ⟨nextState, rfl, rfl, rfl,
    hgenerators, htorsion⟩

/-- With exponent zero the source group is trivial. -/
theorem PrimePowerSourceState.trivial_of_exponent_zero
    {d : ℕ} {P : Presentation d}
    {embedding : P.K →+* ℂ}
    {p width : ℕ}
    {A : Type*} [AddCommGroup A]
    {phase : A → ℂ}
    (state : PrimePowerSourceState P embedding
      p 0 width phase) :
    ∀ x : A, x = 0 := by
  intro x
  obtain ⟨word, rfl⟩ := state.surjective x
  have hword : word = 0 := by
    funext i
    change (word i : ZMod 1) = 0
    exact @Subsingleton.elim (ZMod 1) inferInstance _ _
  rw [hword, map_zero]

private theorem normalized_sum_eq_one_of_trivial
    {A : Type*} [AddCommGroup A] [Fintype A]
    (phase : A → ℂ)
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun x => phase x.val))
    (htrivial : ∀ x : A, x = 0) :
    (∑ x : A, phase x) = 1 := by
  haveI : Unique A := {
    default := 0
    uniq := htrivial
  }
  calc
    (∑ x : A, phase x) = phase (default : A) := by
      simp
    _ = phase 0 := congrArg phase (htrivial _)
    _ = 1 := hphase.at_zero

/-- The sum of a source state of exponent zero is one. -/
theorem PrimePowerSourceState.sum_eq_one_of_exponent_zero
    {d : ℕ} {P : Presentation d}
    {embedding : P.K →+* ℂ}
    {p width : ℕ}
    {A : Type*} [AddCommGroup A] [Fintype A]
    {phase : A → ℂ}
    (state : PrimePowerSourceState P embedding
      p 0 width phase) :
    (∑ x : A, phase x) = 1 :=
  normalized_sum_eq_one_of_trivial
    phase state.quadratic state.trivial_of_exponent_zero

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
