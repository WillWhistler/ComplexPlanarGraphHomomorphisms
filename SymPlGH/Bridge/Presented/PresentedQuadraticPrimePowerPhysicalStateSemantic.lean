module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSchurEntryShiftSemantic

/-!
# Indexed semantic state after a physical prime-power step

The field phase row and numeric Gram word use the same canonical
survivor order after a cyclic or pair pivot. These statements combine
their independently checked local value laws at the exact finite
indices needed by the next physical step.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Core
open SymPlGH.Encoding.IndexRemoval
open SymPlGH.Encoding.FinRemoval

/-- The cyclic physical phase row, indexed by the actual surviving
positions, has the semantic value of each shifted generator. -/
theorem Presentation.quadraticSchurCyclicStepProgram_phases_survivorOfFn
    {d : ℕ} (P : Presentation d)
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (width : ℕ)
    (gram : List (List ℕ)) (phases : List P.K)
    (hgram : PrimePowerSquareGramWord
      (p ^ a) width gram)
    (hphases : phases.length = width)
    (pivot : Fin width)
    (generator : ℕ → L)
    (hphaseRows : ∀ index (hindex : index < width),
      embedding phases[index] = phase (generator index))
    (hpolarization : ∀ row column,
      row < width → column < width →
      groupCopyPolarization L phase
        (generator row) (generator column) =
        (embedding root) ^
          primePowerGramRead gram row column) :
    (((P.quadraticSchurCyclicStepProgram
      p a hp ha root).run
        (pivot.val, (gram, phases))).2).map embedding =
      List.ofFn fun i : Fin (width - 1) =>
        let old := ((removeOneEquivOfIndex pivot).symm i).val
        phase (generator old +
          primePowerSchurShiftValue p a hp ha
            (primePowerGramRead gram pivot.val pivot.val)
            (primePowerGramRead gram old pivot.val) •
              generator pivot.val) := by
  have hraw := P.quadraticSchurCyclicStepProgram_phases_embeds
    phase hphase embedding p a hp ha root width pivot.val
    gram phases hgram hphases pivot.isLt generator
    hphaseRows hpolarization
  rw [hraw]
  have hindexed :
      (phases.mapIdx fun index _ =>
        phase (generator index +
          primePowerSchurShiftValue p a hp ha
            (primePowerGramRead gram pivot.val pivot.val)
            (primePowerGramRead gram index pivot.val) •
              generator pivot.val)) =
      List.ofFn fun i : Fin width =>
        phase (generator i.val +
          primePowerSchurShiftValue p a hp ha
            (primePowerGramRead gram pivot.val pivot.val)
            (primePowerGramRead gram i.val pivot.val) •
              generator pivot.val) := by
    subst width
    simp [List.mapIdx_eq_ofFn]
  rw [hindexed]
  simpa [eraseOne] using
    (eraseOne_ofFn
      (fun i : Fin width =>
        phase (generator i.val +
          primePowerSchurShiftValue p a hp ha
            (primePowerGramRead gram pivot.val pivot.val)
            (primePowerGramRead gram i.val pivot.val) •
              generator pivot.val)) pivot)

/-- The pair physical phase row has the same two-deletion survivor
order as the numeric Gram writer. -/
theorem Presentation.quadraticSchurPairStepProgram_phases_survivorOfFn
    {d : ℕ} (P : Presentation d)
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (width : ℕ)
    (gram : List (List ℕ)) (phases : List P.K)
    (hgram : PrimePowerSquareGramWord
      (p ^ a) width gram)
    (hphases : phases.length = width)
    (first second : Fin width)
    (hdistinct : first ≠ second)
    (generator : ℕ → L)
    (hphaseRows : ∀ index (hindex : index < width),
      embedding phases[index] = phase (generator index))
    (hpolarization : ∀ row column,
      row < width → column < width →
      groupCopyPolarization L phase
        (generator row) (generator column) =
        (embedding root) ^
          primePowerGramRead gram row column) :
    (((P.quadraticSchurPairStepProgram
      p a hp ha root).run
        ((first.val, second.val), (gram, phases))).2).map
          embedding =
      List.ofFn fun i : Fin (width - 2) =>
        let old := ((removeTwoEquivOfDistinct
          first second hdistinct).symm i).val
        let shifts := primePowerPairSchurShiftValue
          p a hp ha
          (primePowerGramRead gram first.val first.val)
          (primePowerGramRead gram first.val second.val)
          (primePowerGramRead gram second.val second.val)
          (primePowerGramRead gram old first.val)
          (primePowerGramRead gram old second.val)
        phase (generator old +
          shifts.1 • generator first.val +
          shifts.2 • generator second.val) := by
  have hraw := P.quadraticSchurPairStepProgram_phases_embeds
    phase hphase embedding p a hp ha root width
    first.val second.val gram phases hgram hphases
    first.isLt second.isLt generator hphaseRows
    hpolarization
  rw [hraw]
  have hindexed :
      (phases.mapIdx fun index _ =>
        let shifts := primePowerPairSchurShiftValue
          p a hp ha
          (primePowerGramRead gram first.val first.val)
          (primePowerGramRead gram first.val second.val)
          (primePowerGramRead gram second.val second.val)
          (primePowerGramRead gram index first.val)
          (primePowerGramRead gram index second.val)
        phase (generator index +
          shifts.1 • generator first.val +
          shifts.2 • generator second.val)) =
      List.ofFn fun i : Fin width =>
        let shifts := primePowerPairSchurShiftValue
          p a hp ha
          (primePowerGramRead gram first.val first.val)
          (primePowerGramRead gram first.val second.val)
          (primePowerGramRead gram second.val second.val)
          (primePowerGramRead gram i.val first.val)
          (primePowerGramRead gram i.val second.val)
        phase (generator i.val +
          shifts.1 • generator first.val +
          shifts.2 • generator second.val) := by
    subst width
    simp [List.mapIdx_eq_ofFn]
  rw [hindexed]
  exact eraseTwo_ofFn
    (fun i : Fin width =>
      let shifts := primePowerPairSchurShiftValue
        p a hp ha
        (primePowerGramRead gram first.val first.val)
        (primePowerGramRead gram first.val second.val)
        (primePowerGramRead gram second.val second.val)
        (primePowerGramRead gram i.val first.val)
        (primePowerGramRead gram i.val second.val)
      phase (generator i.val +
        shifts.1 • generator first.val +
        shifts.2 • generator second.val))
    first second hdistinct

/-- One cyclic physical step preserves both semantic state rows in
the same survivor order. -/
theorem Presentation.quadraticSchurCyclicStepProgram_semantic_state
    {d : ℕ} (P : Presentation d)
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (hroot :
      (embedding root) ^ (p ^ a) = 1)
    (width : ℕ) (gram : List (List ℕ))
    (phases : List P.K)
    (hgram : PrimePowerSquareGramWord
      (p ^ a) width gram)
    (hphases : phases.length = width)
    (hsymm : PrimePowerSymmetricGramWord gram)
    (pivot : Fin width)
    (hb : IsUnit (primePowerGramRead gram pivot.val
      pivot.val : ZMod (p ^ a)))
    (generator : ℕ → L)
    (hphaseRows : ∀ index (hindex : index < width),
      embedding phases[index] = phase (generator index))
    (hpolarization : ∀ row column,
      row < width → column < width →
      groupCopyPolarization L phase
        (generator row) (generator column) =
        (embedding root) ^
          primePowerGramRead gram row column) :
    let next := (P.quadraticSchurCyclicStepProgram
      p a hp ha root).run (pivot.val, (gram, phases))
    let nextGenerator : Fin (width - 1) → L := fun i =>
      let old := ((removeOneEquivOfIndex pivot).symm i).val
      generator old +
        primePowerSchurShiftValue p a hp ha
          (primePowerGramRead gram pivot.val pivot.val)
          (primePowerGramRead gram old pivot.val) •
            generator pivot.val
    next.2.map embedding =
      List.ofFn (fun i => phase (nextGenerator i)) ∧
    ∀ i j : Fin (width - 1),
      groupCopyPolarization L phase
        (nextGenerator i) (nextGenerator j) =
        (embedding root) ^
          primePowerGramRead next.1 i.val j.val := by
  constructor
  · exact P.quadraticSchurCyclicStepProgram_phases_survivorOfFn
      phase hphase embedding p a hp ha root width
      gram phases hgram hphases pivot generator
      hphaseRows hpolarization
  · intro i j
    have hlocal := GroupCopyQuadraticPhase.physical_cyclic_schur_gram_entry
      hphase p a hp ha (embedding root) hroot
      width gram hgram hsymm pivot hb
      generator hpolarization i j
    have hcolumnSymm := hsymm pivot.val
      (((removeOneEquivOfIndex pivot).symm j).val).val
    simpa only [P.quadraticSchurCyclicStepProgram_run,
      Prod.fst, primePowerGramRead,
      hcolumnSymm] using hlocal

/-- One pair physical step preserves both semantic state rows in
the same two-deletion survivor order. -/
theorem Presentation.quadraticSchurPairStepProgram_semantic_state
    {d : ℕ} (P : Presentation d)
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (hroot :
      (embedding root) ^ (p ^ a) = 1)
    (width : ℕ) (gram : List (List ℕ))
    (phases : List P.K)
    (hgram : PrimePowerSquareGramWord
      (p ^ a) width gram)
    (hphases : phases.length = width)
    (hsymm : PrimePowerSymmetricGramWord gram)
    (first second : Fin width)
    (hdistinct : first ≠ second)
    (hdelta : IsUnit
      ((primePowerGramRead gram first.val first.val :
          ZMod (p ^ a)) *
        primePowerGramRead gram second.val second.val -
        (primePowerGramRead gram first.val second.val :
          ZMod (p ^ a)) *
        primePowerGramRead gram first.val second.val))
    (generator : ℕ → L)
    (hphaseRows : ∀ index (hindex : index < width),
      embedding phases[index] = phase (generator index))
    (hpolarization : ∀ row column,
      row < width → column < width →
      groupCopyPolarization L phase
        (generator row) (generator column) =
        (embedding root) ^
          primePowerGramRead gram row column) :
    let next := (P.quadraticSchurPairStepProgram
      p a hp ha root).run
        ((first.val, second.val), (gram, phases))
    let nextGenerator : Fin (width - 2) → L := fun i =>
      let old := ((removeTwoEquivOfDistinct
        first second hdistinct).symm i).val
      let shifts := primePowerPairSchurShiftValue
        p a hp ha
        (primePowerGramRead gram first.val first.val)
        (primePowerGramRead gram first.val second.val)
        (primePowerGramRead gram second.val second.val)
        (primePowerGramRead gram old first.val)
        (primePowerGramRead gram old second.val)
      generator old +
        shifts.1 • generator first.val +
        shifts.2 • generator second.val
    next.2.map embedding =
      List.ofFn (fun i => phase (nextGenerator i)) ∧
    ∀ i j : Fin (width - 2),
      groupCopyPolarization L phase
        (nextGenerator i) (nextGenerator j) =
        (embedding root) ^
          primePowerGramRead next.1 i.val j.val := by
  constructor
  · exact P.quadraticSchurPairStepProgram_phases_survivorOfFn
      phase hphase embedding p a hp ha root width
      gram phases hgram hphases first second hdistinct
      generator hphaseRows hpolarization
  · intro i j
    have hlocal := GroupCopyQuadraticPhase.physical_pair_schur_gram_entry
      hphase p a hp ha (embedding root) hroot
      width gram hgram hsymm first second
      hdistinct hdelta generator hpolarization i j
    have hfirstSymm := hsymm first.val
      (((removeTwoEquivOfDistinct
        first second hdistinct).symm j).val).val
    have hsecondSymm := hsymm second.val
      (((removeTwoEquivOfDistinct
        first second hdistinct).symm j).val).val
    simpa only [P.quadraticSchurPairStepProgram_run,
      Prod.fst, primePowerGramRead,
      hfirstSymm, hsecondSymm] using hlocal

end SymPlGH.Statement
