module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSourceShiftBasis

/-!
# Semantic physical rows for a redundant source word

The paid Schur row and numeric Gram writer are interpreted against
the actual shifted source generators. This is the local state bridge
needed before iterating an exact factor trace on a mixed-order group.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core SymPlGH.Statement
open SymPlGH.Encoding.FinRemoval
open scoped Classical BigOperators

/-- After a cyclic Schur step at a pivot, the new phases are the source phases at the shifted
    generators, and the new Gram rows give the polarization of the phase at the shifted generators
    as powers of the root. -/
theorem Presentation.quadraticSchurCyclicStep_source_state
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    (phase : A → ℂ)
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun x => phase x.val))
    (embedding : P.K →+* ℂ)
    (p a n : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (hroot : (embedding root) ^ (p ^ a) = 1)
    (pivot : Fin (n + 1))
    (generatorMap :
      (Fin (n + 1) → ZMod (p ^ a)) →+ A)
    (rows : List (List ℕ)) (phases : List P.K)
    (hrows : PrimePowerSquareGramWord
      (p ^ a) (n + 1) rows)
    (hphases : phases.length = n + 1)
    (hsymm : PrimePowerSymmetricGramWord rows)
    (hself : IsUnit
      (primePowerGramRead rows pivot.val pivot.val :
        ZMod (p ^ a)))
    (hphaseRows : ∀ i : Fin (n + 1),
      embedding phases[i.val] =
        phase (generatorMap
          (groupCopyCyclicUnit
            (p ^ a) (n + 1) i)))
    (hsourceGram : ∀ i j : Fin (n + 1),
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun x => phase x.val)
        ⟨generatorMap
          (groupCopyCyclicUnit
            (p ^ a) (n + 1) i), trivial⟩
        ⟨generatorMap
          (groupCopyCyclicUnit
            (p ^ a) (n + 1) j), trivial⟩ =
        (embedding root) ^
          primePowerGramRead rows i.val j.val) :
    let next := (P.quadraticSchurCyclicStepProgram
      p a hp ha root).run (pivot.val, (rows, phases))
    let shifted : Fin n → A := fun i =>
      (primePowerCyclicSourceWord
        (p ^ a) n pivot generatorMap)
        (primePowerPhysicalCyclicShiftVectorHom
          p a hp ha n pivot rows
            (groupCopyCyclicUnit (p ^ a) n i),
          groupCopyCyclicUnit (p ^ a) n i)
    next.2.map embedding =
      List.ofFn (fun i => phase (shifted i)) ∧
    ∀ i j : Fin n,
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun x => phase x.val)
        ⟨shifted i, trivial⟩
        ⟨shifted j, trivial⟩ =
        (embedding root) ^
          primePowerGramRead next.1 i.val j.val := by
  let generator : ℕ → (⊤ : AddSubgroup A) := fun index =>
    ⟨if h : index < n + 1 then
        generatorMap
          (groupCopyCyclicUnit
            (p ^ a) (n + 1) ⟨index, h⟩)
      else 0, trivial⟩
  have hgenerator (i : Fin (n + 1)) :
      (generator i.val).val =
      generatorMap
        (groupCopyCyclicUnit
          (p ^ a) (n + 1) i) := by
    simp [generator, i.isLt]
  have hgeneratorTop (i : Fin (n + 1)) :
      generator i.val =
        ⟨generatorMap
          (groupCopyCyclicUnit
            (p ^ a) (n + 1) i), trivial⟩ := by
    exact Subtype.ext (hgenerator i)
  have hphaseRowsNat : ∀ index (hindex : index < n + 1),
      embedding phases[index] =
        phase (generator index).val := by
    intro index hindex
    simpa only [hgenerator ⟨index, hindex⟩] using
      hphaseRows ⟨index, hindex⟩
  have hgramNat : ∀ row column,
      row < n + 1 → column < n + 1 →
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun x => phase x.val)
        (generator row) (generator column) =
        (embedding root) ^
          primePowerGramRead rows row column := by
    intro row column hrow hcolumn
    simpa only [hgeneratorTop ⟨row, hrow⟩,
      hgeneratorTop ⟨column, hcolumn⟩] using
      hsourceGram ⟨row, hrow⟩ ⟨column, hcolumn⟩
  have hstate :=
    P.quadraticSchurCyclicStepProgram_semantic_state
      hphase embedding p a hp ha root hroot
      (n + 1) rows phases hrows hphases hsymm
      pivot hself generator hphaseRowsNat hgramNat
  let shifted : Fin n → A := fun i =>
    (primePowerCyclicSourceWord
      (p ^ a) n pivot generatorMap)
      (primePowerPhysicalCyclicShiftVectorHom
        p a hp ha n pivot rows
          (groupCopyCyclicUnit (p ^ a) n i),
        groupCopyCyclicUnit (p ^ a) n i)
  have hmatch (i : Fin n) :
      shifted i =
        (generator
          (((removeOneEquivOfIndex pivot).symm i).val) +
          primePowerSchurShiftValue p a hp ha
            (primePowerGramRead rows pivot.val pivot.val)
            (primePowerGramRead rows
              (((removeOneEquivOfIndex pivot).symm i).val)
              pivot.val) • generator pivot.val).val := by
    have hb := primePowerCyclicSource_shift_basis
      p a hp ha n pivot rows generatorMap i
    simpa only [shifted, hgenerator,
      AddSubgroup.coe_add, AddSubgroup.coe_nsmul] using hb
  have hmatchTop (i : Fin n) :
      (⟨shifted i, trivial⟩ : (⊤ : AddSubgroup A)) =
        generator
          (((removeOneEquivOfIndex pivot).symm i).val) +
          primePowerSchurShiftValue p a hp ha
            (primePowerGramRead rows pivot.val pivot.val)
            (primePowerGramRead rows
              (((removeOneEquivOfIndex pivot).symm i).val)
              pivot.val) • generator pivot.val := by
    exact Subtype.ext (hmatch i)
  constructor
  · calc
      ((P.quadraticSchurCyclicStepProgram
        p a hp ha root).run
          (pivot.val, (rows, phases))).2.map embedding =
          List.ofFn (fun i : Fin n =>
            phase
              (generator
                (((removeOneEquivOfIndex pivot).symm i).val) +
                primePowerSchurShiftValue p a hp ha
                  (primePowerGramRead rows pivot.val pivot.val)
                  (primePowerGramRead rows
                    (((removeOneEquivOfIndex pivot).symm i).val)
                    pivot.val) • generator pivot.val).val) := by
              simpa using hstate.1
      _ = List.ofFn (fun i : Fin n => phase (shifted i)) := by
        congr 1
        funext i
        rw [hmatch i]
  · intro i j
    have h := hstate.2 i j
    rw [hmatchTop i, hmatchTop j]
    exact h

/-- After a pair Schur step, the new phases are the source phases at the shifted generators, and
    the new Gram rows give the polarization of the phase at the shifted generators as powers of the
    root. -/
theorem Presentation.quadraticSchurPairStep_source_state
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    (phase : A → ℂ)
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun x => phase x.val))
    (embedding : P.K →+* ℂ)
    (p a n : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (hroot : (embedding root) ^ (p ^ a) = 1)
    (first second : Fin (n + 2))
    (hdistinct : first ≠ second)
    (generatorMap :
      (Fin (n + 2) → ZMod (p ^ a)) →+ A)
    (rows : List (List ℕ)) (phases : List P.K)
    (hrows : PrimePowerSquareGramWord
      (p ^ a) (n + 2) rows)
    (hphases : phases.length = n + 2)
    (hsymm : PrimePowerSymmetricGramWord rows)
    (hdet : IsUnit
      ((primePowerGramRead rows first.val first.val :
          ZMod (p ^ a)) *
        primePowerGramRead rows second.val second.val -
        (primePowerGramRead rows first.val second.val :
          ZMod (p ^ a)) *
        primePowerGramRead rows first.val second.val))
    (hphaseRows : ∀ i : Fin (n + 2),
      embedding phases[i.val] =
        phase (generatorMap
          (groupCopyCyclicUnit
            (p ^ a) (n + 2) i)))
    (hsourceGram : ∀ i j : Fin (n + 2),
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun x => phase x.val)
        ⟨generatorMap
          (groupCopyCyclicUnit
            (p ^ a) (n + 2) i), trivial⟩
        ⟨generatorMap
          (groupCopyCyclicUnit
            (p ^ a) (n + 2) j), trivial⟩ =
        (embedding root) ^
          primePowerGramRead rows i.val j.val) :
    let next := (P.quadraticSchurPairStepProgram
      p a hp ha root).run
        ((first.val, second.val), (rows, phases))
    let shifted : Fin n → A := fun i =>
      (primePowerPairSourceWord
        (p ^ a) n first second hdistinct generatorMap)
        (primePowerPhysicalPairShiftHom
          p a hp ha n first second hdistinct rows
            (groupCopyCyclicUnit (p ^ a) n i),
          groupCopyCyclicUnit (p ^ a) n i)
    next.2.map embedding =
      List.ofFn (fun i => phase (shifted i)) ∧
    ∀ i j : Fin n,
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun x => phase x.val)
        ⟨shifted i, trivial⟩
        ⟨shifted j, trivial⟩ =
        (embedding root) ^
          primePowerGramRead next.1 i.val j.val := by
  let generator : ℕ → (⊤ : AddSubgroup A) := fun index =>
    ⟨if h : index < n + 2 then
        generatorMap
          (groupCopyCyclicUnit
            (p ^ a) (n + 2) ⟨index, h⟩)
      else 0, trivial⟩
  have hgenerator (i : Fin (n + 2)) :
      (generator i.val).val =
      generatorMap
        (groupCopyCyclicUnit
          (p ^ a) (n + 2) i) := by
    simp [generator, i.isLt]
  have hgeneratorTop (i : Fin (n + 2)) :
      generator i.val =
        ⟨generatorMap
          (groupCopyCyclicUnit
            (p ^ a) (n + 2) i), trivial⟩ := by
    exact Subtype.ext (hgenerator i)
  have hphaseRowsNat : ∀ index (hindex : index < n + 2),
      embedding phases[index] =
        phase (generator index).val := by
    intro index hindex
    simpa only [hgenerator ⟨index, hindex⟩] using
      hphaseRows ⟨index, hindex⟩
  have hgramNat : ∀ row column,
      row < n + 2 → column < n + 2 →
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun x => phase x.val)
        (generator row) (generator column) =
        (embedding root) ^
          primePowerGramRead rows row column := by
    intro row column hrow hcolumn
    simpa only [hgeneratorTop ⟨row, hrow⟩,
      hgeneratorTop ⟨column, hcolumn⟩] using
      hsourceGram ⟨row, hrow⟩ ⟨column, hcolumn⟩
  have hstate :=
    P.quadraticSchurPairStepProgram_semantic_state
      hphase embedding p a hp ha root hroot
      (n + 2) rows phases hrows hphases hsymm
      first second hdistinct hdet generator
      hphaseRowsNat hgramNat
  let shifted : Fin n → A := fun i =>
    (primePowerPairSourceWord
      (p ^ a) n first second hdistinct generatorMap)
      (primePowerPhysicalPairShiftHom
        p a hp ha n first second hdistinct rows
          (groupCopyCyclicUnit (p ^ a) n i),
        groupCopyCyclicUnit (p ^ a) n i)
  have hmatch (i : Fin n) :
      shifted i =
        (let old := ((removeTwoEquivOfDistinct
            first second hdistinct).symm i).val
         let shifts := primePowerPairSchurShiftValue
           p a hp ha
           (primePowerGramRead rows first.val first.val)
           (primePowerGramRead rows first.val second.val)
           (primePowerGramRead rows second.val second.val)
           (primePowerGramRead rows old first.val)
           (primePowerGramRead rows old second.val)
         generator old +
           shifts.1 • generator first.val +
           shifts.2 • generator second.val).val := by
    have hb := primePowerPairSource_shift_basis
      p a hp ha n first second hdistinct
      rows generatorMap i
    simpa only [shifted, hgenerator,
      AddSubgroup.coe_add, AddSubgroup.coe_nsmul] using hb
  have hmatchTop (i : Fin n) :
      (⟨shifted i, trivial⟩ : (⊤ : AddSubgroup A)) =
        (let old := ((removeTwoEquivOfDistinct
            first second hdistinct).symm i).val
         let shifts := primePowerPairSchurShiftValue
           p a hp ha
           (primePowerGramRead rows first.val first.val)
           (primePowerGramRead rows first.val second.val)
           (primePowerGramRead rows second.val second.val)
           (primePowerGramRead rows old first.val)
           (primePowerGramRead rows old second.val)
         generator old +
           shifts.1 • generator first.val +
           shifts.2 • generator second.val) := by
    exact Subtype.ext (hmatch i)
  constructor
  · calc
      ((P.quadraticSchurPairStepProgram
        p a hp ha root).run
          ((first.val, second.val), (rows, phases))).2.map
            embedding =
          List.ofFn (fun i : Fin n =>
            phase
              (let old := ((removeTwoEquivOfDistinct
                  first second hdistinct).symm i).val
               let shifts := primePowerPairSchurShiftValue
                 p a hp ha
                 (primePowerGramRead rows first.val first.val)
                 (primePowerGramRead rows first.val second.val)
                 (primePowerGramRead rows second.val second.val)
                 (primePowerGramRead rows old first.val)
                 (primePowerGramRead rows old second.val)
               generator old +
                 shifts.1 • generator first.val +
                 shifts.2 • generator second.val).val) := by
              simpa using hstate.1
      _ = List.ofFn (fun i : Fin n => phase (shifted i)) := by
        congr 1
        funext i
        rw [hmatch i]
  · intro i j
    have h := hstate.2 i j
    rw [hmatchTop i, hmatchTop j]
    exact h

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
