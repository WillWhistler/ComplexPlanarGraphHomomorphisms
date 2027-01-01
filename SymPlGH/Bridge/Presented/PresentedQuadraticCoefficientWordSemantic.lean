module

public import SymPlGH.Statement.FieldQuadraticCoefficientWordProgram
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticWordSelfCross

/-!
# Semantic phase of the paid quadratic coefficient-word evaluator

The official field phase table gives a generator phase and a complete
polarization square. This bridge compares the physically indexed
self and upper-triangular cross packets with the exact quadratic
generator-word formula, including its even-order binomial terms.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core

variable {d : ℕ} (P : Presentation d)
variable {X : Type*} [AddCommGroup X]
variable {L : AddSubgroup X} {phase : L → ℂ}

/-- Every physically enumerated coefficient has an index below the
coefficient word's framed length. -/
theorem quadraticIndexedCoefficients_index_lt
    (coefficients : List ℕ) (entry : ℕ × ℕ)
    (hentry : entry ∈
      quadraticIndexedCoefficients coefficients) :
    entry.1 < coefficients.length := by
  rw [quadraticIndexedCoefficients,
    List.mapIdx_eq_ofFn] at hentry
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hentry
  exact index.isLt

/-- Appending a semantic generator to each physical indexed
coefficient gives the ordinary semantic generator word. -/
theorem quadraticIndexedCoefficients_generatorWord
    (coefficients : List ℕ) (generator : ℕ → L) :
    (quadraticIndexedCoefficients coefficients).map
        (fun entry => (generator entry.1, entry.2)) =
      coefficients.mapIdx fun index coefficient =>
        (generator index, coefficient) := by
  simp [quadraticIndexedCoefficients,
    List.mapIdx_eq_ofFn,
    List.map_ofFn, Function.comp_def]

/-- The self packets embed term by term to the semantic generator
phases and diagonal pairings. -/
theorem Presentation.quadraticWordSelfPackets_embed
    (embedding : P.K →+* ℂ)
    (coefficients : List ℕ)
    (phases : List P.K)
    (polarRows : List (List P.K))
    (generator : ℕ → L)
    (hphases : ∀ index < coefficients.length,
      embedding (phases[index]?.getD 1) =
        phase (generator index))
    (hpolar : ∀ first < coefficients.length,
      ∀ second < coefficients.length,
        embedding
          (((polarRows[first]?.getD [])[second]?).getD 1) =
          groupCopyPolarization L phase
            (generator first) (generator second)) :
    ((quadraticWordSelfPackets
      coefficients phases polarRows).map fun entry =>
        embedding
          (quadraticCyclicFieldValue P
            entry.1 entry.2)) =
      groupCopyQuadraticSelfFactors L phase
        (coefficients.mapIdx fun index coefficient =>
          (generator index, coefficient)) := by
  unfold quadraticWordSelfPackets
    quadraticIndexedCoefficients
    groupCopyQuadraticSelfFactors
  rw [List.map_map, List.mapIdx_eq_ofFn,
    List.map_ofFn, List.mapIdx_eq_ofFn,
    List.map_ofFn]
  congr 1
  funext index
  simp [quadraticCyclicFieldValue,
    hphases index.val index.isLt,
    hpolar index.val index.isLt
      index.val index.isLt]

/-- The strict-upper-triangular field packets embed term by term to
the semantic cross-polarization row. The ordered pair proof uses the
physical enumeration order, not an assumed pair catalog. -/
theorem Presentation.quadraticWordCrossPackets_embed
    (embedding : P.K →+* ℂ)
    (coefficients : List ℕ)
    (polarRows : List (List P.K))
    (generator : ℕ → L)
    (hpolar : ∀ first < coefficients.length,
      ∀ second < coefficients.length,
        embedding
          (((polarRows[first]?.getD [])[second]?).getD 1) =
          groupCopyPolarization L phase
            (generator first) (generator second)) :
    ((quadraticWordCrossPackets
      coefficients polarRows).map fun entry =>
        embedding
          (entry.1 ^ (entry.2.1 * entry.2.2))) =
      groupCopyQuadraticCrossFactors L phase
        (coefficients.mapIdx fun index coefficient =>
          (generator index, coefficient)) := by
  let indexed := quadraticIndexedCoefficients coefficients
  let pairs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (indexed.flatMap fun left =>
      indexed.map fun right => (left, right)).filter
        (fun pair => decide (pair.1.1 < pair.2.1))
  have hfield :
      ((quadraticWordCrossPackets
        coefficients polarRows).map fun entry =>
          embedding
            (entry.1 ^ (entry.2.1 * entry.2.2))) =
        pairs.map fun pair =>
          groupCopyPolarization L phase
            (generator pair.1.1)
            (generator pair.2.1) ^
              (pair.1.2 * pair.2.2) := by
    unfold quadraticWordCrossPackets
    simp only [List.map_map]
    apply List.map_congr_left
    intro pair hpair
    have hcartesian := (List.mem_filter.mp hpair).1
    obtain ⟨left, hleft, hrightPair⟩ :=
      List.mem_flatMap.mp hcartesian
    obtain ⟨right, hright, heq⟩ :=
      List.mem_map.mp hrightPair
    cases heq
    simp only [Function.comp_def, map_pow]
    exact congrArg (fun value : ℂ =>
      value ^ (left.2 * right.2))
        (hpolar left.1
          (quadraticIndexedCoefficients_index_lt
            coefficients left hleft)
          right.1
          (quadraticIndexedCoefficients_index_lt
            coefficients right hright))
  rw [hfield]
  have hsorted : indexed.Pairwise
      (fun left right => left.1 < right.1) := by
    exact pairwise_enumerated_indices coefficients
  have hpairs :
      pairs = physicalUpperPairs
        (indexed.map fun entry =>
          (entry.1, entry)) :=
    (physicalUpperPairs_withIndices_eq_filtered
      indexed).symm
  rw [hpairs,
    physicalUpperPairs_withIndices indexed hsorted]
  rw [groupCopyQuadraticCrossFactors_eq_recursivePairs]
  rw [← quadraticIndexedCoefficients_generatorWord
    coefficients generator]
  rw [recursiveUpperPairs_map]
  simp [indexed, List.map_map, Function.comp_def]

/-- The actual standard-TM2 field-word output embeds to the exact
quadratic phase of the semantic generator word. Both the generator
phase row and the complete polarization square are used; the latter
alone would lose even-order information. -/
theorem Presentation.fieldQuadraticCoefficientWordProgram_embeds
    (embedding : P.K →+* ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (modulus : ℕ)
    (coefficients : List ℕ)
    (phases : List P.K)
    (polarRows : List (List P.K))
    (generator : ℕ → L)
    (hcoefficients : ∀ value ∈ coefficients,
      value < modulus)
    (hphases : ∀ index < coefficients.length,
      embedding (phases[index]?.getD 1) =
        phase (generator index))
    (hpolar : ∀ first < coefficients.length,
      ∀ second < coefficients.length,
        embedding
          (((polarRows[first]?.getD [])[second]?).getD 1) =
          groupCopyPolarization L phase
            (generator first) (generator second)) :
    embedding
        ((P.fieldQuadraticCoefficientWordProgram modulus).run
          (coefficients, (phases, polarRows))) =
      phase
        (((coefficients.mapIdx fun index coefficient =>
          (generator index, coefficient)).map
            fun entry => entry.2 • entry.1).sum) := by
  rw [P.fieldQuadraticCoefficientWordProgram_exact
    modulus coefficients phases polarRows hcoefficients]
  rw [map_mul, map_list_prod, map_list_prod]
  simp only [List.map_map, Function.comp_def]
  rw [Presentation.quadraticWordSelfPackets_embed P
      embedding coefficients phases polarRows
      generator hphases hpolar,
    Presentation.quadraticWordCrossPackets_embed P
      embedding coefficients polarRows
      generator hpolar]
  rw [← groupCopyQuadraticGeneratorWordValue_eq_self_cross]
  exact (hphase.phase_generator_word
    (coefficients.mapIdx fun index coefficient =>
      (generator index, coefficient))).symm

/-- For a possibly redundant cyclic Smith presentation, the paid
field-word program computes the phase of every coefficient vector.
The official phase-table theorem can supply precisely the two table
agreement premises used here. -/
theorem Presentation.fieldQuadraticCoefficientWordProgram_embeds_cyclicWord
    (embedding : P.K →+* ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (modulus width : ℕ) [NeZero modulus]
    (generatorMap :
      (Fin width → ZMod modulus) →+ L)
    (phases : List P.K)
    (polarRows : List (List P.K))
    (hphases : ∀ index : Fin width,
      embedding (phases[index.val]?.getD 1) =
        phase
          (generatorMap
            (groupCopyCyclicUnit modulus width index)))
    (hpolar : ∀ first second : Fin width,
      embedding
        (((polarRows[first.val]?.getD [])[second.val]?).getD 1) =
        groupCopyPolarization L phase
          (generatorMap
            (groupCopyCyclicUnit modulus width first))
          (generatorMap
            (groupCopyCyclicUnit modulus width second)))
    (coefficients : Fin width → ZMod modulus) :
    embedding
        ((P.fieldQuadraticCoefficientWordProgram modulus).run
          ((List.ofFn fun i : Fin width =>
              (coefficients i).val),
            (phases, polarRows))) =
      phase (generatorMap coefficients) := by
  let generator : ℕ → L := fun index =>
    if h : index < width then
      generatorMap
        (groupCopyCyclicUnit modulus width ⟨index, h⟩)
    else 0
  let labels : List ℕ :=
    List.ofFn fun i : Fin width =>
      (coefficients i).val
  have hcanonical : ∀ value ∈ labels,
      value < modulus := by
    intro value hvalue
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hvalue
    exact (coefficients index).val_lt
  have hphaseRows : ∀ index < labels.length,
      embedding (phases[index]?.getD 1) =
        phase (generator index) := by
    intro index hindex
    have hlt : index < width := by
      simpa [labels] using hindex
    simpa [generator, hlt] using
      hphases ⟨index, hlt⟩
  have hpolarRows : ∀ first < labels.length,
      ∀ second < labels.length,
      embedding
        (((polarRows[first]?.getD [])[second]?).getD 1) =
        groupCopyPolarization L phase
          (generator first) (generator second) := by
    intro first hfirst second hsecond
    have hfirstLt : first < width := by
      simpa [labels] using hfirst
    have hsecondLt : second < width := by
      simpa [labels] using hsecond
    simpa [generator, hfirstLt, hsecondLt] using
      hpolar ⟨first, hfirstLt⟩
        ⟨second, hsecondLt⟩
  have hrun :=
    Presentation.fieldQuadraticCoefficientWordProgram_embeds
      P embedding hphase modulus labels phases
      polarRows generator hcanonical
      hphaseRows hpolarRows
  let word : List (L × ℕ) :=
    List.ofFn fun i : Fin width =>
      (generatorMap
        (groupCopyCyclicUnit modulus width i),
        (coefficients i).val)
  have hword :
      (labels.mapIdx fun index coefficient =>
        (generator index, coefficient)) = word := by
    simp [word, labels, generator,
      List.mapIdx_eq_ofFn]
  rw [hword] at hrun
  calc
    embedding
        ((P.fieldQuadraticCoefficientWordProgram modulus).run
          (labels, (phases, polarRows))) =
        phase ((word.map fun entry =>
          entry.2 • entry.1).sum) := hrun
    _ = groupCopyQuadraticGeneratorWordValue
        L phase word := hphase.phase_generator_word word
    _ = phase (generatorMap coefficients) := by
      exact (groupCopyGenerator_phase_word_formula
        hphase modulus width generatorMap coefficients).symm

end SymPlGH.Bridge
