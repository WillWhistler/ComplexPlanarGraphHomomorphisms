module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnInverseReplaySurjective
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotTraceSolutionFold
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotTraceSize
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseZeroSeed
public import Mathlib.Data.Fintype.Card

/-!
# Cardinality transport through the source-paid Smith column replay

Every recorded swap or shear is a surjection on fixed-width canonical
label words. Since that carrier is finite, the whole physical replay
transcript is a bijection. The trace's pointwise solution equivalence
therefore preserves the number of solutions, including when the
original coefficient presentation has redundant columns.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.TM2ThreadedListFold
open scoped Classical

/-- The recorded column transcript is a permutation of all canonical
coefficient words at the fixed width. -/
noncomputable def inverseColumnReplayCanonicalEquiv
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (entries : List DensePivotReplayEntry)
    (hentries : ∀ entry ∈ entries,
      InverseColumnReplayEntryValid coset.1 entry) :
    CanonicalLabelWord modulus coset.1 ≃
      CanonicalLabelWord modulus coset.1 := by
  classical
  letI : Fintype (CanonicalLabelWord modulus coset.1) :=
    Fintype.ofEquiv (Fin coset.1 → Fin modulus)
      (canonicalLabelWordEquiv modulus coset.1)
  let replay : CanonicalLabelWord modulus coset.1 →
      CanonicalLabelWord modulus coset.1 := fun word =>
    ⟨stateAfter
      (fun pair : List ℕ × DensePivotReplayEntry =>
        inverseColumnReplayLabelStep modulus pair.1 pair.2)
      word.val entries,
      inverseColumnReplayLabels_valid modulus coset hvalid
        word.val word.property.1 word.property.2 entries
          hentries⟩
  have hsurj : Function.Surjective replay := by
    intro output
    obtain ⟨prior, hlength, hbound, hrun⟩ :=
      inverseColumnReplayLabels_surjective
        modulus coset.1 hvalid.1 entries hentries
        output.val output.property.1 output.property.2
    refine ⟨⟨prior, hlength, hbound⟩, ?_⟩
    apply Subtype.ext
    exact hrun
  exact Equiv.ofBijective replay
    ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- The replay equivalence acts by replaying the column operations. -/
@[simp] theorem inverseColumnReplayCanonicalEquiv_apply
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (entries : List DensePivotReplayEntry)
    (hentries : ∀ entry ∈ entries,
      InverseColumnReplayEntryValid coset.1 entry)
    (word : CanonicalLabelWord modulus coset.1) :
    (inverseColumnReplayCanonicalEquiv modulus coset
      hvalid entries hentries word).val =
      stateAfter
        (fun pair : List ℕ × DensePivotReplayEntry =>
          inverseColumnReplayLabelStep modulus pair.1 pair.2)
        word.val entries := rfl

/-- A pointwise solution equivalence along a canonical replay
permutation induces an equivalence of the finite solution sets. -/
noncomputable def inverseColumnReplaySolutionEquiv
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (entries : List DensePivotReplayEntry)
    (hentries : ∀ entry ∈ entries,
      InverseColumnReplayEntryValid coset.1 entry)
    (before after : List ℕ → Prop)
    (hsolution : ∀ word : CanonicalLabelWord modulus coset.1,
      before word.val ↔
        after (stateAfter
          (fun pair : List ℕ × DensePivotReplayEntry =>
            inverseColumnReplayLabelStep modulus pair.1 pair.2)
          word.val entries)) :
    {word : CanonicalLabelWord modulus coset.1 //
      before word.val} ≃
    {word : CanonicalLabelWord modulus coset.1 //
      after word.val} := by
  let replay := inverseColumnReplayCanonicalEquiv
    modulus coset hvalid entries hentries
  let hiff (word : CanonicalLabelWord modulus coset.1) :
      before word.val ↔ after (replay word).val := by
    simpa [replay] using hsolution word
  refine {
    toFun := fun word => ⟨replay word.val,
      (hiff word.val).mp word.property⟩
    invFun := fun word => ⟨replay.symm word.val,
      (hiff (replay.symm word.val)).mpr (by
        simpa using word.property)⟩
    left_inv := ?_
    right_inv := ?_
  }
  · intro word
    apply Subtype.ext
    exact replay.symm_apply_apply word.val
  · intro word
    apply Subtype.ext
    exact replay.apply_symm_apply word.val

/-- The actual source-paid zero-seed Smith trace induces an
equivalence between transformed and original canonical solutions. -/
noncomputable def denseZeroSeedTraceSolutionEquiv
    (p exponent : ℕ) (hp : p.Prime)
    (hexponent : 0 < exponent)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system) :
    let seed : CosetWord :=
      (system.1, (List.replicate system.1 0, []))
    let transformed :=
      ((densePivotTraceFoldProgram p exponent).run
        (system, seed)).1.2.1
    {word : CanonicalLabelWord
      (p ^ exponent) system.1 //
        DenseSystemSolution (p ^ exponent)
          transformed word.val} ≃
    {word : CanonicalLabelWord
      (p ^ exponent) system.1 //
        DenseSystemSolution (p ^ exponent)
          system word.val} := by
  let seed : CosetWord :=
    (system.1, (List.replicate system.1 0, []))
  have hseed : CosetValid (p ^ exponent) seed := by
    simpa [seed, denseZeroSeedCosetProgram_run] using
      (denseZeroSeedCosetProgram_valid
        (p ^ exponent) system
          (pow_pos hp.pos exponent)).2
  let trace := (densePivotTraceFoldProgram p exponent).run
    (system, seed)
  have hentries : ∀ entry ∈ trace.2,
      InverseColumnReplayEntryValid seed.1 entry := by
    exact densePivotTraceFoldProgram_entries_valid
      p exponent system seed hp hexponent hvalid
        hseed rfl
  have hsolution : ∀ word : CanonicalLabelWord
      (p ^ exponent) seed.1,
      DenseSystemSolution (p ^ exponent)
          trace.1.2.1 word.val ↔
        DenseSystemSolution (p ^ exponent) system
          (stateAfter
            (fun pair : List ℕ × DensePivotReplayEntry =>
              inverseColumnReplayLabelStep
                (p ^ exponent) pair.1 pair.2)
            word.val trace.2) := by
    intro word
    exact densePivotTraceFoldProgram_solution_iff
      p exponent system seed hp hexponent hvalid
      hseed rfl word.val word.property.1 word.property.2
  simpa only [seed] using
    inverseColumnReplaySolutionEquiv
      (p ^ exponent) seed hseed trace.2 hentries
      (DenseSystemSolution (p ^ exponent) trace.1.2.1)
      (DenseSystemSolution (p ^ exponent) system)
      hsolution

/-- The paid trace therefore preserves the exact number of
canonical solutions. -/
theorem denseZeroSeedTrace_solution_card_eq
    (p exponent : ℕ) (hp : p.Prime)
    (hexponent : 0 < exponent)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system) :
    let seed : CosetWord :=
      (system.1, (List.replicate system.1 0, []))
    let transformed :=
      ((densePivotTraceFoldProgram p exponent).run
        (system, seed)).1.2.1
    Nat.card {word : CanonicalLabelWord
      (p ^ exponent) system.1 //
        DenseSystemSolution (p ^ exponent)
          transformed word.val} =
    Nat.card {word : CanonicalLabelWord
      (p ^ exponent) system.1 //
        DenseSystemSolution (p ^ exponent)
          system word.val} :=
  Nat.card_congr
    (denseZeroSeedTraceSolutionEquiv
      p exponent hp hexponent system hvalid)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
