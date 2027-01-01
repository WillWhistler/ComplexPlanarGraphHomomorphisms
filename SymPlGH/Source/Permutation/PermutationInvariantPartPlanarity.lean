module

public import SymPlGH.Source.Permutation.PermutationInvariantPartition
public import SymPlGH.Source.Permutation.PermutationEulerBound
public import SymPlGH.Source.FinitePairing
public import SymPlGH.Source.GeneratedComponentEulerSurgery
public import SymPlGH.Source.GeneratedComponentEulerIsomorphism

/-!
# Planarity of an invariant whole-component restriction

The Euler measure of a two-permutation map is the neutral Euler
potential plus half the number of darts. An invariant partition
splits this measure additively. Since each part has nonnegative Euler
measure, zero measure of the whole system passes to both parts.
This is independent of any selected-vertex marked-face condition.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem

open Permutation
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Twice the genus of a finite map system with fixed-point-free
involutive right pairing. The expression itself is defined for any
two permutations. -/
noncomputable def planarEulerMeasure (system : PermutationSystem α) : ℤ :=
  system.eulerPotential + (Fintype.card α / 2 : ℕ)

omit [Fintype α] [DecidableEq α] in
/-- The integer Euler measure is independent of the finite
enumeration and decidable equality used to compute orbit counts. -/
theorem planarEulerMeasure_eq_of_instances
    (system : PermutationSystem α)
    (firstFintype secondFintype : Fintype α)
    (firstDecidable secondDecidable : DecidableEq α) :
    @planarEulerMeasure α firstFintype firstDecidable system =
      @planarEulerMeasure α secondFintype secondDecidable system := by
  have hleft :
      @Permutation.orbitCount α firstFintype firstDecidable system.left =
        @Permutation.orbitCount α secondFintype secondDecidable system.left := by
    exact (@Permutation.card_orbitQuotient α firstFintype firstDecidable
      system.left).symm.trans
      (@Permutation.card_orbitQuotient α secondFintype secondDecidable
        system.left)
  have hface :
      @Permutation.orbitCount α firstFintype firstDecidable
          (system.left * system.right) =
        @Permutation.orbitCount α secondFintype secondDecidable
          (system.left * system.right) := by
    exact (@Permutation.card_orbitQuotient α firstFintype firstDecidable
      (system.left * system.right)).symm.trans
      (@Permutation.card_orbitQuotient α secondFintype secondDecidable
        (system.left * system.right))
  have hcard : @Fintype.card α firstFintype =
      @Fintype.card α secondFintype :=
    @Fintype.card_congr α α firstFintype secondFintype (Equiv.refl α)
  unfold planarEulerMeasure PermutationSystem.eulerPotential
  rw [hleft, hface, hcard]

/-- The planar Euler measure of a system with a fixed-point-free involutive pairing is nonnegative. -/
theorem planarEulerMeasure_nonnegative
    [LinearOrder α]
    (system : PermutationSystem α)
    (hinvolutive : Function.Involutive system.right)
    (hfixed : ∀ point, system.right point ≠ point) :
    0 ≤ system.planarEulerMeasure := by
  have hmul : system.right * system.right = 1 := by
    ext point
    exact hinvolutive point
  have hsupport : system.right.supportFinset = Finset.univ := by
    ext point
    simp [Equiv.Perm.mem_supportFinset_iff, hfixed point]
  have hbound := euler_orbit_bound system.left system.right hmul
  rw [hsupport, Finset.card_univ] at hbound
  have hcomponent :
      (eulerComponentSystem system.left system.right).componentCount =
      system.componentCount := rfl
  rw [hcomponent] at hbound
  obtain ⟨half, hcard⟩ :=
    FinitePairing.even_card_of_involutive_fixedPointFree
      system.right hinvolutive hfixed
  unfold planarEulerMeasure eulerPotential
  omega

/-- The Euler measure splits over an invariant predicate and its complement. -/
theorem invariantPart_planarEulerMeasure_add
    [LinearOrder α]
    (system : PermutationSystem α)
    (predicate : α → Prop)
    (hleft : ∀ x, predicate (system.left x) ↔ predicate x)
    (hright : ∀ x, predicate (system.right x) ↔ predicate x)
    (hinvolutive : Function.Involutive system.right)
    (hfixed : ∀ point, system.right point ≠ point) :
    system.planarEulerMeasure =
      (system.invariantPart predicate hleft hright).planarEulerMeasure +
      (system.invariantPart (fun x => ¬predicate x)
        (fun x => not_congr (hleft x))
        (fun x => not_congr (hright x))).planarEulerMeasure := by
  let selected := system.invariantPart predicate hleft hright
  let complement := system.invariantPart (fun x => ¬predicate x)
    (fun x => not_congr (hleft x))
    (fun x => not_congr (hright x))
  have hselectedInvol : Function.Involutive selected.right := by
    intro point
    apply Subtype.ext
    change system.right (system.right point.1) = point.1
    exact hinvolutive point.1
  have hcomplementInvol : Function.Involutive complement.right := by
    intro point
    apply Subtype.ext
    change system.right (system.right point.1) = point.1
    exact hinvolutive point.1
  have hselectedFixed : ∀ point, selected.right point ≠ point := by
    intro point heq
    apply hfixed point.1
    exact congrArg Subtype.val heq
  have hcomplementFixed : ∀ point, complement.right point ≠ point := by
    intro point heq
    apply hfixed point.1
    exact congrArg Subtype.val heq
  obtain ⟨selectedHalf, hselectedEven⟩ :=
    FinitePairing.even_card_of_involutive_fixedPointFree
      selected.right hselectedInvol hselectedFixed
  obtain ⟨complementHalf, hcomplementEven⟩ :=
    FinitePairing.even_card_of_involutive_fixedPointFree
      complement.right hcomplementInvol hcomplementFixed
  have hcard : Fintype.card α =
      Fintype.card {x // predicate x} +
      Fintype.card {x // ¬predicate x} := by
    have h := Fintype.card_congr (Equiv.sumCompl predicate)
    simpa only [Fintype.card_sum] using h.symm
  have hpotential : system.eulerPotential =
      selected.eulerPotential + complement.eulerPotential := by
    have hiso := (system.invariantPartitionIsomorphism
      predicate hleft hright).eulerPotential_eq
    rw [eulerPotential_sum] at hiso
    exact hiso.symm
  change system.eulerPotential + (Fintype.card α / 2 : ℕ) =
    (selected.eulerPotential +
      (Fintype.card {x // predicate x} / 2 : ℕ)) +
    (complement.eulerPotential +
      (Fintype.card {x // ¬predicate x} / 2 : ℕ))
  rw [hpotential]
  omega

/-- An invariant part of a system of planar Euler measure zero has planar Euler measure zero. -/
theorem invariantPart_planarEulerMeasure_zero
    [LinearOrder α]
    (system : PermutationSystem α)
    (predicate : α → Prop)
    (hleft : ∀ x, predicate (system.left x) ↔ predicate x)
    (hright : ∀ x, predicate (system.right x) ↔ predicate x)
    (hinvolutive : Function.Involutive system.right)
    (hfixed : ∀ point, system.right point ≠ point)
    (hzero : system.planarEulerMeasure = 0) :
    (system.invariantPart predicate hleft hright).planarEulerMeasure = 0 := by
  have hsum := system.invariantPart_planarEulerMeasure_add
    predicate hleft hright hinvolutive hfixed
  have hnonnegative :=
    (system.invariantPart predicate hleft hright).planarEulerMeasure_nonnegative
      (by
        intro point
        apply Subtype.ext
        exact hinvolutive point.1)
      (by
        intro point heq
        exact hfixed point.1 (congrArg Subtype.val heq))
  have hcomplementNonnegative :=
    (system.invariantPart (fun x => ¬predicate x)
      (fun x => not_congr (hleft x))
      (fun x => not_congr (hright x))).planarEulerMeasure_nonnegative
      (by
        intro point
        apply Subtype.ext
        exact hinvolutive point.1)
      (by
        intro point heq
        exact hfixed point.1 (congrArg Subtype.val heq))
  rw [hzero] at hsum
  omega

end SymPlGH.Source.PermutationSystem
