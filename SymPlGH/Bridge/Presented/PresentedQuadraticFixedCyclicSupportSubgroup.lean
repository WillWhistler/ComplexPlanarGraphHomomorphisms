module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicPrimarySource
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetTypedAffineSpan
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetZeroOffsetSpan
public import SymPlGH.Core.Finite.FiniteGroupCopyAffineSolutionKernel

/-!
# Exact additive support of a printed affine Smith coset

The Smith generator list may be redundant. Its range is nevertheless
the exact homogeneous support subgroup; translation by the printed
offset identifies that subgroup with every canonical satisfying
assignment. This is the finite-sum bridge for generic quadratic
network inputs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open FiniteNetworkCyclicSmith
open scoped Classical BigOperators

/-- Canonical typed membership in a valid affine Smith coset is
exactly translation of the printed generator range. -/
theorem cosetContains_canonical_iff_offset_range
    (modulus : ℕ) [NeZero modulus] (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (coefficients : Fin coset.1 → ZMod modulus) :
    CosetContains modulus coset
        (List.ofFn fun i : Fin coset.1 =>
          (coefficients i).val) ↔
      coefficients -
          cosetTypedVector modulus coset.1 coset.2.1 ∈
        (cosetTypedGeneratorHom modulus coset).range := by
  have hcanonical :
      ∀ value ∈
        (List.ofFn fun i : Fin coset.1 =>
          (coefficients i).val), value < modulus := by
    intro value hvalue
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hvalue
    exact ZMod.val_lt _
  rw [cosetContains_iff_typedAffineRange modulus coset
    hvalid _ (by simp) hcanonical,
    cosetTypedVector_ofFn_val]
  constructor
  · rintro ⟨word, hword⟩
    refine ⟨word, ?_⟩
    rw [hword]
    abel
  · rintro ⟨word, hword⟩
    refine ⟨word, ?_⟩
    rw [hword]
    abel

/-- A finite sum supported on the printed affine Smith coset is a
sum over its actual additive kernel. No generator independence or
division by a redundancy count is needed. -/
theorem cosetSupportedSum_eq_generatorRange_sum
    (modulus : ℕ) [NeZero modulus] (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (weight : (Fin coset.1 → ZMod modulus) → ℂ) :
    (∑ coefficients : Fin coset.1 → ZMod modulus,
      if CosetContains modulus coset
          (List.ofFn fun i : Fin coset.1 =>
            (coefficients i).val) then
        weight coefficients else 0) =
      ∑ kernel : (cosetTypedGeneratorHom modulus coset).range,
        weight
          (cosetTypedVector modulus coset.1 coset.2.1 +
            kernel.val) := by
  let base := cosetTypedVector modulus coset.1 coset.2.1
  let supported : (Fin coset.1 → ZMod modulus) → ℂ :=
    fun coefficients =>
      if CosetContains modulus coset
          (List.ofFn fun i : Fin coset.1 =>
            (coefficients i).val) then
        weight coefficients else 0
  have houtside : ∀ coefficients,
      coefficients - base ∉
        (cosetTypedGeneratorHom modulus coset).range →
        supported coefficients = 0 := by
    intro coefficients houtside
    have hnot : ¬CosetContains modulus coset
        (List.ofFn fun i : Fin coset.1 =>
          (coefficients i).val) := by
      intro hcontains
      exact houtside
        ((cosetContains_canonical_iff_offset_range
          modulus coset hvalid coefficients).mp hcontains)
    simp [supported, hnot]
  calc
    (∑ coefficients : Fin coset.1 → ZMod modulus,
      if CosetContains modulus coset
          (List.ofFn fun i : Fin coset.1 =>
            (coefficients i).val) then
        weight coefficients else 0) =
      ∑ kernel : (cosetTypedGeneratorHom modulus coset).range,
        supported (base + kernel.val) := by
        have h := groupCopySum_supportedCoset
          (cosetTypedGeneratorHom modulus coset).range
          base supported houtside
        convert h using 1
        congr 1
        ext kernel
        simp
    _ = ∑ kernel : (cosetTypedGeneratorHom modulus coset).range,
        weight (base + kernel.val) := by
      apply Finset.sum_congr rfl
      intro kernel _
      have hmem : base + kernel.val - base ∈
          (cosetTypedGeneratorHom modulus coset).range := by
        simpa only [add_sub_cancel_left] using kernel.property
      have hcontains :=
        (cosetContains_canonical_iff_offset_range
          modulus coset hvalid (base + kernel.val)).mpr hmem
      change
        (if CosetContains modulus coset
          (List.ofFn fun i : Fin coset.1 =>
            ((base + kernel.val) i).val) then
          weight (base + kernel.val) else 0) = _
      simp only [hcontains, ite_true]

end SymPlGH.Bridge
