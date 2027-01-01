module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAffineClass
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPolynomialClass
public import SymPlGH.Core.Boolean.BooleanModFourSelectedPortExpansion
public import Mathlib.Algebra.Module.Pi
public import SymPlGH.Util.SharedFacts

/-!
# Converting affine parity phases to Cai–Fu polynomial phases

The affine-form presentation of a Boolean phase is a quadratic function
on the Boolean vector space. Its values on coordinate vectors supply the
unary coefficients; its polar form on pairs of coordinate vectors supplies
the even mixed coefficients. This gives the exact Definition 2.9
polynomial for each Definition 2.10 affine-form list.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

local instance (priority := high) affineParityPolynomialAdd (n : ℕ) :
    AddCommMonoid (Fin n → ZMod 2) :=
  (Pi.addCommGroup : AddCommGroup (Fin n → ZMod 2)).toAddCommMonoid
local instance (priority := high) affineParityPolynomialModule (n : ℕ) :
    Module (ZMod 2) (Fin n → ZMod 2) :=
  Pi.Function.module (Fin n) (ZMod 2) (ZMod 2)

private theorem affine_strict_pair_range_sum {n : ℕ}
    (f : ℕ → ℕ → ZMod 4) :
    (∑ second ∈ Finset.range n,
      ∑ first ∈ Finset.range second, f first second) =
      ∑ pair ∈ affinePolynomialPairs n,
        f pair.1.val pair.2.val := by
  have hsplit :
      (∑ source ∈ (Finset.range n).sigma
          (fun second => Finset.range second),
          f source.2 source.1) =
      (∑ second ∈ Finset.range n,
        ∑ first ∈ Finset.range second, f first second) := by
    rw [Finset.sum_sigma]
  rw [← hsplit]
  apply Finset.sum_bij
    (fun source hsource =>
      let h := Finset.mem_sigma.mp hsource
      (⟨source.2, lt_trans (Finset.mem_range.mp h.2)
        (Finset.mem_range.mp h.1)⟩,
        ⟨source.1, Finset.mem_range.mp h.1⟩))
  · intro source hsource
    obtain ⟨hsecond, hfirst⟩ := Finset.mem_sigma.mp hsource
    simp only [affinePolynomialPairs, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Finset.mem_range.mp hfirst
  · intro first hfirst second hsecond heq
    cases first with
    | mk firstIndex firstValue =>
      cases second with
      | mk secondIndex secondValue =>
        cases heq
        rfl
  · intro pair hpair
    refine ⟨⟨pair.2.val, pair.1.val⟩, ?_, ?_⟩
    · apply Finset.mem_sigma.mpr
      constructor
      · exact Finset.mem_range.mpr pair.2.isLt
      · exact Finset.mem_range.mpr (Finset.mem_filter.mp hpair).2
    · apply Prod.ext <;> apply Fin.ext <;> rfl
  · intro source hsource
    rfl

private alias affineZModTwo_zero_or_one := SymPlGH.Shared.booleanBit_zero_or_one

private theorem affineBoolVector_selected {n : ℕ}
    (x : Fin n → ZMod 2) :
    (fun port => if decide (x port = 1) then (1 : ZMod 2) else 0) = x := by
  funext port
  rcases affineZModTwo_zero_or_one (x port) with hzero | hone
  · rw [hzero]
    norm_num
  · rw [hone]
    norm_num

private theorem affineSelectedPort_unary
    {n : ℕ} {C : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2)}
    (Q : BooleanModFourQuadratic C) (x : Fin n → ZMod 2)
    (port : Fin n) :
    Q (selectedPortVector (fun i => decide (x i = 1)) port.val) =
      Q (Pi.single port 1) * z4OfF2 (x port) := by
  by_cases hone : x port = 1
  · simp [selectedPortVector, hone]
  · have hzero : x port = 0 :=
      (affineZModTwo_zero_or_one (x port)).resolve_right hone
    simp [selectedPortVector, hzero]
    exact Q.map_zero

private theorem affineSelectedPort_cross
    {n : ℕ} (C : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2))
    (x : Fin n → ZMod 2) (first second : Fin n) :
    C (selectedPortVector (fun i => decide (x i = 1)) first.val)
      (selectedPortVector (fun i => decide (x i = 1)) second.val) =
      C (Pi.single first 1) (Pi.single second 1) *
        x first * x second := by
  by_cases hfirst : x first = 1 <;>
    by_cases hsecond : x second = 1
  · simp [selectedPortVector, hfirst, hsecond]
  · have hzero : x second = 0 :=
      (affineZModTwo_zero_or_one (x second)).resolve_right hsecond
    simp [selectedPortVector, hfirst, hzero]
  · have hzero : x first = 0 :=
      (affineZModTwo_zero_or_one (x first)).resolve_right hfirst
    simp [selectedPortVector, hsecond, hzero]
  · have hzeroFirst : x first = 0 :=
      (affineZModTwo_zero_or_one (x first)).resolve_right hfirst
    have hzeroSecond : x second = 0 :=
      (affineZModTwo_zero_or_one (x second)).resolve_right hsecond
    simp [selectedPortVector, hzeroFirst, hzeroSecond]

/-- Polynomial coefficients extracted from an affine parity phase.
The cross coefficient is a Boolean polar value, hence its printed
mod-four coefficient is automatically even. -/
noncomputable def affineCoefficientPolynomial {n : ℕ}
    (terms : List (AffineParityCoefficientTerm n)) :
    CaiFuAffinePolynomial n where
  constant := affineCoefficientOffsetExponent terms
  unary index := affineCoefficientPhase terms (Pi.single index 1)
  cross first second :=
    affineCoefficientPhasePolar terms
      (Pi.single first 1) (Pi.single second 1)

/-- The unary and mixed coefficients of any Boolean mod-four
quadratic in its standard coordinate basis. -/
theorem BooleanModFourQuadratic.coordinateExpansion
    {n : ℕ} {C : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2)}
    (Q : BooleanModFourQuadratic C) (x : Fin n → ZMod 2) :
    Q x = (∑ port : Fin n, Q (Pi.single port 1) * z4OfF2 (x port)) +
      ∑ pair ∈ affinePolynomialPairs n,
        evenLift (C (Pi.single pair.1 1) (Pi.single pair.2 1) * x pair.1 * x pair.2) := by
  let selected : Fin n → Bool := fun port => decide (x port = 1)
  have hquad := Q.selected_port_expansion selected
  rw [affineBoolVector_selected x] at hquad
  have hunary :
      (∑ p ∈ Finset.range n, Q (selectedPortVector selected p)) =
        ∑ port : Fin n,
          Q (Pi.single port 1) * z4OfF2 (x port) := by
    apply Finset.sum_bij
      (fun p hp => (⟨p, Finset.mem_range.mp hp⟩ : Fin n))
    · intro p hp
      exact Finset.mem_univ _
    · intro p hp q hq heq
      exact Fin.ext_iff.mp heq
    · intro port _
      exact ⟨port.val, Finset.mem_range.mpr port.isLt,
        Fin.ext rfl⟩
    · intro p hp
      simpa [selected] using
        affineSelectedPort_unary Q x ⟨p, Finset.mem_range.mp hp⟩
  have hpairs :
      (∑ q ∈ Finset.range n,
        ∑ p ∈ Finset.range q,
          evenLift (C (selectedPortVector selected p)
            (selectedPortVector selected q))) =
        ∑ pair ∈ affinePolynomialPairs n,
          evenLift (C (Pi.single pair.1 1)
            (Pi.single pair.2 1) * x pair.1 * x pair.2) := by
    have hsum := affine_strict_pair_range_sum (n := n)
      (fun p q =>
        evenLift (C (selectedPortVector selected p)
          (selectedPortVector selected q)))
    rw [hsum]
    apply Finset.sum_congr rfl
    intro pair hpair
    exact congrArg evenLift
      (affineSelectedPort_cross C x pair.1 pair.2)
  rw [hunary, hpairs] at hquad
  exact hquad

/-- Exact equality of the affine-term exponent and its extracted
multilinear polynomial, at every Boolean vector. -/
theorem affineCoefficientPolynomial_rawExponent
    {n : ℕ} (terms : List (AffineParityCoefficientTerm n))
    (x : Fin n → ZMod 2) :
    (affineCoefficientPolynomial terms).rawExponent x =
      affineCoefficientRawExponent terms x := by
  let Q := affineCoefficientPhase terms
  let C := affineCoefficientPhasePolar terms
  rw [affineCoefficientRawExponent_eq]
  unfold affineCoefficientPolynomial CaiFuAffinePolynomial.rawExponent
  change affineCoefficientOffsetExponent terms +
      ((∑ port : Fin n,
        Q (Pi.single port 1) * z4OfF2 (x port)) +
      ∑ pair ∈ affinePolynomialPairs n,
        evenLift (C (Pi.single pair.1 1)
          (Pi.single pair.2 1) * x pair.1 * x pair.2)) =
      affineCoefficientOffsetExponent terms + Q x
  rw [Q.coordinateExpansion x]

end SymPlGH.Core

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

end SymPlGH.Bridge
