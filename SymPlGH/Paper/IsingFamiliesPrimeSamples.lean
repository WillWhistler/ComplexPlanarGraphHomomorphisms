module

public import SymPlGH.Problem.Dressed.DressedCoreGridFrame
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The bit vectors of a block at every prime sample (Lemma 21.3)

For a nonhard reduced block, `DressedCoreGridFrame` records bit vectors on
the two sides in which every point of the torus of saturated cross relations
is an Ising product `c ∏ j, η j ^ [s j ≠ s' j]`. A monomial parametrisation of
that torus is a family of integer exponent vectors whose monomials run exactly
through the points of the torus; a prime sample is the point at a tuple of
distinct prime numbers.

* `primeSample_parameters`: at every prime sample of every monomial
  parametrisation, the number `c` is a positive rational number and every
  parameter `η j` is a positive rational number different from `1`.
* `primeSample_rationalGrid`: the prime sample is such an Ising product.
* `exists_dressedCoreGridFrame_primeSamples`: Lemma 21.3 with the conclusion at
  every prime sample: a frame and a monomial parametrisation exist, and at
  each prime sample `c` and all `η j` are positive rationals, the `η j`
  different from `1`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.IsingFamilies

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open scoped Classical BigOperators

/-- Unique factorisation: a product of integer powers of distinct primes is
`1` only if every exponent is zero. -/
theorem eq_zero_of_prod_primes_zpow_eq_one {T : Type} [Fintype T] (p : T → ℕ)
    (prime : ∀ t, (p t).Prime) (distinct : Function.Injective p) (v : T → ℤ)
    (one : ∏ t, ((p t : ℚ)) ^ v t = 1) : v = 0 := by
  funext s
  have : Fact (p s).Prime := ⟨prime s⟩
  have nonzero (t : T) : ((p t : ℚ)) ^ v t ≠ 0 :=
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr (prime t).ne_zero)
  have valuation : ∀ u : Finset T,
      padicValRat (p s) (∏ t ∈ u, ((p t : ℚ)) ^ v t) = ∑ t ∈ u, padicValRat (p s) ((p t : ℚ) ^ v t) := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a u missing ih =>
        rw [Finset.prod_insert missing, Finset.sum_insert missing,
          padicValRat.mul (nonzero a) (Finset.prod_ne_zero_iff.mpr (fun t _ => nonzero t)), ih]
  have single (t : T) : padicValRat (p s) ((p t : ℚ) ^ v t) = if t = s then v s else 0 := by
    rw [padicValRat.zpow, padicValRat.of_nat]
    split_ifs with same
    · subst same
      rw [padicValNat_self]
      simp
    · have : Fact (p t).Prime := ⟨prime t⟩
      rw [padicValNat_primes (fun h => same (distinct h).symm)]
      simp
  have total := congrArg (padicValRat (p s)) one
  rw [valuation, padicValRat.one] at total
  simp only [single, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at total
  exact total

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
local notation "Dom" => crossDomains l r

/-- The monomial point of the torus at a tuple `z` of nonzero numbers. -/
def monomialPoint {T : Type} [Fintype T] (exponent : Dom 0 × Dom 1 → T → ℤ) (z : T → Qbarˣ) :
    Dom 0 × Dom 1 → Qbarˣ :=
  fun x => ∏ t, z t ^ exponent x t

/-- A monomial parametrisation of the torus of saturated cross relations: the
monomial points are exactly the points of the torus. -/
def IsMonomialParametrisation {T : Type} [Fintype T] (exponent : Dom 0 × Dom 1 → T → ℤ) : Prop :=
  ∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N ↔ ∃ z, N = monomialPoint exponent z

/-- The tuple of a family of prime numbers, as nonzero algebraic numbers. -/
def primeTuple {T : Type} (p : T → ℕ) (prime : ∀ t, (p t).Prime) : T → Qbarˣ :=
  fun t => Units.mk0 (p t : Qbar) (Nat.cast_ne_zero.mpr (prime t).ne_zero)

/-- The entries of a prime sample are positive rational numbers. -/
theorem monomialPoint_primeTuple {T : Type} [Fintype T] (exponent : Dom 0 × Dom 1 → T → ℤ)
    (p : T → ℕ) (prime : ∀ t, (p t).Prime) (x : Dom 0 × Dom 1) :
    (monomialPoint exponent (primeTuple p prime) x : Qbar) =
      algebraMap ℚ Qbar (∏ t, ((p t : ℚ)) ^ exponent x t) := by
  simp only [monomialPoint, Units.coe_prod, Units.val_zpow_eq_zpow_val, primeTuple,
    Units.val_mk0, map_prod, map_zpow₀, map_natCast]

private theorem primeEntry_pos {T : Type} [Fintype T] (p : T → ℕ) (prime : ∀ t, (p t).Prime)
    (v : T → ℤ) : 0 < ∏ t, ((p t : ℚ)) ^ v t :=
  Finset.prod_pos fun t _ => zpow_pos (Nat.cast_pos.mpr (prime t).pos) _

private theorem cube_zero_zero {d : ℕ} (parameter : Fin d → Qbar) :
    cubeCoordinateProduct parameter (fun _ => false) (fun _ => false) = 1 := by
  simp [cubeCoordinateProduct]

private theorem cube_zero_unit {d : ℕ} (parameter : Fin d → Qbar) (j : Fin d) :
    cubeCoordinateProduct parameter (fun _ => false) (fun k => decide (k = j)) = parameter j := by
  unfold cubeCoordinateProduct
  rw [Finset.prod_eq_single j]
  · simp
  · intro k _ other
    simp [other]
  · simp

namespace GridFrame

variable {D}

/-- The bit vector of a left colour. -/
def leftBit (G : D.DressedCoreGridFrame) (x : Dom 0) : Cube G.dimension :=
  (G.leftClass (D.quotientClass x.val)).2

/-- The bit vector of a right colour. -/
def rightBit (G : D.DressedCoreGridFrame) (y : Dom 1) : Cube G.dimension :=
  (G.rightClass (D.quotientClass y.val)).2

theorem leftBit_surjective (G : D.DressedCoreGridFrame) (reduced : D.HasReducedCore)
    (a : Fin G.count) : Function.Surjective (GridFrame.leftBit G) := by
  intro s
  obtain ⟨x, hx⟩ := D.quotientClass_surjective reduced 0 (G.leftClass.symm (a, s))
  refine ⟨x, ?_⟩
  change (G.leftClass (D.quotientClass x.val)).2 = s
  rw [show D.quotientClass x.val = _ from hx, Equiv.apply_symm_apply]

theorem rightBit_surjective (G : D.DressedCoreGridFrame) (reduced : D.HasReducedCore)
    (a : Fin G.count) : Function.Surjective (GridFrame.rightBit G) := by
  intro s
  obtain ⟨y, hy⟩ := D.quotientClass_surjective reduced 1 (G.rightClass.symm (a, s))
  refine ⟨y, ?_⟩
  change (G.rightClass (D.quotientClass y.val)).2 = s
  rw [show D.quotientClass y.val = _ from hy, Equiv.apply_symm_apply]

/-- **Lemma 21.3 at every prime sample.** For every monomial parametrisation
of the torus and every tuple of distinct primes, if the prime sample is the
Ising product `c ∏ j, η j ^ [s j ≠ s' j]` in the bit vectors of the frame, then
`c` is a positive rational number and every `η j` is a positive rational number
different from `1`. -/
theorem primeSample_parameters (G : D.DressedCoreGridFrame) (reduced : D.HasReducedCore)
    (positiveLeft : 0 < l)
    {T : Type} [Fintype T] (exponent : Dom 0 × Dom 1 → T → ℤ)
    (parametrisation : IsMonomialParametrisation D exponent)
    (p : T → ℕ) (prime : ∀ t, (p t).Prime) (distinct : Function.Injective p)
    (scale : Qbar) (parameter : Fin G.dimension → Qbar)
    (grid : ∀ x y, (monomialPoint exponent (primeTuple p prime) (x, y) : Qbar) =
      scale * cubeCoordinateProduct parameter (GridFrame.leftBit G x) (GridFrame.rightBit G y)) :
    (∃ c : ℚ, 0 < c ∧ scale = algebraMap ℚ Qbar c) ∧
      ∀ j, ∃ η : ℚ, 0 < η ∧ η ≠ 1 ∧ parameter j = algebraMap ℚ Qbar η := by
  let entry (x : Dom 0 × Dom 1) : ℚ := ∏ t, ((p t : ℚ)) ^ exponent x t
  have entryPos (x : Dom 0 × Dom 1) : 0 < entry x := primeEntry_pos p prime _
  let a : Fin G.count := (G.leftClass (D.quotientClass (leftDomainEquiv l r ⟨0, positiveLeft⟩).val)).1
  obtain ⟨x₀, hx₀⟩ := GridFrame.leftBit_surjective G reduced a (fun _ => false)
  obtain ⟨y₀, hy₀⟩ := GridFrame.rightBit_surjective G reduced a (fun _ => false)
  have base : scale = algebraMap ℚ Qbar (entry (x₀, y₀)) := by
    have h := grid x₀ y₀
    rw [hx₀, hy₀, cube_zero_zero, mul_one, monomialPoint_primeTuple] at h
    exact h.symm
  have scaleLive : scale ≠ 0 := by
    rw [base]
    exact (map_ne_zero _).mpr (entryPos _).ne'
  refine ⟨⟨entry (x₀, y₀), entryPos _, base⟩, fun j => ?_⟩
  obtain ⟨y, hy⟩ := GridFrame.rightBit_surjective G reduced a (fun k => decide (k = j))
  have arm : algebraMap ℚ Qbar (entry (x₀, y)) = scale * parameter j := by
    have h := grid x₀ y
    rw [hx₀, hy, cube_zero_unit, monomialPoint_primeTuple] at h
    exact h
  have read : parameter j = algebraMap ℚ Qbar (entry (x₀, y) / entry (x₀, y₀)) := by
    rw [map_div₀, arm, ← base]
    field_simp
  refine ⟨entry (x₀, y) / entry (x₀, y₀), div_pos (entryPos _) (entryPos _), fun one => ?_, read⟩
  -- the exponents of the two entries agree, hence the entries agree at every point of the torus
  have same : ∀ t, exponent (x₀, y) t = exponent (x₀, y₀) t := by
    have quotient : ∏ t, ((p t : ℚ)) ^ (exponent (x₀, y) t - exponent (x₀, y₀) t) = 1 := by
      have split : ∏ t, ((p t : ℚ)) ^ (exponent (x₀, y) t - exponent (x₀, y₀) t) =
          entry (x₀, y) / entry (x₀, y₀) := by
        simp only [entry, ← Finset.prod_div_distrib]
        apply Finset.prod_congr rfl
        intro t _
        exact zpow_sub₀ (Nat.cast_ne_zero.mpr (prime t).ne_zero) _ _
      rw [split, one]
    intro t
    have zero := congrFun (eq_zero_of_prod_primes_zpow_eq_one p prime distinct _ quotient) t
    simpa [sub_eq_zero] using zero
  obtain ⟨z, hz⟩ := (parametrisation G.quotient).mp G.quotientRelations
  have equal : (G.quotient (x₀, y) : Qbar) = G.quotient (x₀, y₀) := by
    rw [hz]
    simp only [monomialPoint, same]
  have gridArm := G.quotientGrid x₀ y
  have gridBase := G.quotientGrid x₀ y₀
  change _ = _ * cubeCoordinateProduct _ (GridFrame.leftBit G x₀) (GridFrame.rightBit G y) at gridArm
  change _ = _ * cubeCoordinateProduct _ (GridFrame.leftBit G x₀) (GridFrame.rightBit G y₀) at gridBase
  rw [hx₀, hy, cube_zero_unit] at gridArm
  rw [hx₀, hy₀, cube_zero_zero, mul_one] at gridBase
  rw [gridArm, gridBase] at equal
  have unit : (G.parameter j : Qbar) = 1 := by
    have live : (G.scale : Qbar) ≠ 0 := G.scale.ne_zero
    calc (G.parameter j : Qbar) = G.scale * G.parameter j / G.scale := by field_simp
      _ = 1 := by rw [equal, div_self live]
  exact G.strict j (by rw [unit, one_pow])

/-- The prime sample of a monomial parametrisation is an Ising product in the
bit vectors of the frame, with a positive rational number `c` and positive
rational parameters different from `1`. -/
theorem primeSample_rationalGrid (G : D.DressedCoreGridFrame) (reduced : D.HasReducedCore)
    (positiveLeft : 0 < l)
    {T : Type} [Fintype T] (exponent : Dom 0 × Dom 1 → T → ℤ)
    (parametrisation : IsMonomialParametrisation D exponent)
    (p : T → ℕ) (prime : ∀ t, (p t).Prime) (distinct : Function.Injective p) :
    ∃ (scale : ℚ) (parameter : Fin G.dimension → ℚ),
      0 < scale ∧ (∀ i, 0 < parameter i ∧ parameter i ≠ 1) ∧
      ∀ x y, (monomialPoint exponent (primeTuple p prime) (x, y) : Qbar) =
        algebraMap ℚ Qbar scale *
          cubeCoordinateProduct (fun h => algebraMap ℚ Qbar (parameter h)) (GridFrame.leftBit G x) (GridFrame.rightBit G y) := by
  obtain ⟨c, η, form⟩ := G.dressedGrid (monomialPoint exponent (primeTuple p prime))
    ((parametrisation _).mpr ⟨_, rfl⟩)
  obtain ⟨⟨c', hc', ec⟩, params⟩ := GridFrame.primeSample_parameters G reduced positiveLeft exponent
    parametrisation p prime distinct (c : Qbar) (fun h => (η h : Qbar)) form
  choose η' hη' using params
  refine ⟨c', η', hc', fun i => ⟨(hη' i).1, (hη' i).2.1⟩, fun x y => ?_⟩
  rw [form x y, ec]
  congr 2
  funext h
  exact (hη' h).2.2

end GridFrame

/-- **Lemma 21.3, with the last assertion at every prime sample.** For a
nonhard reduced block with an invertible quotient there are a frame of bit
vectors and a monomial parametrisation of the torus such that, at every tuple
of distinct primes, the prime sample is `c ∏ j, η j ^ [s j ≠ s' j]` with `c` and
all `η j` positive rational numbers and the `η j` different from `1`; and in any
such expression of the prime sample, `c` and the `η j` are of this kind. -/
theorem exists_dressedCoreGridFrame_primeSamples
    (positiveLeft : 0 < l) (positiveRight : 0 < r)
    {shore : Fin 2} (large : 1 < Fintype.card (Dom shore))
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) :
    ∃ (G : D.DressedCoreGridFrame) (g : ℕ) (exponent : Dom 0 × Dom 1 → Fin g → ℤ),
      IsMonomialParametrisation D exponent ∧
      ∀ (p : Fin g → ℕ) (prime : ∀ t, (p t).Prime), Function.Injective p →
        (∃ (scale : ℚ) (parameter : Fin G.dimension → ℚ),
          0 < scale ∧ (∀ i, 0 < parameter i ∧ parameter i ≠ 1) ∧
          ∀ x y, (monomialPoint exponent (primeTuple p prime) (x, y) : Qbar) =
            algebraMap ℚ Qbar scale *
              cubeCoordinateProduct (fun h => algebraMap ℚ Qbar (parameter h)) (GridFrame.leftBit G x) (GridFrame.rightBit G y)) ∧
        ∀ (scale : Qbar) (parameter : Fin G.dimension → Qbar),
          (∀ x y, (monomialPoint exponent (primeTuple p prime) (x, y) : Qbar) =
            scale * cubeCoordinateProduct parameter (GridFrame.leftBit G x) (GridFrame.rightBit G y)) →
          (∃ c : ℚ, 0 < c ∧ scale = algebraMap ℚ Qbar c) ∧
            ∀ j, ∃ η : ℚ, 0 < η ∧ η ≠ 1 ∧ parameter j = algebraMap ℚ Qbar η := by
  obtain ⟨G⟩ := D.nonempty_dressedCoreGridFrame positiveLeft positiveRight large reduced zeroFree
    invertible notHard
  obtain ⟨g, _, _, _, left, right, base, parameter, complete⟩ :=
    D.exists_actualCrossLaurentExponents positiveLeft positiveRight reduced zeroFree notHard
  let E := pureGridLaurentExponent left right base parameter
  let exponent : Dom 0 × Dom 1 → Fin g → ℤ := fun x =>
    E ((leftDomainEquiv l r).symm x.1) ((rightDomainEquiv l r).symm x.2)
  have dresser (z : Fin g → Qbarˣ) : laurentDresser E z = monomialPoint exponent z := rfl
  have parametrisation : IsMonomialParametrisation D exponent := fun N =>
    (complete N).trans (exists_congr fun z => by rw [dresser])
  refine ⟨G, g, exponent, parametrisation, fun p prime distinct => ⟨?_, ?_⟩⟩
  · exact GridFrame.primeSample_rationalGrid G reduced positiveLeft exponent parametrisation p prime distinct
  · exact fun scale param grid => GridFrame.primeSample_parameters G reduced positiveLeft exponent
      parametrisation p prime distinct scale param grid

end SymPlGH.Paper.IsingFamilies
