module

public import SymPlGH.Core.ConjugatePolynomialFamily
public import SymPlGH.Core.ExactRationalCoordinateBox
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Ring.Action.Pointwise.Set
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.LinearAlgebra.LinearPMap

/-!
# A neighbourhood of simultaneous polynomial support

A finite family of polynomials in conjugate parameters has a
common exact sample attaining its full symbolic support. Around
that sample the support stays unchanged on an open ball.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open MvPolynomial Set
open scoped Topology

/-- A polynomial in a vector and its conjugate is continuous. -/
theorem continuous_conjugatePairPolynomial {τ : Type*} (P : MvPolynomial (τ ⊕ τ) ℂ) :
    Continuous (fun z : τ → ℂ => eval (Sum.elim z (star ∘ z)) P) := by
  apply (MvPolynomial.continuous_eval (p := P)).comp
  apply continuous_pi
  rintro (i | i)
  · exact continuous_apply i
  · exact continuous_star.comp (continuous_apply i)

/-- All polynomials in a finite family attain their symbolic support
on the same preconnected open set with a rational complex point. -/
theorem exists_open_neighbourhood_conjugatePolynomialSupport
    {τ κ : Type*} [Fintype τ] [Fintype κ] (P : κ → MvPolynomial (τ ⊕ τ) ℂ) :
    ∃ (U : Set (τ → ℂ)) (z₀ : τ → ℂ),
      IsOpen U ∧ IsPreconnected U ∧ z₀ ∈ U ∧
      z₀ ∈ Set.range (fun p : τ → ℚ × ℚ => fun t => (p t).1 + Complex.I * ((p t).2 : ℂ)) ∧
      ∀ z ∈ U, (∀ t, z t ≠ 0) ∧
        ∀ a, eval (Sum.elim z (star ∘ z)) (P a) ≠ 0 ↔ P a ≠ 0 := by
  classical
  let rat := Set.range (fun r : ℚ => (r : ℝ))
  have ratInfinite : rat.Infinite := Set.infinite_range_of_injective Rat.cast_injective
  have ratLive : (rat \ {0}).Infinite := ratInfinite.sdiff (Set.finite_singleton 0)
  let liveIndex := {a : κ // P a ≠ 0}
  let _ : Fintype liveIndex := Fintype.ofFinite liveIndex
  obtain ⟨u, v, hu, hv, evaluate⟩ :=
    exists_conjugate_box_avoiding (fun a : liveIndex => P a.val) (fun a => a.property)
      (fun _ => rat \ {0}) (fun _ => rat) (fun _ => ratLive) (fun _ => ratInfinite)
  let z₀ (t : τ) : ℂ := (u t : ℂ) + Complex.I * (v t : ℂ)
  have live₀ (t : τ) : z₀ t ≠ 0 := by
    have re : (z₀ t).re = u t := by simp [z₀, Complex.mul_re]
    intro zero
    exact (hu t).2 (by simp [← re, zero])
  have rational₀ :
      z₀ ∈ Set.range (fun p : τ → ℚ × ℚ => fun t => (p t).1 + Complex.I * ((p t).2 : ℂ)) := by
    choose a ha using (fun t => (hu t).1)
    choose b hb using hv
    refine ⟨fun t => (a t, b t), ?_⟩
    funext t
    simp only [z₀, ← ha t, ← hb t, Complex.ofReal_ratCast]
  let torus : Set (τ → ℂ) := ⋂ t : τ, {z | z t ≠ 0}
  let support : Set (τ → ℂ) :=
    ⋂ a : liveIndex, {z | eval (Sum.elim z (star ∘ z)) (P a.val) ≠ 0}
  have openTorus : IsOpen torus :=
    isOpen_iInter_of_finite (fun t => isOpen_ne.preimage (continuous_apply t))
  have openSupport : IsOpen support :=
    isOpen_iInter_of_finite (fun a => isOpen_ne.preimage (continuous_conjugatePairPolynomial (P a.val)))
  have inTorus : z₀ ∈ torus := Set.mem_iInter.mpr live₀
  have inSupport : z₀ ∈ support := Set.mem_iInter.mpr evaluate
  obtain ⟨ε, hε, contained⟩ := Metric.mem_nhds_iff.mp
    ((openTorus.inter openSupport).mem_nhds ⟨inTorus, inSupport⟩)
  refine ⟨Metric.ball z₀ ε, z₀, Metric.isOpen_ball, (convex_ball z₀ ε).isPreconnected,
    Metric.mem_ball_self hε, rational₀, ?_⟩
  intro z hz
  have all := contained hz
  refine ⟨Set.mem_iInter.mp all.1, fun a => ?_⟩
  constructor
  · intro live zero
    exact live (by rw [zero, map_zero])
  · intro live
    exact Set.mem_iInter.mp all.2 ⟨a, live⟩

end SymPlGH
