module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.CharZero
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.TypeStar

/-!
# The diagonal square of the current product

The own passage moves a coordinate diagonal from the left rail
to the right rail. Applying this equation to two currents and
cancelling the product's right chart gives the product square.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix

variable {I U V W : Type*} [Fintype I]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Two consecutive own passages move the original diagonal
through the normalized product on the whole pair of inputs. -/
theorem currentProduct_ownBlock
    (δ : I → Matrix I I ℂ)
    (J₁ : U →ₗ[ℂ] Matrix I I ℂ) (J₂ : V →ₗ[ℂ] Matrix I I ℂ) (J₃ : W →ₗ[ℂ] Matrix I I ℂ)
    (p₁ : I → I → U →ₗ[ℂ] U) (p₂ : I → I → V →ₗ[ℂ] V) (p₃ : I → I → W →ₗ[ℂ] W)
    (multiply : U →ₗ[ℂ] V →ₗ[ℂ] W) (s : ℂ)
    (product : ∀ u v, J₃ (multiply u v) = s • (J₁ u * J₂ v))
    (first : ∀ x u, δ x * J₁ u = ∑ t, J₁ (p₁ t x u) * δ t)
    (second : ∀ t v, δ t * J₂ v = ∑ z, J₂ (p₂ z t v) * δ z)
    (out : ∀ x w, δ x * J₃ w = ∑ z, J₃ (p₃ z x w) * δ z)
    (faithful : Function.Injective (fun a : I → W => ∑ z, J₃ (a z) * δ z))
    (x z : I) (u : U) (v : V) :
    p₃ z x (multiply u v) = ∑ t, multiply (p₁ t x u) (p₂ z t v) := by
  suffices h : (fun y => p₃ y x (multiply u v)) =
      (fun y => ∑ t, multiply (p₁ t x u) (p₂ y t v)) from congrFun h z
  apply faithful
  change (∑ z, J₃ (p₃ z x (multiply u v)) * δ z) =
    ∑ z, J₃ (∑ t, multiply (p₁ t x u) (p₂ z t v)) * δ z
  calc
    _ = δ x * J₃ (multiply u v) := (out x _).symm
    _ = s • ((δ x * J₁ u) * J₂ v) := by rw [product, Matrix.mul_smul, Matrix.mul_assoc]
    _ = s • ∑ t, J₁ (p₁ t x u) * (δ t * J₂ v) := by
      rw [first]
      simp only [Matrix.sum_mul, Matrix.mul_assoc]
    _ = ∑ t, ∑ z, J₃ (multiply (p₁ t x u) (p₂ z t v)) * δ z := by
      simp only [second, Matrix.mul_sum, ← Finset.smul_sum, product, Matrix.smul_mul,
        Matrix.mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [map_sum, Matrix.sum_mul]

end SymPlGH.TwoSorted
