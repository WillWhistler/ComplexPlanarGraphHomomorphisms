module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Basic.Complex.Basic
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
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# The two partial contractions at the copied pin from the unit cuts (Lemma 15.17)

Lemma 15.17 (the two position maps at the end cut).

At one pin, let `E` be the row block of the embedding of the comparison code, `R` the block of the reading of its
projection, `D` the block of the reading of a unit leg `d` (`d₁ x = x ⊗ η` or `d₂ x = η ⊗ x`), `I₀` the block of the
inclusion of the vacuum letters, `E₀` the row block of the embedding of the centre code, and `f` the reading of the
position map `J_cut ∘ d ∘ ι ∘ e_Z` between the codes. The cut range absorbs its projection (`Eᴴ R = Eᴴ`), the unit cut
moves the cut through the leg onto the vacuum loop (`R D = D Π`, with `Π = I₀ E₀ E₀ᴴ I₀ᴴ` the vacuum centre
projection), and the pin block of the reading of the position map is `Eᴴ R D I₀ (E₀ E₀ᴴ) = f E₀ᴴ`. Then
`Dᴴ E = V fᴴ` with `V = I₀ E₀` (`pinRow_of_cut`), and the same holds for any leg `D'` that agrees with `D` on the rows
of `E` (`pinRow_of_cut_compressed`). For the two legs with one `V` this is the pair `h1`, `h2` of the right inclusion
leaves (`pinRows_of_cuts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix

variable {A J K W Z : Type} [Fintype A] [Fintype K] [Fintype W] [Fintype Z]

/-- **The partial contraction of the cut range at a pin against a unit leg**: from the
absorption `Eᴴ R = Eᴴ`, the unit cut `R D = D Pv` with `Pv = I₀ E₀ E₀ᴴ I₀ᴴ`, and the pin block
`Eᴴ R D I₀ (E₀ E₀ᴴ) = f E₀ᴴ` of the position map, `Dᴴ E = (I₀ E₀) fᴴ`. -/
theorem pinRow_of_cut (E : Matrix A J ℂ) (R : Matrix A A ℂ) (D : Matrix A K ℂ) (Pv : Matrix K K ℂ)
    (I₀ : Matrix K W ℂ) (E₀ : Matrix W Z ℂ) (f : Matrix J Z ℂ)
    (hR : Eᴴ * R = Eᴴ) (hcut : R * D = D * Pv) (hPv : Pv = I₀ * (E₀ * E₀ᴴ) * I₀ᴴ)
    (hG : Eᴴ * R * D * I₀ * (E₀ * E₀ᴴ) = f * E₀ᴴ) :
    Dᴴ * E = (I₀ * E₀) * fᴴ := by
  have hPvh : Pvᴴ = Pv := by
    rw [hPv]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hz : Eᴴ * D = Eᴴ * D * Pv := by
    rw [Matrix.mul_assoc, ← hcut, ← Matrix.mul_assoc, hR]
  have hz' : Dᴴ * E = Pv * (Dᴴ * E) := by
    have e := congrArg conjTranspose hz
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hPvh] at e
    exact e
  have hG' : Eᴴ * D * I₀ * (E₀ * E₀ᴴ) = f * E₀ᴴ := by
    rw [← hG, hR]
  have hGa : E₀ * E₀ᴴ * I₀ᴴ * (Dᴴ * E) = E₀ * fᴴ := by
    have e := congrArg conjTranspose hG'
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] at e
    simpa only [Matrix.mul_assoc] using e
  rw [hz', hPv]
  calc I₀ * (E₀ * E₀ᴴ) * I₀ᴴ * (Dᴴ * E) = I₀ * (E₀ * E₀ᴴ * I₀ᴴ * (Dᴴ * E)) := by
        simp only [Matrix.mul_assoc]
    _ = I₀ * E₀ * fᴴ := by rw [hGa, Matrix.mul_assoc]

/-- **The partial contraction through a leg that agrees with the read leg on the rows of the cut range**: if
`Eᴴ D = Eᴴ D'`, then `D'ᴴ E = (I₀ E₀) fᴴ` (the compressed copied-pin reading of the unit leg). -/
theorem pinRow_of_cut_compressed (E : Matrix A J ℂ) (R : Matrix A A ℂ) (D D' : Matrix A K ℂ) (Pv : Matrix K K ℂ)
    (I₀ : Matrix K W ℂ) (E₀ : Matrix W Z ℂ) (f : Matrix J Z ℂ)
    (hR : Eᴴ * R = Eᴴ) (hcut : R * D = D * Pv) (hPv : Pv = I₀ * (E₀ * E₀ᴴ) * I₀ᴴ)
    (hG : Eᴴ * R * D * I₀ * (E₀ * E₀ᴴ) = f * E₀ᴴ) (hc : Eᴴ * D = Eᴴ * D') :
    D'ᴴ * E = (I₀ * E₀) * fᴴ := by
  have e := congrArg conjTranspose hc
  simp only [conjTranspose_mul, conjTranspose_conjTranspose] at e
  rw [← e]
  exact pinRow_of_cut E R D Pv I₀ E₀ f hR hcut hPv hG

/-- **Both partial contractions at the copied pin against one `V = I₀ E₀`**: for the
two unit legs `D₁`, `D₂` with their unit cuts onto the same vacuum projection and the pin blocks of the two position
maps, and legs `d₁`, `d₂` agreeing with them on the rows of `E`, `d₁ᴴ E = V fᴴ` and `d₂ᴴ E = V gᴴ`. -/
theorem pinRows_of_cuts (E : Matrix A J ℂ) (R : Matrix A A ℂ) (D₁ D₂ d₁ d₂ : Matrix A K ℂ) (Pv : Matrix K K ℂ)
    (I₀ : Matrix K W ℂ) (E₀ : Matrix W Z ℂ) (f g : Matrix J Z ℂ)
    (hR : Eᴴ * R = Eᴴ) (hPv : Pv = I₀ * (E₀ * E₀ᴴ) * I₀ᴴ)
    (hcut₁ : R * D₁ = D₁ * Pv) (hcut₂ : R * D₂ = D₂ * Pv)
    (hG₁ : Eᴴ * R * D₁ * I₀ * (E₀ * E₀ᴴ) = f * E₀ᴴ) (hG₂ : Eᴴ * R * D₂ * I₀ * (E₀ * E₀ᴴ) = g * E₀ᴴ)
    (hc₁ : Eᴴ * D₁ = Eᴴ * d₁) (hc₂ : Eᴴ * D₂ = Eᴴ * d₂) :
    d₁ᴴ * E = (I₀ * E₀) * fᴴ ∧ d₂ᴴ * E = (I₀ * E₀) * gᴴ :=
  ⟨pinRow_of_cut_compressed E R D₁ d₁ Pv I₀ E₀ f hR hcut₁ hPv hG₁ hc₁,
    pinRow_of_cut_compressed E R D₂ d₂ Pv I₀ E₀ g hR hcut₂ hPv hG₂ hc₂⟩

end SymPlGH.Evaluation.Odd.Record
