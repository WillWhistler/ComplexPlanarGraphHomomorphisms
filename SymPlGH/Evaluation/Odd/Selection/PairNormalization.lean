module

public import SymPlGH.Evaluation.Odd.Selection.PairCharacters
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import SymPlGH.Util.SharedFacts
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Oscillation
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Order.Filter.AtTopBot.Floor
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.Separation.CountableSeparatingOn

/-!
# Normalising the homogeneous elements of the comparison code (Lemma 15.17)

Lemma 15.17: the ordinary algebra of copies of `J` at `(i, j)` has a one-dimensional homogeneous part for each
`g` in `H`, with unitary products; a character `λ` of this commutative algebra (a point of the opened `J`) is nonzero
on
every homogeneous part, so there are unique unit vectors `t_g` in the parts with `λ(t_g) = 1`, `t_g t_h = t_(g + h)`.

In matrices: commuting unitaries `T'_g` on `ℂ^Y` (`Y` nonempty) indexed by a finite abelian group,
with `T'_g T'_h` a multiple of `T'_(g+h)` and `T'_0` a multiple of `1`, are rescaled by unimodular
scalars `χ(g)` to a representation (`exists_pairRep_of_projective`). The character of the text is
the joint eigenvalue at a common eigenvector (`exists_common_eigenvector`), whose existence for
commuting matrices over `ℂ` is proved by cutting eigenspaces one operator at a time.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix Module
open scoped BigOperators

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The joint eigenspace of the operators indexed by `s` contains a nonzero subspace invariant
under all operators. -/
theorem exists_common_eigenspace (T' : H → Matrix Y Y ℂ)
    (comm : ∀ g h, T' g * T' h = T' h * T' g) [Nonempty Y] (s : Finset H) :
    ∃ W : Submodule ℂ (Y → ℂ), W ≠ ⊥ ∧ (∀ g, ∀ v ∈ W, T' g *ᵥ v ∈ W) ∧
      ∀ g ∈ s, ∃ μ : ℂ, ∀ v ∈ W, T' g *ᵥ v = μ • v := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊤, ?_, fun _ _ _ => Submodule.mem_top, fun g hg => absurd hg (Finset.notMem_empty g)⟩
    obtain ⟨y⟩ := ‹Nonempty Y›
    intro h
    have : (Pi.single y (1 : ℂ) : Y → ℂ) ∈ (⊤ : Submodule ℂ (Y → ℂ)) := Submodule.mem_top
    rw [h, Submodule.mem_bot] at this
    have := congrFun this y
    simp at this
  | insert a s _ ih =>
    obtain ⟨W, hW, inv, eig⟩ := ih
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
    set f : End ℂ W := (Matrix.toLin' (T' a)).restrict (fun v hv => inv a v hv)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp hμ)
    rw [Module.End.mem_eigenspace_iff] at hx
    let W' : Submodule ℂ (Y → ℂ) := W ⊓ LinearMap.ker (Matrix.toLin' (T' a - μ • 1))
    have memW' : ∀ v, v ∈ W' ↔ v ∈ W ∧ T' a *ᵥ v = μ • v := by
      intro v
      simp only [W', Submodule.mem_inf, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
    refine ⟨W', ?_, ?_, ?_⟩
    · intro h
      have hxW : (x : Y → ℂ) ∈ W' := by
        refine (memW' _).mpr ⟨x.2, ?_⟩
        have := congrArg Subtype.val hx
        exact this
      rw [h, Submodule.mem_bot] at hxW
      exact hx0 (Subtype.ext hxW)
    · intro g v hv
      obtain ⟨hvW, hva⟩ := (memW' v).mp hv
      refine (memW' _).mpr ⟨inv g v hvW, ?_⟩
      rw [Matrix.mulVec_mulVec, ← comm, ← Matrix.mulVec_mulVec, hva, Matrix.mulVec_smul]
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact ⟨μ, fun v hv => ((memW' v).mp hv).2⟩
      · obtain ⟨ν, hν⟩ := eig g hg
        exact ⟨ν, fun v hv => hν v ((memW' v).mp hv).1⟩

/-- **Commuting matrices over `ℂ` have a common eigenvector.** -/
theorem exists_common_eigenvector (T' : H → Matrix Y Y ℂ)
    (comm : ∀ g h, T' g * T' h = T' h * T' g) [Nonempty Y] :
    ∃ v : Y → ℂ, v ≠ 0 ∧ ∃ χ : H → ℂ, ∀ g, T' g *ᵥ v = χ g • v := by
  obtain ⟨W, hW, _, eig⟩ := exists_common_eigenspace T' comm Finset.univ
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  choose χ hχ using fun g => eig g (Finset.mem_univ g)
  exact ⟨v, hv0, χ, fun g => hχ g v hv⟩

open scoped ComplexOrder in
/-- A nonzero vector has nonzero squared norm. -/
alias star_dotProduct_self_ne_zero := SymPlGH.Shared.star_dotProduct_self_ne_zero

end SymPlGH.Evaluation.Odd.Selection
