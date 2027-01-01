module

public import SymPlGH.Evaluation.Odd.Record.ChainGradeLifts
public import SymPlGH.Evaluation.Odd.Record.Support.SupportTraceChart

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block charts of the chain lifts from the scalar laws of the block (Lemmas 15.17 and 15.21)

Lemma 15.17
(the blocks of the vacuum with standard loops), Lemma 15.21 (the separability tensor).

A chain lift `X_a` closed under the chain product of its pair, whose compressed product `μ` and unit `η` have the
scalar laws of a block (`LiftAlgebraLaws`: `μ μ^* = λ`, `η^* η = m² λ z` for the central support `z` of the block,
Lemma 15.17, and the separability equation for the symmetry of the lift), has the block chart `B := X_a`, `j := √m`,
product `√m μ`, unit `η / √m` and loop `m λ` (`chartOfLift`).

On the chain lifts of grade zero (`gradeLift`) the unit laws of a chain map `ψ` between two pairs reduce to the chain
cups: `κ_a Π_a ψ = κ_c Π_c` follows from `κ_a ψ = κ_c` (`cup_chainProj_reduction`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory Matrix

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The adjoint of a scalar multiple. -/
alias adj_smul_bim := SymPlGH.Evaluation.Odd.Chains.BimCat.adj_smul

/-- The adjoint of an identity. -/
theorem adj_id_bim' (X : BimCat F) : adj (𝟙 X) = 𝟙 X := by
  apply mat_injective
  rw [mat_adj, mat_id, conjTranspose_one]

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.OpeningWireFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P)
  {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι)
  (Xc : Fin p → BimCat Fo) (ιc : ∀ a, Xc a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (pc : ∀ (a : Fin p) (c : Fin R.letters), Structure.Passage BimCat.bimMonoidalDagger (Xc a) (Wf.chainWord [ic c]))
  (κ : ∀ c : Fin p, Wf.chainWord [] ⟶ Wf.chainWord [ic (base c)] ⊗ Wf.chainWord [ic (R.dual (base c))])
  (μc : ∀ a : Fin p, Wf.chainWord ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ⟶
    Wf.chainWord [ic (base a), ic (R.dual (base a))])

/-- **The scalar laws of a block on a chain lift** (Lemmas 15.17 and 15.21): the compressed chain product is special
up to `λ > 0`, the compressed chain cup has squared norm `m² λ` times the central support `z` of the block, and the
separability equation holds for the symmetry of the lift. -/
structure LiftAlgebraLaws (a : Fin p) (m : ℕ) (lam : ℝ) (z : 𝟙_ (BimCat Fo) ⟶ 𝟙_ (BimCat Fo)) : Prop where
  pos : 0 < lam
  loop : BimCat.adj (Wf.liftMul ic Xc ιc μc a) ≫ Wf.liftMul ic Xc ιc μc a = (lam : ℂ) • 𝟙 (Xc a)
  norm : Wf.liftUnit ic Xc ιc κ a ≫ BimCat.adj (Wf.liftUnit ic Xc ιc κ a) = ((m * m * lam : ℝ) : ℂ) • z
  sep : ∃ c : ℂ, Symmetric.sepMorW BimCat.bimMonoidalDagger (Wf.liftMul ic Xc ιc μc a) (Wf.liftUnit ic Xc ιc κ a)
      (Wf.liftSymm ic Xc ιc pc a a) =
    c • (BimCat.adj (Wf.liftUnit ic Xc ιc κ a) ≫ Wf.liftUnit ic Xc ιc κ a)

variable {Wf ic Xc ιc pc κ μc}

end RecordDatum.OpeningWireFamily

end SymPlGH.Evaluation.Odd.Record
