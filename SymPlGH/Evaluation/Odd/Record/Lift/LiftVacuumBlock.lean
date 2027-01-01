module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftRealizeLaws
public import SymPlGH.Evaluation.Odd.Record.Support.SupportRealization
public import SymPlGH.Evaluation.Odd.Record.Support.SupportTraceChart
public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges
public import SymPlGH.Evaluation.Symmetric.FrobeniusCutCrossing

@[expose] public section

attribute [local simp] Function.swap

/-!
# The scalar laws of a chain lift from one block of the cut vacuum

Lemma 15.17 (the blocks of the vacuum with their standard products; the support of a block, its
centre copy), Lemma 15.16 (the vacuum `C_0` of the cut on the host), Lemma 15.21 (the separability tensor).

A chain lift `X` identified with one block of the cut vacuum by a coisometry `ρ : H → X` (`ρ ρ^* = 1`) from the host
`H` carries the scalar laws of that block. Let `Q = ρ^* ρ` be the range of the identification on the host, and let `ρ`
carry the product, the unit and the self-passage of the host to `α` times the product of the lift, `β` times its unit,
and its symmetry. Then:

* the loop of the product of the lift is `α² λ` when the product of the host has the loop `λ` on `Q`
  (`coisometry_loop`);
* the norm of the unit of the lift is `|β|⁻² ν z` when the unit of the host has the norm `ν z` on `Q`, for an
  endomorphism `z` of the unit (the central support of the block, a positive scalar times `h` by Lemma 15.17)
  (`coisometry_norm`);
* the separability equation of the lift holds when it holds for the host cut by `Q` (`coisometry_sep`, by the
  conjugation of the separability morphism along the isometry `ρ^*`, `sepMorW_isometry`, and its scaling
  `sepMorW_smul_smul`).

When the host cut by `Q` is a vacuum block (`Structure.RangeBlock`: special, with the unit norm `d_B` and the neutral
identity), all three hold, with `λ = 1`, `ν = d_B` and the separability constant `α³ d_B⁻¹ β^*`
(`coisometry_laws_of_rangeBlock`).

When `Q` is the cut of a special host (`μ_H μ_H^* = e`, `Q` under `e`) by a block, central for the product and passing
the self-passage, whose centre is spanned by its unit (`Q Z Q = d_B⁻¹ (η_H Q)^* (η_H Q)` for the centre projection
`Z`) with `η_H Q η_H^* = d_B`, the same three laws hold: the loop from the special product, and the separability
through the cut of the separability morphism along the isometry `ρ^*` (`sepMorW_cutMul`)
(`coisometry_laws_of_blockCut`). For the product, the unit and the symmetry of a chain lift these are the scalar laws
of its block (`RecordDatum.OpeningWireFamily.liftLaws_of_cutBlock`, `RecordDatum.OpeningWireFamily.liftLaws_of_blockCut`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Symmetric
open PlanarCounting.Statement (ExactFieldPresentation)

section Coisometry

variable {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {H X : BimCat Fo} (ρ : H ⟶ X) (hρ : BimCat.adj ρ ≫ ρ = 𝟙 X)

end Coisometry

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

end RecordDatum.OpeningWireFamily

end SymPlGH.Evaluation.Odd.Record
