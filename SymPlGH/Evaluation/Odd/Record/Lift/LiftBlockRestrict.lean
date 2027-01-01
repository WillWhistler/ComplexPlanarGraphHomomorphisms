module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftRealizeLaws
public import SymPlGH.Evaluation.Odd.Detectors.DensityCarriers

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passages of a block of a lift, restricted from the passages of the lift

Lemma 15.17 (the lift `^B_i` of the block `B_i`, cut by the lifted block unit),
Lemma 15.17 (the passages of the lifts).

A passage of `A` restricts along an isometry `ι : B → A` whose range projection `ι^* ι` commutes with it, to the
passage `(ι ⊗ 1) c (1 ⊗ ι^*)` of `B` (`Structure.Passage.restrict`), and cabling commutes with restriction
(`Detectors.restrict_cable_map`). For a block of each chain lift, cut by an isometry `incl_a` into the lift whose range
projection commutes with the passages of the lift, the blocks with the inclusions `incl_a ≫ ι_a` and the restricted
passages (`blockPass`) have the symmetry of the lifts compressed to the blocks:
`liftSymm a c = (incl_a ⊗ incl_c) ≫ liftSymm₀ a c ≫ (incl_c^* ⊗ incl_a^*)` (`liftSymm_blockPass`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.OpeningWireFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P)
  {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι)
  (Xc₀ : Fin p → BimCat Fo) (ιc₀ : ∀ a, Xc₀ a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (pc₀ : ∀ (a : Fin p) (c : Fin R.letters), Structure.Passage bimMonoidalDagger (Xc₀ a) (Wf.chainWord [ic c]))
  (Xc : Fin p → BimCat Fo) (incl : ∀ a, Xc a ⟶ Xc₀ a) (hincl : ∀ a, incl a ≫ BimCat.adj (incl a) = 𝟙 (Xc a))
  (hblock : ∀ (a : Fin p) (c : Fin R.letters),
    ((BimCat.adj (incl a) ≫ incl a) ▷ Wf.chainWord [ic c]) ≫ (pc₀ a c).map =
      (pc₀ a c).map ≫ (Wf.chainWord [ic c] ◁ (BimCat.adj (incl a) ≫ incl a)))

/-- **The passages of the blocks of the lifts**: the passages of the lifts restricted along the blocks. -/
def blockPass (a : Fin p) (c : Fin R.letters) : Structure.Passage bimMonoidalDagger (Xc a) (Wf.chainWord [ic c]) :=
  (pc₀ a c).restrict (incl a) (hincl a) (hblock a c)

end RecordDatum.OpeningWireFamily

end SymPlGH.Evaluation.Odd.Record
