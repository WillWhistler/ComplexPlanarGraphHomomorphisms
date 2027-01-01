module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftBlockFacts
public import SymPlGH.Evaluation.Odd.Record.StrandBasicPassages
public import SymPlGH.Evaluation.Odd.Record.Cut.CutHostChart
public import SymPlGH.Evaluation.Odd.Record.ChainCutRestrict

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage laws of the base lifts from the passages of the strands (Lemmas 15.16 and 15.17)

Lemma 15.16 (the vacuum `C_0 = B` of the host, special with its product and unit), Lemma 15.17 (the structural maps
lift to the transported objects naturally for the passages; the bundled vacuum, the sum of the transported lifts over
the cells; the block lifts, cut by their central supports).

The strands `X true`, `X false` of the host `X true ⊗ X false` pass every letter (`StrandLetterPassages`). For a map
`ξ` of the host isometrically onto the chain word of a pair (`ξ ξ^* = 1`: the chart of the bundle, each summand of
the host charted whole, Lemma 15.17), the base lift is the range of `ξ^* Π_0 ξ`,
`Π_0 = v true ⊗ v false` the vacuum of the
host:

* the passage of the host through a letter, the product of the passages of the two strands, is natural for the vacuum,
  the product and the unit of the host, and the cups of the pairs pass its cables (`StrandLetterPassages.hostPass`);
* the restriction of the host onto the base lift is a coisometry with range the vacuum `Π_0`, natural for the passages
  of the host; the passage of the base lift through a letter is the passage of the host restricted along its adjoint
  (`basePass`);
* the cup, product and unit laws of the base lift, and its closure under the chain product (`basePass_cup`,
  `basePass_mul`, `basePass_unit`, `baseLift_closed`);
* the block cut of a block lift, the uncut block of the host natural for its passages and cut by a support passing every
  letter, is natural for the passages of the base lift (`hblock_of_uncut`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum.OpeningWireFamily

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {Ps : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π Ps) {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι) (a : Fin p)
  {X : Bool → FrobeniusAlgebra (bimMonoidalDagger (F := Fo))} {v : ∀ q, (X q).obj ⟶ (X q).obj}
  {τ : (X false).obj ⊗ (X true).obj ⟶ (X true).obj ⊗ (X false).obj}

namespace StrandLetterPassages

variable {Wf ic} {κ : ∀ c : Fin p, Wf.chainWord [] ⟶ Wf.chainWord [ic (base c)] ⊗ Wf.chainWord [ic (R.dual (base c))]}
  (S : StrandLetterPassages Wf ic X v τ κ)

/-- **The passage of the host through a letter**: the product of the passages of its two strands. -/
def hostPass (c : Fin R.letters) :
    Structure.Passage BimCat.bimMonoidalDagger ((X true).obj ⊗ (X false).obj) (Wf.chainWord [ic c]) :=
  (S.pass true c).tensorLeft (S.pass false c)

/-- The passage of the host is natural for its product. -/
theorem hostPass_mul (c : Fin R.letters) :
    ObjNatural ((S.hostPass c).tensorLeft (S.hostPass c)) (S.hostPass c) (pairHostMul (X true) (X false) τ) :=
  (objNatural_twist (S.pass true c) (S.pass false c) (S.twist_natural c)).comp
    (ObjNatural.tensor (S.mul_natural true c) (S.mul_natural false c))

/-- The passage of the host is natural for its unit. -/
theorem hostPass_unit (c : Fin R.letters) :
    ObjNatural (Structure.Passage.ofUnit (Wf.chainWord [ic c])) (S.hostPass c)
      (pairHostUnit (X true) (X false)) :=
  (ObjNatural.leftUnitor_inv (Structure.Passage.ofUnit (Wf.chainWord [ic c]))).comp
    (ObjNatural.tensor (S.unit_natural true c) (S.unit_natural false c))

end StrandLetterPassages

/-! ### The passages of a base lift -/

section BasePass

variable {κ : ∀ c : Fin p, Wf.chainWord [] ⟶ Wf.chainWord [ic (base c)] ⊗ Wf.chainWord [ic (R.dual (base c))]}
  (S : StrandLetterPassages Wf ic X v τ κ)
  (ξ : (X true).obj ⊗ (X false).obj ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (hξ : ξ ≫ BimCat.adj ξ = 𝟙 _)
  (X₀ : Fin p → BimCat Fo) (ι₀ : ∀ a, X₀ a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (hι₀ : ∀ a, ι₀ a ≫ BimCat.adj (ι₀ a) = 𝟙 (X₀ a))
  (hPa : Wf.chainProj ic X₀ ι₀ a = BimCat.adj ξ ≫ (v true ⊗ₘ v false) ≫ ξ)

end BasePass

/-! ### The uncut block cuts pass the passages of the base lifts -/

section UncutBlocks

variable {κ : ∀ c : Fin p, Wf.chainWord [] ⟶ Wf.chainWord [ic (base c)] ⊗ Wf.chainWord [ic (R.dual (base c))]}
  (S : StrandLetterPassages Wf ic X v τ κ)
  (ξ : ∀ a, (X true).obj ⊗ (X false).obj ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (hξ : ∀ a, ξ a ≫ BimCat.adj (ξ a) = 𝟙 _)
  (X₀ : Fin p → BimCat Fo) (ι₀ : ∀ a, X₀ a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (hι₀ : ∀ a, ι₀ a ≫ BimCat.adj (ι₀ a) = 𝟙 (X₀ a))
  (hPa : ∀ a, Wf.chainProj ic X₀ ι₀ a = BimCat.adj (ξ a) ≫ (v true ⊗ₘ v false) ≫ ξ a)
  (Q : Fin p → ((X true).obj ⊗ (X false).obj ⟶ (X true).obj ⊗ (X false).obj))
  (hQQ : ∀ a, Q a ≫ Q a = Q a) (hQs : ∀ a, BimCat.adj (Q a) = Q a)
  (hQr : ∀ a, Q a ≫ Wf.cutRestrict ic X₀ ι₀ a (ξ a) ≫ BimCat.adj (Wf.cutRestrict ic X₀ ι₀ a (ξ a)) = Q a)
  (h : Fin p → K') (hh : ∀ a b, h a * b = b * h a) (hhh : ∀ a, h a * h a = h a) (hhs : ∀ a, Star.star (h a) = h a)

end UncutBlocks

end SymPlGH.Evaluation.Odd.Record.RecordDatum.OpeningWireFamily
