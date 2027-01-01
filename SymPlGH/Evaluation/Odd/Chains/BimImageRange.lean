module

public import SymPlGH.Evaluation.Odd.Chains.BimImageWire
public import SymPlGH.Evaluation.Odd.Chains.BimRange
public import SymPlGH.Evaluation.Odd.Chains.SeedGauge
public import SymPlGH.Evaluation.Odd.Chains.MonoidalReflect
public import SymPlGH.Evaluation.Odd.Chains.EndLaws
public import SymPlGH.Evaluation.Odd.Chains.WireCancel
public import SymPlGH.Evaluation.Odd.Chains.BimEnd

/-!
# Ranges of projections in the image category of the component (Lemma 15.16)

See Lemma 15.16 (`M := pW` and the balanced product
`P := Mᵛ ⊗_(E_p) (D M)`) and Section 43 (a range is given by an isometry). In the image
category of the component `tcBim Xs gens` a self-adjoint idempotent map `q` of an object has its
range bimodule (`BimCat.rangeObj`) as an object as soon as that bimodule lies in the component, and
the isometry of the range is a map of the image category with `ι ι^* = 1`, `ι^* ι = q`
(`BimImage.tcRange`, `tcRangeι`, `tcRangeι_iso`, `tcRangeι_range`). For a position `p` of any
monoidal dagger category with `p p = p`, `p^* = p`, the left action of `p` is a self-adjoint
idempotent (`unitLeft_idem'`, `unitLeft_adjoint`): the cut `pW` is its range.

`BimImage.tcDualEnd`: the cut endomorphism algebra `E = M Mᵛ` of Lemma 15.16 with `d = c⁻¹ ev_M` and
unit `c coev_M` (`BimCat.dualEnd`) in the image category, for `M` and its genuine dual in the
component; its snakes (`tcDualEnd_snake`, `tcDualEnd_snakeDual`) and, when the right trace of `M`
is `a τ` with `c̄ c = a`, `d d^* = 1` (`tcDualEnd_evNorm`, Lemma 15.16).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Decision.Spaces.Pair

universe u v

section Positions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- Left action by unit endomorphisms is multiplicative. -/
theorem unitLeft_comp (p p' : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    unitLeft p X ≫ unitLeft p' X = unitLeft (p ≫ p') X := by
  unfold unitLeft
  simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]

/-- Left action by an idempotent unit endomorphism is idempotent. -/
theorem unitLeft_idem' {p : 𝟙_ C ⟶ 𝟙_ C} (hp : p ≫ p = p) (X : C) :
    unitLeft p X ≫ unitLeft p X = unitLeft p X := by
  rw [unitLeft_comp, hp]

/-- The adjoint of the left action of a unit endomorphism is the left action of its adjoint. -/
theorem unitLeft_adjoint (p : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    d.adjoint (unitLeft p X) = unitLeft (d.adjoint p) X := by
  unfold unitLeft
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_leftUnitor, d.adjoint_whiskerRight,
    ← d.adjoint_leftUnitor, d.adjoint_adjoint, Category.assoc]

end Positions

namespace BimImage

variable {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)}
  {F : RefFrobenius A} {Ξ : Type} {Xs : Ξ → DetectorPassage (BimCat.bimMonoidalDagger (F := F))}
  {gens : Set (NaturalCat Xs)}

/-- **The range of a self-adjoint idempotent** of an object of the image category of the
component, when the range bimodule lies in the component. -/
abbrev tcRange (Y : BimImage (tcBim Xs gens)) (q : Y ⟶ Y) (idem : q ≫ q = q)
    (sa : (dagger (tcBim Xs gens)).adjoint q = q)
    (h : TcProp Xs gens ⟨BimCat.rangeObj (hom q) idem sa⟩) : BimImage (tcBim Xs gens) :=
  tcOb Xs gens (BimCat.rangeObj (hom q) idem sa) h

end BimImage

end SymPlGH.Evaluation.Odd.Chains
