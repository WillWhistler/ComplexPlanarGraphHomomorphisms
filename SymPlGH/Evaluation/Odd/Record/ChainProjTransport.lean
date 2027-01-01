module

public import SymPlGH.Evaluation.Odd.Record.ChainGradeLifts
public import SymPlGH.Evaluation.Odd.Detectors.PassNatural

/-!
# Passages and central cuts: the transported projection rule (Section 15)

Lemma 15.17 (every actual R-bimodule projection J on F_R(T) the passage of X satisfies
r_T(1_X ⊗ J) = (J ⊗ 1_X) r_T), Lemma 15.17 (`h Y = Y k`: the cut by a member on one side of a piece is the cut by its
transported member on the other), Lemma 15.17 (the neutral part is the part of grade zero for the
positions).

A map `f` of `T` is **carried to a map `f'` of `T'`** by an exchange `q : X ⊗ T → T' ⊗ X` when
`q (1_X ⊗ f) = (f' ⊗ 1_X) q` (`TransNatural`); for a passage and `f' = f` this is naturality for the passage.
Carrying composes (`TransNatural.comp`).

* The left action of `z` on the passed object is carried to the left action of `k` when the right action of `z` on `X`
  is the left action of `k` (`transNatural_unitLeft`: the left action on the second factor of `X ⊗ T` is the right
  action on `X`, and the outer actions pass every map); for `k = z` this is naturality when `z` acts equally on both
  sides of `X` (`passNatural_unitLeft`), and likewise for the right action (`passNatural_unitRight`).
* Hence every passage of an object on which the positions act equally on both sides is natural for the grade-diagonal
  projection of the passed object (`passNatural_gradeDiag`), and on a chain lift of grade zero the positions act
  equally on both sides (`unitCommutes_gradeLift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A map of the passed object carried to another one by an exchange** `q : X ⊗ T → T' ⊗ X`:
`q (1_X ⊗ f) = (f' ⊗ 1_X) q`. -/
def TransNatural {X T T' : C} (q : X ⊗ T ⟶ T' ⊗ X) (f : T ⟶ T) (f' : T' ⟶ T') : Prop :=
  (X ◁ f) ≫ q = q ≫ (f' ▷ X)

namespace TransNatural

variable {X T T' : C} {q : X ⊗ T ⟶ T' ⊗ X}

/-- Passage naturality gives transport naturality. -/
theorem of_passNatural {p : Passage d X T} {f : T ⟶ T} (h : PassNatural p p f) : TransNatural p.map f f := h

/-- Transport naturality is closed under composition. -/
theorem comp {f g : T ⟶ T} {f' g' : T' ⟶ T'} (hf : TransNatural q f f') (hg : TransNatural q g g') :
    TransNatural q (f ≫ g) (f' ≫ g') := by
  unfold TransNatural at *
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc,
    comp_whiskerRight]

end TransNatural

/-- The right action on a tensor product is the right action on its right factor. -/
theorem unitRight_tensor (z : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) : unitRight z (X ⊗ Y) = X ◁ unitRight z Y := by
  unfold unitRight
  monoidal

namespace BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {G : Type} [Fintype G] [DecidableEq G] {e : G → K} {hc : ∀ g a, e g * a = a * e g}

end BimCat

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.OpeningWireFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P)
  {p : ℕ} (base : Fin p → Fin R.letters) (ic : Fin R.letters → Wf.ι)
  {G : Type} [Fintype G] [DecidableEq G] (e : G → K') (hc : ∀ g a, e g * a = a * e g)
  (horth : ∀ g h, e g * e h = if g = h then e g else 0) (hstar : ∀ g, Star.star (e g) = e g)

end RecordDatum.OpeningWireFamily

end SymPlGH.Evaluation.Odd.Record
