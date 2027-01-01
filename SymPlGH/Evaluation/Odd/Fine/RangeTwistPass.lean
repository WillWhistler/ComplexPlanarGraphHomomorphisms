module

public import SymPlGH.Evaluation.Odd.Fine.RangeKaroubi
public import SymPlGH.Evaluation.Odd.Fine.TwistPairCable
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.WireMates
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPassages
public import SymPlGH.Evaluation.Odd.Detectors.LetterFlip

/-!
# The passages of a word through a letter pass the twisted product of two codes (Section 15)

Lemma 15.17 (the passages of the opened word of a code through the letters keep its projection
and pass its product and its unit), Lemma 15.16 (the grade code is the twisted product of the codes of the two
probes), Section 15 (the passages of a probe are natural for its product, flip its unit, and the
passage through `Wᵛ` is the genuine mate of the passage through `W`).

For passages of the passing objects through one carrier (`ObjNatural`):

* `Fine.pairMul_objNatural`: the pair product contracted by a cap passes the square of a passage when the cap does;
* `Fine.probeCode_mul_objNatural`, `Fine.probeCode_cup_objNatural`: the product `(e ⊗ e) comp e` and the cup `η m^*` of
  the pair algebra of a probe pass the square of a passage of the probe natural for its product and flipping its unit;
* `RangeFrobenius.twistedMul_natural`, `twistedUnit_natural`: **the product and the unit of the twisted product of two
  range Frobenius algebras pass the product of two passages** when the projections, the products, the units and the
  twist do;
* `RangeFrobenius.toAWords_e_natural`, `toAWords_mul_natural`, `toAWords_unit_natural`: the same on a word over an
  alphabet, from its reading;
* `Fine.cupPasses_tensorLeft`: genuine mates of two passages give genuine mates of their product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Evaluation.Odd.Record.NestedPair (pairMul)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- **The pair product contracted by a cap passes the square of a passage** when the cap does. -/
theorem pairMul_objNatural {A Z : C} (p : Passage D A Z) {c : A ⊗ A ⟶ 𝟙_ C}
    (hc : ObjNatural (p.tensorLeft p) (Passage.ofUnit Z) c) :
    ObjNatural ((p.tensorLeft p).tensorLeft (p.tensorLeft p)) (p.tensorLeft p) (pairMul A A c) :=
  (ObjNatural.associator p p (p.tensorLeft p)).comp
    ((ObjNatural.whiskerLeft p (ObjNatural.associator_inv p p p)).comp
      ((ObjNatural.whiskerLeft p (ObjNatural.whiskerRight p hc)).comp
        (ObjNatural.whiskerLeft p (ObjNatural.leftUnitor p))))

/-- **The product of the pair algebra of a probe passes the square of a passage** natural for the product of the probe
and flipping its unit, when the projection does: `(e ⊗ e) comp e`, the pair product contracted by the cap `m η^*`. -/
theorem probeCode_mul_objNatural (A : FrobeniusAlgebra D) {Z : C} (p : Passage D A.obj Z) (hm : p.MulNatural A)
    (hu : p.UnitFlip A) {E : A.obj ⊗ A.obj ⟶ A.obj ⊗ A.obj} (hE : ObjNatural (p.tensorLeft p) (p.tensorLeft p) E) :
    ObjNatural ((p.tensorLeft p).tensorLeft (p.tensorLeft p)) (p.tensorLeft p)
      ((E ⊗ₘ E) ≫ pairMul A.obj A.obj (A.mul ≫ D.adjoint A.unit) ≫ E) :=
  (ObjNatural.tensor hE hE).comp ((pairMul_objNatural p (frobCap_flip A p hm hu)).comp hE)

/-- **The cup `η m^*` of a probe passes the square of a passage** natural for the product and flipping the unit. -/
theorem probeCode_cup_objNatural (A : FrobeniusAlgebra D) {Z : C} (p : Passage D A.obj Z) (hm : p.MulNatural A)
    (hu : p.UnitFlip A) : ObjNatural (Passage.ofUnit Z) (p.tensorLeft p) (A.unit ≫ D.adjoint A.mul) :=
  frobCup_flip A p hm hu

/-- **Genuine mates of two passages give genuine mates of their product.** -/
theorem cupPasses_tensorLeft {A B W Wd : C} {cup : 𝟙_ C ⟶ Wd ⊗ W} {r : Passage D A W} {rd : Passage D A Wd}
    {r' : Passage D B W} {rd' : Passage D B Wd} (h : CupPasses cup r rd) (h' : CupPasses cup r' rd') :
    CupPasses cup (r.tensorLeft r') (rd.tensorLeft rd') := by
  rw [Alpha.cupPasses_iff] at h h' ⊢
  exact Passage.transparent_congr (Passage.cable_tensorLeft_map rd rd' r r').symm
    (transparent_tensorLeft (rd.cable r) (rd'.cable r') cup h h')

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Structure.RangeFrobenius

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Odd.Detectors

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-! ### The twisted product passes the product of two passages -/

section Twisted

variable {D : MonoidalDagger C} {HR HL : C} (AR : RangeFrobenius D HR) (AL : RangeFrobenius D HL)
  {x : HL ⊗ HR ⟶ HR ⊗ HL} (comm : (AL.e ⊗ₘ AR.e) ≫ x = x ≫ (AR.e ⊗ₘ AL.e)) {Z : C} {pR : Passage D HR Z}
  {pL : Passage D HL Z}

/-- **The product of the twisted product passes the product of two passages** when the projections, the products and
the twist do. -/
theorem twistedMul_natural (heR : ObjNatural pR pR AR.e) (heL : ObjNatural pL pL AL.e)
    (hmR : ObjNatural (pR.tensorLeft pR) pR AR.mul) (hmL : ObjNatural (pL.tensorLeft pL) pL AL.mul)
    (hx : ObjNatural (pL.tensorLeft pR) (pR.tensorLeft pL) x) :
    ObjNatural ((pR.tensorLeft pL).tensorLeft (pR.tensorLeft pL)) (pR.tensorLeft pL)
      (Fine.twistedMul AR.rFrob AL.rFrob (AR.rangeTwist AL comm)).hom.f := by
  rw [twistedMul_underlying]
  have hRL := ObjNatural.tensor heR heL
  have inner : ObjNatural (pL.tensorLeft (pR.tensorLeft pL)) (pR.tensorLeft (pL.tensorLeft pL))
      (((AL.e ⊗ₘ (AR.e ⊗ₘ AL.e)) ≫ (α_ HL HR HL).inv) ≫ (((AL.e ⊗ₘ AR.e) ≫ x) ⊗ₘ AL.e) ≫
        (((AR.e ⊗ₘ AL.e) ⊗ₘ AL.e) ≫ (α_ HR HL HL).hom)) :=
    ((ObjNatural.tensor heL hRL).comp (ObjNatural.associator_inv pL pR pL)).comp
      ((ObjNatural.tensor ((ObjNatural.tensor heL heR).comp hx) heL).comp
        ((ObjNatural.tensor hRL heL).comp (ObjNatural.associator pR pL pL)))
  exact ((ObjNatural.tensor hRL hRL).comp (ObjNatural.associator pR pL (pR.tensorLeft pL))).comp
    ((ObjNatural.tensor heR inner).comp
      (((ObjNatural.tensor heR (ObjNatural.tensor heR (ObjNatural.tensor heL heL))).comp
        (ObjNatural.associator_inv pR pR (pL.tensorLeft pL))).comp (ObjNatural.tensor hmR hmL)))

/-- **The unit of the twisted product passes the product of two passages** when the two units do. -/
theorem twistedUnit_natural (huR : ObjNatural (Passage.ofUnit Z) pR AR.unit)
    (huL : ObjNatural (Passage.ofUnit Z) pL AL.unit) :
    ObjNatural (Passage.ofUnit Z) (pR.tensorLeft pL) (Fine.twistedUnit AR.rFrob AL.rFrob).hom.f := by
  rw [twistedUnit_underlying]
  exact ((ObjNatural.id _).comp (ObjNatural.leftUnitor_inv (Passage.ofUnit Z))).comp (ObjNatural.tensor huR huL)

end Twisted

/-! ### On the words over an alphabet -/

section Words

variable {D : MonoidalDagger C} {L : Type} {f : L → C} (U : Detectors.Alpha.AWords f)
  (B : RangeFrobenius D (Detectors.Alpha.aread f U)) {Z : C} (p : Passage D (Detectors.Alpha.aread f U) Z)

/-- The projection on the word passes a passage of its reading when the projection on the reading does. -/
theorem toAWords_e_natural (h : ObjNatural p p B.e) : ObjNatural p p (toAWords U B).e.hom :=
  h

/-- A scaled product on the word passes the square of a passage of its reading when the scaled product on the reading
does. -/
theorem toAWords_mul_natural (c : ℂ) (h : ObjNatural (p.tensorLeft p) p (c • B.mul)) :
    ObjNatural (p.tensorLeft p) p (c • (toAWords U B).mul).hom :=
  h

/-- A scaled unit on the word is flipped by a passage of its reading when the scaled unit on the reading is. -/
theorem toAWords_unit_natural (c : ℂ) (h : ObjNatural (Passage.ofUnit Z) p (c • B.unit)) :
    ObjNatural (Passage.ofUnit Z) p (c • (toAWords U B).unit).hom :=
  h

end Words

end SymPlGH.Evaluation.Odd.Structure.RangeFrobenius
