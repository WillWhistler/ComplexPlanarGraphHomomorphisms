module

public import SymPlGH.Evaluation.Odd.Chains.DoubleCutHost
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftRealizeNatural
public import SymPlGH.Evaluation.Odd.Record.NestedPairProduct

/-!
# Pair products and nested words on the chain words

Section 15 (the structural maps at the matching cut lift to the chains), Lemma 15.17 (the product chart).

The chain product `ctw (1 ⊗ ctw (c ⊗ 1))` of a pair `[x, y]` contracting the middle `[y, x]` by a chain cap `c` is the
pair product of `[x] ⊗ [y]` contracting by `c` read on the tensor (`ctw_cap_eq_pairMul`). The identifications of the
chain words of concatenations move a letter across a joint (`chainWordAppend_shift`) and nest the doubled pair
`[x, y, x, y]` around its inner pair `[y, x]` (`chainWordAppend_nest`).
-/

@[expose] public section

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

/-- **A letter moves across the joint of a concatenation**: the identification of `[x, y] ++ [z]` taken back, then
that of `[x] ++ [y, z]`, is `[x, y] → [x] ⊗ [y]` on the first factor, the associator, and `[y] ⊗ [z] → [y, z]` on the
second. -/
@[reassoc]
theorem chainWordAppend_shift (x y z : Wf.ι) :
    (Wf.chainWordAppend [x, y] [z]).inv ≫ (Wf.chainWordAppend [x] [y, z]).hom =
      ((Wf.chainWordAppend [x] [y]).hom ▷ Wf.chainWord [z]) ≫
        (α_ (Wf.chainWord [x]) (Wf.chainWord [y]) (Wf.chainWord [z])).hom ≫
        (Wf.chainWord [x] ◁ (Wf.chainWordAppend [y] [z]).inv) := by
  have h := Wf.chainWordAppend_assoc [x] [y] [z]
  rw [eqToHom_refl, Category.id_comp] at h
  rw [Iso.inv_comp_eq]
  change (Wf.chainWordAppend [x] [y, z]).hom = (Wf.chainWordAppend ([x] ++ [y]) [z]).hom ≫ _
  rw [reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]
  rfl

/-- **A letter moves back across the joint of a concatenation**: the inverse of `chainWordAppend_shift`. -/
@[reassoc]
theorem chainWordAppend_shift' (x y z : Wf.ι) :
    (Wf.chainWordAppend [x] [y, z]).inv ≫ (Wf.chainWordAppend [x, y] [z]).hom =
      (Wf.chainWord [x] ◁ (Wf.chainWordAppend [y] [z]).hom) ≫
        (α_ (Wf.chainWord [x]) (Wf.chainWord [y]) (Wf.chainWord [z])).inv ≫
        ((Wf.chainWordAppend [x] [y]).inv ▷ Wf.chainWord [z]) := by
  have h := Wf.chainWordAppend_assoc [x] [y] [z]
  rw [eqToHom_refl, Category.id_comp] at h
  rw [Iso.inv_comp_eq]
  change (Wf.chainWordAppend ([x] ++ [y]) [z]).hom = (Wf.chainWordAppend [x] ([y] ++ [z])).hom ≫ _
  rw [← reassoc_of% h, Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight, Iso.hom_inv_id,
    MonoidalCategory.id_whiskerRight, Category.comp_id]

end RecordDatum.OpeningWireFamily

end SymPlGH.Evaluation.Odd.Record
