module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeVacuaRecord

/-!
# The record laws split into the laws of the vacua, of the crossings and of the passages

Lemmas 15.16 and 15.17.

In a monoidal dagger linear category, a vacuum on `H` at a support `s` (`SuppVacLaws`) is a dagger special Frobenius
algebra on the range of a projection cut by the unit projection `s`, with a unitary self-adjoint self-crossing
satisfying the braid relation, a centre column of size the inverse block dimension, and block cuts with the two block
facts, each block cut lying on the support `s_i` of its block and the squared norm of the unit cut by a block being the
block dimension times `s_i`.

For realized vacua on the opened words (`RecordVacua`), the record laws are the laws of each vacuum at the component
with the supports of its blocks (`SuppVacLaws` at `oW` and `sW`), the laws of the crossings (`RecordVacua.CrossLaws`)
and the laws of the passages through the letters (`RecordVacua.LetterLaws`) (`RecordVacua.recordLaws_of`); for a single
vacuum the crossing laws are those of the self-crossing (`RecordVacua.crossLaws_of_subsingleton`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces.Pair SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Symmetric (sepMorW)

/-! ### A vacuum at a support -/

section Supports

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] (D : MonoidalDagger C)

/-- **A vacuum on `H` at a support `s`** (Lemmas 15.16 and 15.17): its projection is cut by
the unit projection `s`; it is a dagger special Frobenius algebra on the range of its projection with a unitary
self-adjoint self-crossing satisfying the braid relation and a centre column of size the inverse block dimension; its
block cuts are central self-adjoint projections natural for the self-crossing with the two block facts, each lying on
the support `sQ i` of its block, the squared norm of the unit cut by a block being the block dimension times
`sQ i`. -/
structure SuppVacLaws (H : C) (s : 𝟙_ C ⟶ 𝟙_ C) (E : H ⟶ H) (M : H ⊗ H ⟶ H) (U : 𝟙_ C ⟶ H)
    (X : H ⊗ H ⟶ H ⊗ H) {ι : Type} (Q : ι → (H ⟶ H)) (b : ℕ) (sQ : ι → (𝟙_ C ⟶ 𝟙_ C)) : Prop where
  e_cut : lact s H ≫ E = E
  Q_cut : ∀ i, lact (sQ i) H ≫ Q i = Q i
  b_pos : 0 < b
  e_idem : E ≫ E = E
  e_adj : D.adjoint E = E
  mul_supp : (E ⊗ₘ E) ≫ M ≫ E = M
  unit_supp : U ≫ E = U
  self_supp : (E ⊗ₘ E) ≫ X ≫ (E ⊗ₘ E) = X
  mul_assoc : (M ▷ H) ≫ M = (α_ H H H).hom ≫ (H ◁ M) ≫ M
  unit_mul : (λ_ H).inv ≫ (U ▷ H) ≫ M = E
  mul_unit : (ρ_ H).inv ≫ (H ◁ U) ≫ M = E
  special : D.adjoint M ≫ M = E
  frobenius : (H ◁ D.adjoint M) ≫ (α_ H H H).inv ≫ (M ▷ H) = M ≫ D.adjoint M
  self_unitary : X ≫ D.adjoint X = E ⊗ₘ E
  self_adjoint : D.adjoint X = X
  self_mul : (M ▷ H) ≫ X = (α_ H H H).hom ≫ (H ◁ X) ≫ (α_ H H H).inv ≫ (X ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ M)
  self_unit : (λ_ H).inv ≫ (U ▷ H) ≫ X = E ≫ (ρ_ H).inv ≫ (H ◁ U)
  self_braid : (X ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ X) ≫ (α_ H H H).inv ≫ (X ▷ H) ≫ (α_ H H H).hom =
    (α_ H H H).hom ≫ (H ◁ X) ≫ (α_ H H H).inv ≫ (X ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ X)
  centre_adjoint : D.adjoint (sepMorW D M U X) = sepMorW D M U X
  centre_column : D.adjoint M ≫ (H ◁ sepMorW D M U X) ≫ M = (((b : ℝ) : ℂ))⁻¹ • E
  Q_idem : ∀ i, Q i ≫ Q i = Q i
  Q_adj : ∀ i, D.adjoint (Q i) = Q i
  Q_supp : ∀ i, Q i ≫ E = Q i
  Q_mul_left : ∀ i, (Q i ▷ H) ≫ M = M ≫ Q i
  Q_mul_right : ∀ i, (H ◁ Q i) ≫ M = M ≫ Q i
  Q_self_left : ∀ i, (Q i ▷ H) ≫ X = X ≫ (H ◁ Q i)
  Q_self_right : ∀ i, (H ◁ Q i) ≫ X = X ≫ (Q i ▷ H)
  Q_centre : ∀ i, Q i ≫ sepMorW D M U X ≫ Q i = (((b : ℝ) : ℂ))⁻¹ • (D.adjoint (U ≫ Q i) ≫ U ≫ Q i)
  Q_norm : ∀ i, U ≫ Q i ≫ D.adjoint U = (((b : ℝ) : ℂ)) • sQ i

end Supports

/-! ### The record laws from the vacua, the crossings and the passages -/

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable (X : RecordVacua laws)

/-- **The laws of the crossings of the vacua** (Lemma 15.16): supported, unitary and involutive, natural for the
products and the units, with the braid relations, passing the block cuts on both slots. -/
structure CrossLaws : Prop where
  cross_supp : ∀ v w, (X.rE v ⊗ₘ X.rE w) ≫ X.rX v w ≫ (X.rE w ⊗ₘ X.rE v) = X.rX v w
  cross_unitary : ∀ v w, X.rX v w ≫ (wordDagger laws).adjoint (X.rX v w) = X.rE v ⊗ₘ X.rE w
  cross_inv : ∀ v w, X.rX v w ≫ X.rX w v = X.rE v ⊗ₘ X.rE w
  cross_mul : ∀ v w, (X.rM v ▷ X.rH w) ≫ X.rX v w = (α_ (X.rH v) (X.rH v) (X.rH w)).hom ≫ (X.rH v ◁ X.rX v w) ≫
    (α_ (X.rH v) (X.rH w) (X.rH v)).inv ≫ (X.rX v w ▷ X.rH v) ≫ (α_ (X.rH w) (X.rH v) (X.rH v)).hom ≫
      (X.rH w ◁ X.rM v)
  cross_unit : ∀ v w, (X.rU v ▷ X.rH w) ≫ X.rX v w =
    (λ_ (X.rH w)).hom ≫ X.rE w ≫ (ρ_ (X.rH w)).inv ≫ (X.rH w ◁ X.rU v)
  cross_braid : ∀ x y z, (X.rX x y ▷ X.rH z) ≫ ((α_ (X.rH y) (X.rH x) (X.rH z)).hom ≫ (X.rH y ◁ X.rX x z) ≫
      (α_ (X.rH y) (X.rH z) (X.rH x)).inv ≫ (X.rX y z ▷ X.rH x) ≫ (α_ (X.rH z) (X.rH y) (X.rH x)).hom) =
    ((α_ (X.rH x) (X.rH y) (X.rH z)).hom ≫ (X.rH x ◁ X.rX y z) ≫ (α_ (X.rH x) (X.rH z) (X.rH y)).inv ≫
      (X.rX x z ▷ X.rH y) ≫ (α_ (X.rH z) (X.rH x) (X.rH y)).hom) ≫ (X.rH z ◁ X.rX x y)
  cross_cut_left : ∀ v w i, (X.rQ v i ▷ X.rH w) ≫ X.rX v w = X.rX v w ≫ (X.rH w ◁ X.rQ v i)
  cross_cut_right : ∀ v w j, (X.rH v ◁ X.rQ w j) ≫ X.rX v w = X.rX v w ≫ (X.rQ w j ▷ X.rH v)

/-- **The laws of the passages of the vacua through the letters** (Lemma 15.16): supported and unitary on the range,
natural for the product and the unit, passed by the crossings, passing the block cuts. -/
structure LetterLaws : Prop where
  pass_supp : ∀ c v, (X.rE v ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rE v) = X.rP v c
  pass_unitary : ∀ c v, X.rP v c ≫ (wordDagger laws).adjoint (X.rP v c) = X.rE v ▷ (⟨[c]⟩ : WordCat laws)
  pass_unitary' : ∀ c v, (wordDagger laws).adjoint (X.rP v c) ≫ X.rP v c = (⟨[c]⟩ : WordCat laws) ◁ X.rE v
  pass_mul : ∀ c v, (X.rM v ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c =
    (α_ (X.rH v) (X.rH v) (⟨[c]⟩ : WordCat laws)).hom ≫ (X.rH v ◁ X.rP v c) ≫
      (α_ (X.rH v) (⟨[c]⟩ : WordCat laws) (X.rH v)).inv ≫ (X.rP v c ▷ X.rH v) ≫
        (α_ (⟨[c]⟩ : WordCat laws) (X.rH v) (X.rH v)).hom ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rM v)
  pass_unit : ∀ c v, (X.rU v ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c =
    (λ_ (⟨[c]⟩ : WordCat laws)).hom ≫ (ρ_ (⟨[c]⟩ : WordCat laws)).inv ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rU v)
  pass_braid : ∀ c v w, (X.rX v w ▷ (⟨[c]⟩ : WordCat laws)) ≫
      ((α_ (X.rH w) (X.rH v) (⟨[c]⟩ : WordCat laws)).hom ≫ (X.rH w ◁ X.rP v c) ≫
        (α_ (X.rH w) (⟨[c]⟩ : WordCat laws) (X.rH v)).inv ≫ (X.rP w c ▷ X.rH v) ≫
          (α_ (⟨[c]⟩ : WordCat laws) (X.rH w) (X.rH v)).hom) =
    ((α_ (X.rH v) (X.rH w) (⟨[c]⟩ : WordCat laws)).hom ≫ (X.rH v ◁ X.rP w c) ≫
      (α_ (X.rH v) (⟨[c]⟩ : WordCat laws) (X.rH w)).inv ≫ (X.rP v c ▷ X.rH w) ≫
        (α_ (⟨[c]⟩ : WordCat laws) (X.rH v) (X.rH w)).hom) ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rX v w)
  pass_cut : ∀ c v i, (X.rQ v i ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c = X.rP v c ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rQ v i)

/-- **The record laws from the vacua at the component, the crossings and the passages.** -/
theorem recordLaws_of
    (hvac : ∀ v, SuppVacLaws (wordDagger laws) (X.rH v) X.oW (X.rE v) (X.rM v) (X.rU v) (X.rX v v) (X.rQ v) (X.b v)
      (X.sW v))
    (hcross : X.CrossLaws) (hletter : X.LetterLaws) : X.RecordLaws where
  b_pos v := (hvac v).b_pos
  e_idem v := (hvac v).e_idem
  e_adj v := (hvac v).e_adj
  mul_supp v := (hvac v).mul_supp
  unit_supp v := (hvac v).unit_supp
  self_supp v := (hvac v).self_supp
  mul_assoc v := (hvac v).mul_assoc
  unit_mul v := (hvac v).unit_mul
  mul_unit v := (hvac v).mul_unit
  special v := (hvac v).special
  frobenius v := (hvac v).frobenius
  self_unitary v := (hvac v).self_unitary
  self_adjoint v := (hvac v).self_adjoint
  self_mul v := (hvac v).self_mul
  self_unit v := (hvac v).self_unit
  self_braid v := (hvac v).self_braid
  centre_adjoint v := (hvac v).centre_adjoint
  centre_column v := (hvac v).centre_column
  Q_idem v := (hvac v).Q_idem
  Q_adj v := (hvac v).Q_adj
  Q_supp v := (hvac v).Q_supp
  Q_mul_left v := (hvac v).Q_mul_left
  Q_mul_right v := (hvac v).Q_mul_right
  Q_self_left v := (hvac v).Q_self_left
  Q_self_right v := (hvac v).Q_self_right
  Q_centre v := (hvac v).Q_centre
  Q_norm v := (hvac v).Q_norm
  cross_supp := hcross.cross_supp
  cross_unitary := hcross.cross_unitary
  cross_inv := hcross.cross_inv
  cross_mul := hcross.cross_mul
  cross_unit := hcross.cross_unit
  cross_braid := hcross.cross_braid
  cross_cut_left := hcross.cross_cut_left
  cross_cut_right := hcross.cross_cut_right
  pass_supp := hletter.pass_supp
  pass_unitary := hletter.pass_unitary
  pass_unitary' := hletter.pass_unitary'
  pass_mul := hletter.pass_mul
  pass_unit := hletter.pass_unit
  pass_braid := hletter.pass_braid
  pass_cut := hletter.pass_cut

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
