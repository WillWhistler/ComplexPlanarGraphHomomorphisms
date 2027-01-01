module

public import SymPlGH.Literature.CompactOpeningDaggerKaroubi
public import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Associativity of a strong fusion table

Coassociativity identifies the two ordered triple splits. Their
Gram operators are the nonzero projections of the two candidate
output labels, with the same normalization.
-/

@[expose] public section

namespace SymPlGH

open CategoryTheory MonoidalCategory
open ComplexDagger.DaggerKaroubi (adjoint_tensor)

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {X : C} {ι : Type*}
  (D : MonoidalDagger C) (Δ : X ⟶ X ⊗ X) (P : ι → (X ⟶ X)) (out : ι → ι → ι)

local notation "S[" a "," b "]" => Δ ≫ (P a ⊗ₘ P b)

variable (support : ∀ a b, P (out a b) ≫ (Δ ≫ (P a ⊗ₘ P b)) = Δ ≫ (P a ⊗ₘ P b))

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include support in
private theorem projected_left_split (a b c : ι) :
    (S[out a b,c]) ≫ (S[a,b]) ▷ X = Δ ≫ Δ ▷ X ≫ ((P a ⊗ₘ P b) ⊗ₘ P c) := by
  simp only [Category.assoc, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, support,
    Category.comp_id, Category.id_comp]

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include support in
private theorem projected_right_split (a b c : ι) :
    (S[a,out b c]) ≫ X ◁ (S[b,c]) = Δ ≫ X ◁ Δ ≫ (P a ⊗ₘ (P b ⊗ₘ P c)) := by
  simp only [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, support,
    Category.comp_id, Category.id_comp]

variable (idem : ∀ a, P a ≫ P a = P a)
  (scale : ℂ) (gram : ∀ a b, (Δ ≫ (P a ⊗ₘ P b)) ≫ D.adjoint (Δ ≫ (P a ⊗ₘ P b)) =
    scale • P (out a b))

include idem gram in
private theorem projectedLeftSplit_gram (a b c : ι) :
    ((S[out a b,c]) ≫ (S[a,b]) ▷ X) ≫ D.adjoint ((S[out a b,c]) ≫ (S[a,b]) ▷ X) =
      (scale * scale) • P (out (out a b) c) := by
  let u := S[out a b,c]
  let v := S[a,b]
  have fixed : u ≫ P (out a b) ▷ X = u := by
    simp only [u, Category.assoc, ← MonoidalCategory.tensorHom_id,
      tensorHom_comp_tensorHom, idem, Category.comp_id]
  change (u ≫ v ▷ X) ≫ D.adjoint (u ≫ v ▷ X) = _
  rw [D.adjoint_comp, D.adjoint_whiskerRight, Category.assoc, ← comp_whiskerRight_assoc, gram a b,
    MonoidalLinear.smul_whiskerRight]
  calc
    _ = scale • ((u ≫ P (out a b) ▷ X) ≫ D.adjoint u) := by
      simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul]
    _ = _ := by rw [fixed, gram (out a b) c, smul_smul]

include idem gram in
private theorem projectedRightSplit_gram (a b c : ι) :
    ((S[a,out b c]) ≫ X ◁ (S[b,c])) ≫ D.adjoint ((S[a,out b c]) ≫ X ◁ (S[b,c])) =
      (scale * scale) • P (out a (out b c)) := by
  let u := S[a,out b c]
  let v := S[b,c]
  have fixed : u ≫ X ◁ P (out b c) = u := by
    simp only [u, Category.assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom, idem, Category.comp_id]
  change (u ≫ X ◁ v) ≫ D.adjoint (u ≫ X ◁ v) = _
  rw [D.adjoint_comp, D.adjoint_whiskerLeft, Category.assoc, ← whiskerLeft_comp_assoc,
    gram b c, MonoidalLinear.whiskerLeft_smul]
  calc
    _ = scale • ((u ≫ X ◁ P (out b c)) ≫ D.adjoint u) := by
      simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul]
    _ = _ := by rw [fixed, gram a (out b c), smul_smul]

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include support in
/-- The two projected splits of the same three ordered labels
agree after the original associator. -/
theorem projectedStrongSplit_coassoc
    (coassoc : Δ ≫ Δ ▷ X ≫ (α_ X X X).hom = Δ ≫ X ◁ Δ) (a b c : ι) :
    (S[out a b,c]) ≫ (S[a,b]) ▷ X ≫ (α_ X X X).hom = (S[a,out b c]) ≫ X ◁ (S[b,c]) := by
  rw [← Category.assoc (S[out a b,c]) ((S[a,b]) ▷ X),
    projected_left_split Δ P out support, projected_right_split Δ P out support]
  simp only [Category.assoc]
  rw [associator_naturality, ← Category.assoc (Δ ▷ X), ← Category.assoc Δ, coassoc]
  exact Category.assoc _ _ _

include support idem gram in
/-- The exact projected split with a nonzero common normalization
gives an associative operation on the labels. -/
theorem fusion_associative_of_strongSplit
    (coassoc : Δ ≫ Δ ▷ X ≫ (α_ X X X).hom = Δ ≫ X ◁ Δ)
    (live : scale ≠ 0) (labels : Function.Injective P) :
    ∀ a b c, out (out a b) c = out a (out b c) := by
  intro a b c
  let left := (S[out a b,c]) ≫ (S[a,b]) ▷ X
  let right := (S[a,out b c]) ≫ X ◁ (S[b,c])
  have common : left ≫ (α_ X X X).hom = right := by
    exact (Category.assoc ..).trans (projectedStrongSplit_coassoc Δ P out support coassoc a b c)
  have compare : left ≫ D.adjoint left = right ≫ D.adjoint right := by
    calc
      _ = (left ≫ (α_ X X X).hom) ≫ D.adjoint (left ≫ (α_ X X X).hom) := by
        simp only [D.adjoint_comp, D.adjoint_associator, Category.assoc, Iso.hom_inv_id_assoc]
      _ = _ := congrArg (fun z => z ≫ D.adjoint z) common
  rw [show left ≫ D.adjoint left = _ from projectedLeftSplit_gram D Δ P out idem scale gram a b c,
    show right ≫ D.adjoint right = _ from projectedRightSplit_gram D Δ P out idem scale gram a b c] at compare
  exact labels (smul_right_injective (X ⟶ X) (mul_ne_zero live live) compare)

/-- Associative fusion with a marked right unit and a surjective
row at each first label gives the group on the original labels. -/
noncomputable abbrev groupOfAssociativeFusionRows (f : ι → ι → ι) (e : ι)
    (assoc : ∀ a b c, f (f a b) c = f a (f b c))
    (row : ∀ a, Function.Surjective (f a))
    (rightUnit : ∀ a, f a e = a) : Group ι := by
  let : Mul ι := ⟨f⟩
  let : One ι := ⟨e⟩
  let : Inv ι := ⟨fun a => Classical.choose (row a e)⟩
  exact Group.ofRightAxioms assoc rightUnit (fun a => Classical.choose_spec (row a e))

end SymPlGH
