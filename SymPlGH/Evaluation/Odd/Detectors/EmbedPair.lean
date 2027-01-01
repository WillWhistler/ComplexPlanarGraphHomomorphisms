module

public import SymPlGH.Evaluation.Odd.Detectors.EnvelopeDagger
public import SymPlGH.Core.Matrix.MatrixEnvelopeEmbedding
public import SymPlGH.Tensor.Symmetry.Pairs

/-!
# Conjugate pairs of one-summand objects of the matrix envelope

Section 44 (sums are formal, and each chain is self-dual by its Frobenius
pairing): a conjugate pair of an object of `C` is one of its one-summand object in `Mat_ C`, with the
same cups as the single blocks (`embedPair`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Envelope

open CategoryTheory MonoidalCategory SymPlGH.MatrixEnvelope SymPlGH.Tensor.Symmetry
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

local notation "E" => Mat_.embedding C

/-- `((E).obj X).ι` has exactly one element. -/
local instance uniqueEmb (X : C) : Unique ((E).obj X).ι := inferInstanceAs (Unique Unit)

/-- `(𝟙_ (Mat_ C)).ι` has exactly one element. -/
local instance uniqueUnit : Unique (𝟙_ (Mat_ C)).ι := inferInstanceAs (Unique Unit)

/-- `(X ⊗ Y).ι` has exactly one element. -/
local instance uniqueTensor (X Y : Mat_ C) [Unique X.ι] [Unique Y.ι] : Unique (X ⊗ Y).ι := by
  change Unique (X.ι × Y.ι)
  exact ⟨⟨(default, default)⟩, fun i => Subsingleton.elim i _⟩

/-- The entries of the identity of a one-summand object are identities. -/
theorem id_entry (X : C) (i j : ((E).obj X).ι) : (𝟙 ((E).obj X) : Mat_.Hom _ _) i j = 𝟙 X := by
  obtain rfl : i = j := Subsingleton.elim _ _
  exact Mat_.id_apply_self ((E).obj X) i

/-- The inverse entry of an isomorphism between one-summand objects. -/
theorem inv_entry {A B : Mat_ C} [Unique A.ι] [Unique B.ι] (e : A ≅ B) (i : A.ι) (j : B.ι)
    {g : A.X i ⟶ B.X j} [IsIso g] (hg : (e.hom : Mat_.Hom A B) i j = g) :
    (e.inv : Mat_.Hom B A) j i = inv g := by
  have h := congrFun (congrFun (congrArg (fun f : A ⟶ A => (f : Mat_.Hom A A)) e.hom_inv_id) i) i
  simp only [Mat_.comp_apply, Fintype.sum_unique, Mat_.id_apply_self] at h
  obtain rfl : j = default := Subsingleton.elim _ _
  rw [hg] at h
  rw [← cancel_epi g, h, IsIso.hom_inv_id]

/-- The entries of the associator of one-summand objects are associators. -/
theorem assoc_hom_entry (X Y Z : C) (i j) :
    ((α_ ((E).obj X) ((E).obj Y) ((E).obj Z)).hom : Mat_.Hom _ _) i j = (α_ X Y Z).hom := by
  obtain rfl : j = (Equiv.prodAssoc Unit Unit Unit) i := Subsingleton.elim _ _
  exact route_apply (X := ((E).obj X ⊗ (E).obj Y) ⊗ (E).obj Z) (Y := (E).obj X ⊗ ((E).obj Y ⊗ (E).obj Z))
    (Equiv.prodAssoc Unit Unit Unit) (fun _ => (α_ X Y Z).hom) i

/-- The entries of the inverse associator of one-summand objects are inverse associators. -/
theorem assoc_inv_entry (X Y Z : C) (i j) :
    ((α_ ((E).obj X) ((E).obj Y) ((E).obj Z)).inv : Mat_.Hom _ _) i j = (α_ X Y Z).inv :=
  (inv_entry _ j i (assoc_hom_entry X Y Z j i)).trans (IsIso.Iso.inv_hom _)

/-- The entries of the left unitor of a one-summand object are left unitors. -/
theorem leftUnitor_hom_entry (X : C) (i j) :
    ((λ_ ((E).obj X)).hom : Mat_.Hom _ _) i j = (λ_ X).hom := by
  obtain rfl : j = (Equiv.uniqueProd Unit Unit) i := Subsingleton.elim _ _
  exact route_apply (X := 𝟙_ (Mat_ C) ⊗ (E).obj X) (Y := (E).obj X) (Equiv.uniqueProd Unit Unit)
    (fun _ => (λ_ X).hom) i

/-- The entries of the inverse left unitor of a one-summand object are inverse left unitors. -/
theorem leftUnitor_inv_entry (X : C) (i j) :
    ((λ_ ((E).obj X)).inv : Mat_.Hom _ _) i j = (λ_ X).inv :=
  (inv_entry _ j i (leftUnitor_hom_entry X j i)).trans (IsIso.Iso.inv_hom _)

/-- The entries of the right unitor of a one-summand object are right unitors. -/
theorem rightUnitor_hom_entry (X : C) (i j) :
    ((ρ_ ((E).obj X)).hom : Mat_.Hom _ _) i j = (ρ_ X).hom := by
  obtain rfl : j = (Equiv.prodUnique Unit Unit) i := Subsingleton.elim _ _
  exact route_apply (X := (E).obj X ⊗ 𝟙_ (Mat_ C)) (Y := (E).obj X) (Equiv.prodUnique Unit Unit)
    (fun _ => (ρ_ X).hom) i

/-- The entries of the inverse right unitor of a one-summand object are inverse right unitors. -/
theorem rightUnitor_inv_entry (X : C) (i j) :
    ((ρ_ ((E).obj X)).inv : Mat_.Hom _ _) i j = (ρ_ X).inv :=
  (inv_entry _ j i (rightUnitor_hom_entry X j i)).trans (IsIso.Iso.inv_hom _)

/-- The entry of a left whiskering `A ◁ f` in the matrix envelope at `(i, j)` is the entry of the
    identity of `A` tensored with the entry of `f`. -/
theorem whiskerLeft_entry (A : Mat_ C) {B B' : Mat_ C} (f : B ⟶ B') (i : (A ⊗ B).ι) (j : (A ⊗ B').ι) :
    ((A ◁ f : A ⊗ B ⟶ A ⊗ B') : Mat_.Hom _ _) i j = (𝟙 A : Mat_.Hom A A) i.1 j.1 ⊗ₘ f i.2 j.2 := rfl

/-- The entry of a right whiskering `f ▷ B` in the matrix envelope at `(i, j)` is the entry of `f`
    tensored with the entry of the identity of `B`. -/
theorem whiskerRight_entry {A A' : Mat_ C} (f : A ⟶ A') (B : Mat_ C) (i : (A ⊗ B).ι) (j : (A' ⊗ B).ι) :
    ((f ▷ B : A ⊗ B ⟶ A' ⊗ B) : Mat_.Hom _ _) i j = f i.1 j.1 ⊗ₘ (𝟙 B : Mat_.Hom B B) i.2 j.2 := rfl

/-- A map out of the unit with one block. -/
def unitMap {Y : Mat_ C} (f : ∀ j, 𝟙_ C ⟶ Y.X j) : 𝟙_ (Mat_ C) ⟶ Y := fun _ j => f j

end SymPlGH.Evaluation.Odd.Detectors.Envelope
