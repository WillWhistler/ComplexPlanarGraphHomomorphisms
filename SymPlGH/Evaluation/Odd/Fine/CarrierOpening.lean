module

public import SymPlGH.Evaluation.Odd.Fine.HostOpened
public import SymPlGH.Evaluation.Odd.Fine.TensorPassing
public import SymPlGH.Evaluation.Odd.Fine.WordPassing
public import SymPlGH.Evaluation.Frames.CoordCategory

/-!
# The opening at a component as a faithful monoidal functor Lemma 13.19, Lemmas 13.19 and 13.25

Lemma 13.19 (`F(P) ⊗_K F(Q) ≅ F(P ⊗ Q)`; `I_K ⊗ f` is a bimodule map exactly at naturality for the code),
Lemmas 13.19 and 13.25 (carriers, their tensor product and natural maps), Lemma 15.16 (opened maps are openings
of natural maps of carriers).

On a slot resolution with a component `V Vᴴ` of the reference, the carriers passed by the component form a monoidal
category `PassedCarrier R hV hp`: the maps are the natural matrices (`CodeFamily.Carrier.Hom`), the tensor product is
the tensor product of carriers with the Kronecker product of matrices, the unit is the unit carrier `ℂ`, and the
associator and unitors are the permutation matrices of the reindexings. A component passing two carriers passes their
tensor (`passesCarrier_tensor`) and the unit carrier (`passesCarrier_unitC`). The permutation matrices are the
associator and unitors of the carriers (`permMatrix_prodAssoc`, `permMatrix_punitProd`, `permMatrix_prodPUnit`), and
every law holds on the matrices as in the finite coordinate spaces.

The opening `carrierOpening R hV hp : PassedCarrier R hV hp ⥤ BimCat` sends a carrier to its opened letter `F(P)` and a
natural matrix `f` to `carrierHom f`, of matrix `1_r ⊗ f`. It is monoidal with the comparisons `carrierTensorIso` and
the opened seed `unitCarrierIso` (`carrierTensorIso_natural`, `carrierTensorIso_assoc`, `carrierTensorIso_leftUnit`,
`carrierTensorIso_rightUnit`), and faithful at positive rank (`carrierOpening_faithful`): an identity of openings at
one component is the identity of the carrier matrices (`carrierHom_injective`, `carrierOpening_pullback`,
`carrierOpening_pullback_conj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

section Reindex

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- The associator of the coordinates is the adjoint of the associator of the carriers. -/
theorem permMatrix_prodAssoc :
    Coord.permMatrix (Equiv.prodAssoc X Y Z) = (CodeFamily.Carrier.assocMat X Y Z)ᴴ := by
  ext ⟨x, y, z⟩ ⟨⟨x', y'⟩, z'⟩
  simp only [Coord.permMatrix, Equiv.prodAssoc_apply, conjTranspose_apply, CodeFamily.Carrier.assocMat, of_apply,
    Prod.mk.injEq]
  by_cases h : x' = x ∧ y' = y ∧ z' = z
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  · have h' : ¬ (x = x' ∧ y = y' ∧ z = z') := fun ⟨a, b, c⟩ => h ⟨a.symm, b.symm, c.symm⟩
    simp [h, h']

/-- The inverse associator of the coordinates is the associator of the carriers. -/
theorem permMatrix_prodAssoc_symm :
    Coord.permMatrix (Equiv.prodAssoc X Y Z).symm = CodeFamily.Carrier.assocMat X Y Z := by
  rw [← Coord.permMatrix_conjTranspose, permMatrix_prodAssoc, conjTranspose_conjTranspose]

/-- The left unitor of the coordinates is the left unitor of the carriers. -/
theorem permMatrix_punitProd : Coord.permMatrix (Equiv.punitProd Y) = CodeFamily.Carrier.leftUnitorMat Y := by
  ext y ⟨u, y'⟩
  simp [Coord.permMatrix, CodeFamily.Carrier.leftUnitorMat, eq_comm]

/-- The right unitor of the coordinates is the right unitor of the carriers. -/
theorem permMatrix_prodPUnit : Coord.permMatrix (Equiv.prodPUnit Y) = CodeFamily.Carrier.rightUnitorMat Y := by
  ext y ⟨y', u⟩
  simp [Coord.permMatrix, CodeFamily.Carrier.rightUnitorMat, eq_comm]

/-- **The Kronecker product with the identity of a nonempty index set is injective.** -/
theorem one_kronecker_injective {r : ℕ} (hr : 0 < r) {f g : Matrix Y X ℂ}
    (e : (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f = (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ g) : f = g := by
  ext y x
  have h := congrFun (congrFun e (⟨0, hr⟩, y)) (⟨0, hr⟩, x)
  simpa [kroneckerMap_apply] using h

end Reindex

section CarrierReindex

open CodeFamily.Carrier

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- The associator of the coordinates is natural for the tensor product of carriers. -/
theorem hom_permAssoc (P : F.Carrier X) (Q : F.Carrier Y) (S : F.Carrier Z) :
    Hom ((P.tensor Q).tensor S) (P.tensor (Q.tensor S)) (Coord.permMatrix (Equiv.prodAssoc X Y Z)) := by
  rw [permMatrix_prodAssoc]; exact (Hom.assoc P Q S).adjoint

/-- The inverse reassociation permutation is a carrier map. -/
theorem hom_permAssoc_symm (P : F.Carrier X) (Q : F.Carrier Y) (S : F.Carrier Z) :
    Hom (P.tensor (Q.tensor S)) ((P.tensor Q).tensor S) (Coord.permMatrix (Equiv.prodAssoc X Y Z).symm) := by
  rw [permMatrix_prodAssoc_symm]; exact Hom.assoc P Q S

/-- The left unitor of the coordinates is natural for the unit carrier. -/
theorem hom_permLeftUnit (P : F.Carrier Y) :
    Hom ((unitC F).tensor P) P (Coord.permMatrix (Equiv.punitProd Y)) := by
  rw [permMatrix_punitProd]; exact hom_unitor P

/-- The inverse left unit permutation is a carrier map. -/
theorem hom_permLeftUnit_symm (P : F.Carrier Y) :
    Hom P ((unitC F).tensor P) (Coord.permMatrix (Equiv.punitProd Y).symm) := by
  rw [← Coord.permMatrix_conjTranspose, permMatrix_punitProd]; exact (hom_unitor P).adjoint

/-- The right unitor of the coordinates is natural for the unit carrier. -/
theorem hom_permRightUnit (P : F.Carrier Y) :
    Hom (P.tensor (unitC F)) P (Coord.permMatrix (Equiv.prodPUnit Y)) := by
  rw [permMatrix_prodPUnit]; exact hom_rightUnitor P

/-- The inverse right unit permutation is a carrier map. -/
theorem hom_permRightUnit_symm (P : F.Carrier Y) :
    Hom P (P.tensor (unitC F)) (Coord.permMatrix (Equiv.prodPUnit Y).symm) := by
  rw [← Coord.permMatrix_conjTranspose, permMatrix_prodPUnit]; exact (hom_rightUnitor P).adjoint

end CarrierReindex

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

/-- **A carrier passed by a component**: a carrier of the code family whose compressed passage the component `V Vᴴ`
passes. -/
@[nolint unusedArguments]
structure PassedCarrier (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) : Type 1 where
  /-- The coordinates of the carrier. -/
  Y : Type
  [fin : Fintype Y]
  [dec : DecidableEq Y]
  /-- The carrier. -/
  car : F.Carrier Y
  /-- The component passes the compressed passage of the carrier. -/
  pass : CPass R V car

attribute [instance] PassedCarrier.fin PassedCarrier.dec

namespace PassedCarrier

variable {R hV hp}

/-- **A map of passed carriers**: a matrix natural for the codes. -/
@[ext]
structure Hom (P Q : PassedCarrier R hV hp) where
  /-- The matrix of the map. -/
  mat : Matrix Q.Y P.Y ℂ
  /-- The matrix is natural for the codes. -/
  nat : CodeFamily.Carrier.Hom P.car Q.car mat

/-- The category structure on the passed carrier. -/
instance category : Category.{0} (PassedCarrier R hV hp) where
  Hom := Hom
  id P := ⟨1, CodeFamily.Carrier.Hom.id P.car⟩
  comp f g := ⟨g.mat * f.mat, f.nat.comp g.nat⟩
  id_comp _ := Hom.ext (Matrix.mul_one _)
  comp_id _ := Hom.ext (Matrix.one_mul _)
  assoc _ _ _ := Hom.ext (Matrix.mul_assoc _ _ _).symm

/-- The matrix of a map of passed carriers. -/
abbrev mat {P Q : PassedCarrier R hV hp} (f : P ⟶ Q) : Matrix Q.Y P.Y ℂ := Hom.mat f

/-- The naturality of the matrix of a map of passed carriers. -/
theorem nat {P Q : PassedCarrier R hV hp} (f : P ⟶ Q) : CodeFamily.Carrier.Hom P.car Q.car (mat f) := Hom.nat f

/-- A natural matrix as a map of passed carriers. -/
def ofMat {P Q : PassedCarrier R hV hp} (M : Matrix Q.Y P.Y ℂ) (h : CodeFamily.Carrier.Hom P.car Q.car M) :
    P ⟶ Q :=
  ⟨M, h⟩

/-- Maps of passed carriers are determined by their matrices. -/
@[ext] theorem hom_ext {P Q : PassedCarrier R hV hp} {f g : P ⟶ Q} (h : mat f = mat g) : f = g := Hom.ext h

/-- A map of passed carriers is determined by its matrix. -/
theorem mat_injective {P Q : PassedCarrier R hV hp} : Function.Injective (mat (P := P) (Q := Q)) :=
  fun _ _ h => hom_ext h

/-- The matrix of the map built from a carrier matrix is that matrix. -/
@[simp] theorem mat_ofMat {P Q : PassedCarrier R hV hp} (M : Matrix Q.Y P.Y ℂ)
    (h : CodeFamily.Carrier.Hom P.car Q.car M) : mat (ofMat M h) = M := rfl

/-- The matrix of the identity of a passed carrier is the identity. -/
@[simp] theorem mat_id (P : PassedCarrier R hV hp) : mat (𝟙 P) = 1 := rfl

/-- The matrix of a composite of passed carrier maps is the product. -/
@[simp] theorem mat_comp {P Q S : PassedCarrier R hV hp} (f : P ⟶ Q) (g : Q ⟶ S) :
    mat (f ≫ g) = mat g * mat f := rfl

variable (R hV hp)

/-- **The tensor product of two passed carriers**: a component passing two carriers passes their tensor. -/
abbrev tensorObj (P Q : PassedCarrier R hV hp) : PassedCarrier R hV hp :=
  ⟨P.Y × Q.Y, P.car.tensor Q.car, passesCarrier_tensor R hV hp P.car Q.car P.pass Q.pass⟩

/-- **The unit carrier `ℂ`**, passed by every central projection. -/
abbrev unitObj : PassedCarrier R hV hp :=
  ⟨Unit, CodeFamily.Carrier.unitC F, passesCarrier_unitC R hV hp⟩

variable {R hV hp}

/-- The isomorphism of passed carriers of a reindexing natural for the codes. -/
def permIso {P Q : PassedCarrier R hV hp} (e : P.Y ≃ Q.Y)
    (h : CodeFamily.Carrier.Hom P.car Q.car (Coord.permMatrix e))
    (h' : CodeFamily.Carrier.Hom Q.car P.car (Coord.permMatrix e.symm)) : P ≅ Q where
  hom := ofMat _ h
  inv := ofMat _ h'
  hom_inv_id := hom_ext (Coord.permMatrix_symm_mul e)
  inv_hom_id := hom_ext (Coord.permMatrix_mul_symm e)

/-- The tensor product, unit and structure morphisms on `PassedCarrier R hV hp`. -/
instance monoidalStruct : MonoidalCategoryStruct (PassedCarrier R hV hp) where
  tensorObj := tensorObj R hV hp
  whiskerLeft P _ _ f := ofMat ((1 : Matrix P.Y P.Y ℂ) ⊗ₖ mat f) ((CodeFamily.Carrier.Hom.id P.car).kron (nat f))
  whiskerRight f Q := ofMat (mat f ⊗ₖ (1 : Matrix Q.Y Q.Y ℂ)) ((nat f).kron (CodeFamily.Carrier.Hom.id Q.car))
  tensorHom f g := ofMat (mat f ⊗ₖ mat g) ((nat f).kron (nat g))
  tensorUnit := unitObj R hV hp
  associator P Q S := permIso (P := tensorObj R hV hp (tensorObj R hV hp P Q) S)
    (Q := tensorObj R hV hp P (tensorObj R hV hp Q S)) (Equiv.prodAssoc P.Y Q.Y S.Y)
    (hom_permAssoc P.car Q.car S.car) (hom_permAssoc_symm P.car Q.car S.car)
  leftUnitor P := permIso (P := tensorObj R hV hp (unitObj R hV hp) P) (Equiv.punitProd P.Y)
    (hom_permLeftUnit P.car) (hom_permLeftUnit_symm P.car)
  rightUnitor P := permIso (P := tensorObj R hV hp P (unitObj R hV hp)) (Equiv.prodPUnit P.Y)
    (hom_permRightUnit P.car) (hom_permRightUnit_symm P.car)

/-- The matrix of a tensor product of passed carrier maps is the Kronecker product. -/
@[simp] theorem mat_tensorHom {P₁ Q₁ P₂ Q₂ : PassedCarrier R hV hp} (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) :
    mat (f ⊗ₘ g) = mat f ⊗ₖ mat g := rfl
/-- The matrix of a left whiskering of passed carrier maps is `1 ⊗ₖ mat f`. -/
@[simp] theorem mat_whiskerLeft (P : PassedCarrier R hV hp) {Q S : PassedCarrier R hV hp} (f : Q ⟶ S) :
    mat (P ◁ f) = (1 : Matrix P.Y P.Y ℂ) ⊗ₖ mat f := rfl
/-- The matrix of a right whiskering of passed carrier maps is `mat f ⊗ₖ 1`. -/
@[simp] theorem mat_whiskerRight {P Q : PassedCarrier R hV hp} (f : P ⟶ Q) (S : PassedCarrier R hV hp) :
    mat (f ▷ S) = mat f ⊗ₖ (1 : Matrix S.Y S.Y ℂ) := rfl
/-- The matrix of the associator of passed carriers is the reassociation permutation. -/
@[simp] theorem mat_associator_hom (P Q S : PassedCarrier R hV hp) :
    mat (α_ P Q S).hom = Coord.permMatrix (Equiv.prodAssoc P.Y Q.Y S.Y) := rfl
/-- The matrix of the inverse associator of passed carriers is the inverse reassociation
    permutation. -/
@[simp] theorem mat_associator_inv (P Q S : PassedCarrier R hV hp) :
    mat (α_ P Q S).inv = Coord.permMatrix (Equiv.prodAssoc P.Y Q.Y S.Y).symm := rfl
/-- The matrix of the left unitor of passed carriers is a permutation matrix. -/
@[simp] theorem mat_leftUnitor_hom (P : PassedCarrier R hV hp) :
    mat (λ_ P).hom = Coord.permMatrix (Equiv.punitProd P.Y) := rfl
/-- The matrix of the inverse left unitor of passed carriers is a permutation matrix. -/
@[simp] theorem mat_leftUnitor_inv (P : PassedCarrier R hV hp) :
    mat (λ_ P).inv = Coord.permMatrix (Equiv.punitProd P.Y).symm := rfl
/-- The matrix of the right unitor of passed carriers is a permutation matrix. -/
@[simp] theorem mat_rightUnitor_hom (P : PassedCarrier R hV hp) :
    mat (ρ_ P).hom = Coord.permMatrix (Equiv.prodPUnit P.Y) := rfl
/-- The matrix of the inverse right unitor of passed carriers is a permutation matrix. -/
@[simp] theorem mat_rightUnitor_inv (P : PassedCarrier R hV hp) :
    mat (ρ_ P).inv = Coord.permMatrix (Equiv.prodPUnit P.Y).symm := rfl

/-- The matrix of a map of passed carriers as an arrow of finite coordinate spaces. -/
abbrev coordHom {P Q : PassedCarrier R hV hp} (f : P ⟶ Q) : (⟨P.Y⟩ : Coord) ⟶ ⟨Q.Y⟩ := Coord.ofMat (mat f)

/-- **The carriers passed by a component form a monoidal category**: every law is the law of the finite coordinate
spaces on the matrices. -/
instance monoidal : MonoidalCategory (PassedCarrier R hV hp) := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := fun P Q => hom_ext (congrArg Coord.mat (id_tensorHom_id (C := Coord) ⟨P.Y⟩ ⟨Q.Y⟩)))
  (id_tensorHom := fun _ _ _ _ => rfl)
  (tensorHom_id := fun _ _ => rfl)
  (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => hom_ext (congrArg Coord.mat
    (tensorHom_comp_tensorHom (C := Coord) (coordHom f₁) (coordHom f₂) (coordHom g₁) (coordHom g₂))))
  (associator_naturality := fun f₁ f₂ f₃ => hom_ext (congrArg Coord.mat
    (associator_naturality (C := Coord) (coordHom f₁) (coordHom f₂) (coordHom f₃))))
  (leftUnitor_naturality := fun f => hom_ext (congrArg Coord.mat (leftUnitor_naturality (C := Coord) (coordHom f))))
  (rightUnitor_naturality := fun f => hom_ext (congrArg Coord.mat
    (rightUnitor_naturality (C := Coord) (coordHom f))))
  (pentagon := fun W X Y Z => hom_ext (congrArg Coord.mat (pentagon (C := Coord) ⟨W.Y⟩ ⟨X.Y⟩ ⟨Y.Y⟩ ⟨Z.Y⟩)))
  (triangle := fun X Y => hom_ext (congrArg Coord.mat (triangle (C := Coord) ⟨X.Y⟩ ⟨Y.Y⟩)))

end PassedCarrier

open PassedCarrier

/-- **The opening at a component** (Lemma 13.19): a passed carrier goes to its opened letter `F(P)`, a natural matrix
`f` to its opening `carrierHom f`, of matrix `1 ⊗ f`. -/
def carrierOpening : PassedCarrier R hV hp ⥤ BimCat (cornerRefFrobenius hV) where
  obj P := FO R hV hp P.car P.pass
  map f := carrierHom R hV hp (PassedCarrier.nat f) _ _
  map_id P := carrierHom_id R hV hp P.car P.pass
  map_comp f g := (carrierHom_comp R hV hp (PassedCarrier.nat f) (PassedCarrier.nat g) _ _ _).symm

variable {R hV hp}

/-- The opening of a passed carrier is the opened bimodule of its carrier and passage. -/
@[simp] theorem carrierOpening_obj (P : PassedCarrier R hV hp) :
    (carrierOpening R hV hp).obj P = FO R hV hp P.car P.pass := rfl

/-- The opening of a map of passed carriers is the carrier map of its underlying matrix. -/
@[simp] theorem carrierOpening_map {P Q : PassedCarrier R hV hp} (f : P ⟶ Q) :
    (carrierOpening R hV hp).map f = carrierHom R hV hp (PassedCarrier.nat f) P.pass Q.pass := rfl

/-- The matrix of the opening of a map of passed carriers is `1 ⊗ₖ` its matrix. -/
theorem mat_carrierOpening_map {P Q : PassedCarrier R hV hp} (f : P ⟶ Q) :
    BimCat.mat ((carrierOpening R hV hp).map f) = (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ PassedCarrier.mat f := rfl

variable (R hV hp)

/-- **The opening is monoidal** (Lemma 13.19): the comparisons `F(P) ⊗ F(Q) ≅ F(P ⊗ Q)` and the opened seed
`𝟙 ≅ F(ℂ)`. -/
def carrierOpeningCore : (carrierOpening R hV hp).CoreMonoidal where
  εIso := unitCarrierIso R hV hp (passesCarrier_unitC R hV hp)
  μIso P Q := carrierTensorIso R P.car Q.car hV hp P.pass Q.pass
    (passesCarrier_tensor R hV hp P.car Q.car P.pass Q.pass)
  μIso_hom_natural_left {P Q} f S := by
    have h := carrierTensorIso_natural R hV hp (PassedCarrier.nat f) (CodeFamily.Carrier.Hom.id S.car) P.pass S.pass
      (passesCarrier_tensor R hV hp P.car S.car P.pass S.pass) Q.pass S.pass
      (passesCarrier_tensor R hV hp Q.car S.car Q.pass S.pass)
    rw [carrierHom_id, tensorHom_id] at h
    exact h.symm
  μIso_hom_natural_right {P Q} S f := by
    have h := carrierTensorIso_natural R hV hp (CodeFamily.Carrier.Hom.id S.car) (PassedCarrier.nat f) S.pass P.pass
      (passesCarrier_tensor R hV hp S.car P.car S.pass P.pass) S.pass Q.pass
      (passesCarrier_tensor R hV hp S.car Q.car S.pass Q.pass)
    rw [carrierHom_id, id_tensorHom] at h
    exact h.symm
  associativity P Q S := by
    have e : (carrierOpening R hV hp).map (α_ P Q S).hom =
        carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc P.car Q.car S.car).adjoint
          (passesCarrier_tensor R hV hp _ _ (passesCarrier_tensor R hV hp _ _ P.pass Q.pass) S.pass)
          (passesCarrier_tensor R hV hp _ _ P.pass (passesCarrier_tensor R hV hp _ _ Q.pass S.pass)) :=
      carrierHom_congr R hV hp (PassedCarrier.nat _) _ permMatrix_prodAssoc _ _
    rw [e]
    exact carrierTensorIso_assoc R hV hp P.car Q.car S.car P.pass Q.pass S.pass _ _ _ _
  left_unitality P := by
    have e : (carrierOpening R hV hp).map (λ_ P).hom =
        carrierHom R hV hp (CodeFamily.Carrier.hom_unitor P.car)
          (passesCarrier_tensor R hV hp _ _ (passesCarrier_unitC R hV hp) P.pass) P.pass :=
      carrierHom_congr R hV hp (PassedCarrier.nat _) _ permMatrix_punitProd _ _
    rw [e]
    exact (carrierTensorIso_leftUnit R hV hp P.car _ P.pass _).symm
  right_unitality P := by
    have e : (carrierOpening R hV hp).map (ρ_ P).hom =
        carrierHom R hV hp (CodeFamily.Carrier.hom_rightUnitor P.car)
          (passesCarrier_tensor R hV hp _ _ P.pass (passesCarrier_unitC R hV hp)) P.pass :=
      carrierHom_congr R hV hp (PassedCarrier.nat _) _ permMatrix_prodPUnit _ _
    rw [e]
    exact (carrierTensorIso_rightUnit R hV hp P.car _ P.pass _).symm

/-- `carrierOpening R hV hp` is a monoidal functor. -/
instance carrierOpening_monoidal : (carrierOpening R hV hp).Monoidal := (carrierOpeningCore R hV hp).toMonoidal

variable {R hV hp}

/-- The tensorator of the opening is the carrier tensor isomorphism. -/
@[simp] theorem carrierOpening_μ (P Q : PassedCarrier R hV hp) :
    Functor.LaxMonoidal.μ (carrierOpening R hV hp) P Q =
      (carrierTensorIso R P.car Q.car hV hp P.pass Q.pass
        (passesCarrier_tensor R hV hp P.car Q.car P.pass Q.pass)).hom :=
  rfl

/-- The inverse tensorator of the opening is the inverse carrier tensor isomorphism. -/
@[simp] theorem carrierOpening_δ (P Q : PassedCarrier R hV hp) :
    Functor.OplaxMonoidal.δ (carrierOpening R hV hp) P Q =
      (carrierTensorIso R P.car Q.car hV hp P.pass Q.pass
        (passesCarrier_tensor R hV hp P.car Q.car P.pass Q.pass)).inv :=
  rfl

/-- The unit comparison of the opening is the unit carrier isomorphism. -/
@[simp] theorem carrierOpening_ε :
    Functor.LaxMonoidal.ε (carrierOpening R hV hp) = (unitCarrierIso R hV hp (passesCarrier_unitC R hV hp)).hom :=
  rfl

/-- The inverse unit comparison of the opening is the inverse unit carrier isomorphism. -/
@[simp] theorem carrierOpening_η :
    Functor.OplaxMonoidal.η (carrierOpening R hV hp) = (unitCarrierIso R hV hp (passesCarrier_unitC R hV hp)).inv :=
  rfl

/-! ### Faithfulness at positive rank -/

/-- **Openings at a component of positive rank determine the natural matrices**: `1_r ⊗ f = 1_r ⊗ g` with `r > 0`. -/
theorem carrierHom_injective (hr : 0 < r) {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {P : F.Carrier Y} {Q : F.Carrier Z} {f g : Matrix Z Y ℂ} (hf : CodeFamily.Carrier.Hom P Q f)
    (hg : CodeFamily.Carrier.Hom P Q g) (pP : CPass R V P) (pQ : CPass R V Q)
    (e : carrierHom R hV hp hf pP pQ = carrierHom R hV hp hg pP pQ) : f = g :=
  one_kronecker_injective hr (congrArg BimCat.mat e)

/-- **The opening at a component of positive rank is faithful.** -/
theorem carrierOpening_faithful (hr : 0 < r) : (carrierOpening R hV hp).Faithful where
  map_injective {P Q} f g e := hom_ext (carrierHom_injective hr (nat f) (nat g) P.pass Q.pass e)

/-- `carrierOpening R hV hp` is a faithful functor. -/
instance carrierOpening_faithful_of_fact [Fact (0 < r)] : (carrierOpening R hV hp).Faithful :=
  carrierOpening_faithful Fact.out

/-- **The pullback**: an identity of openings of two maps of passed carriers at a component of positive rank is the
identity of their matrices. -/
theorem carrierOpening_pullback (hr : 0 < r) {P Q : PassedCarrier R hV hp} {f g : P ⟶ Q}
    (e : (carrierOpening R hV hp).map f = (carrierOpening R hV hp).map g) : PassedCarrier.mat f = PassedCarrier.mat g :=
  carrierHom_injective hr (nat f) (nat g) P.pass Q.pass e

end SymPlGH.Evaluation.Odd.Fine
