module

public import SymPlGH.Evaluation.Odd.Detectors.Padded

/-!
# The padding of the proof of Lemma 15.16 (the ordinary passage)

Lemma 15.16 and its proof, the padding: with `M := pW`, `H := Wᵛ p` and the `pK`-bimodule `Z_T := M T H`,
under the seed identification `pP = p𝒜` the two free presentations are `pK ⊗ D_L` and `D_L ⊗ pK`, the cut `p`
passing `D_L`; conjugating the padded relative crossing by the two presentations gives the ordinary unitary
`D_L ⊗ Z_T → Z_T ⊗ D_L`; and for (a)–(b): the two pads are faithful (Lemma 15.17), so `f^+ ≠ 0` when `f ≠ 0`,
and cancelling the common passages through `M` on the input and through `H` on the output leaves the required
identity tensored by `1_M` and `1_H`, which cancel.

`PaddingData X` records what the support-pair instance supplies, in ordinary coordinates
(`Frames.Coord`):

* `padObj A`: the ordinary coordinates of the padded object `M A H`; `padMap f = 1_M f 1_H`,
  `ℂ`-linear, functorial, preserving adjoints, and injective (the faithful pads of Lemma 15.17
  together with the cancellation Lemma 15.16);
* `Xo`: the ordinary coordinates of the probe; the free presentations of Lemma 15.16,
  `presL A : M (X ⊗ A) H ≅ Xo ⊗ M A H` and `presR A : M (A ⊗ X) H ≅ M A H ⊗ Xo`, unitary and natural
  for the padded maps.

`PaddingData.toPaddedReading` builds from it the `PaddedReading` of the projection and anchor rules:
the ordinary passages are the padded passages read through the presentations.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Frames
  LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

/-- **The padding at a support pair** (Lemmas 15.16 and 15.17). -/
structure PaddingData (d : MonoidalDagger C) (X : C) where
  /-- Ordinary coordinates of the padded object `M A H`. -/
  padObj : C → Coord
  /-- The padded map `1_M f 1_H`. -/
  padMap : ∀ {A B : C}, (A ⟶ B) →ₗ[ℂ] (padObj A ⟶ padObj B)
  padMap_id : ∀ A : C, padMap (𝟙 A) = 𝟙 (padObj A)
  padMap_comp : ∀ {A B E : C} (f : A ⟶ B) (g : B ⟶ E), padMap (f ≫ g) = padMap f ≫ padMap g
  padMap_adjoint : ∀ {A B : C} (f : A ⟶ B), padMap (d.adjoint f) = Coord.dagger.adjoint (padMap f)
  /-- The pads are faithful and cancel (Lemma 15.17, Lemma 15.16). -/
  padMap_injective : ∀ {A B : C}, Function.Injective (padMap (A := A) (B := B))
  /-- Ordinary coordinates of the probe. -/
  Xo : Coord
  /-- The free presentation on the left (Lemma 15.16): `M (X ⊗ A) H ≅ Xo ⊗ M A H`. -/
  presL : ∀ A : C, padObj (X ⊗ A) ≅ Xo ⊗ padObj A
  /-- The free presentation on the right through the old passage: `M (A ⊗ X) H ≅ M A H ⊗ Xo`. -/
  presR : ∀ A : C, padObj (A ⊗ X) ≅ padObj A ⊗ Xo
  presL_unitary : ∀ A, Coord.dagger.adjoint (presL A).hom = (presL A).inv
  presR_unitary : ∀ A, Coord.dagger.adjoint (presR A).hom = (presR A).inv
  presL_natural : ∀ {A B : C} (f : A ⟶ B),
    padMap (X ◁ f) = (presL A).hom ≫ (Xo ◁ padMap f) ≫ (presL B).inv
  presR_natural : ∀ {A B : C} (f : A ⟶ B),
    padMap (f ▷ X) = (presR A).hom ≫ (padMap f ▷ Xo) ≫ (presR B).inv

namespace PaddingData

variable {X : C} (Pd : PaddingData d X)

/-- The padded square `X ⊗ A → B ⊗ X` read through the presentations. -/
def readSq {A B : C} (F : X ⊗ A ⟶ B ⊗ X) : Pd.Xo ⊗ Pd.padObj A ⟶ Pd.padObj B ⊗ Pd.Xo :=
  (Pd.presL A).inv ≫ Pd.padMap F ≫ (Pd.presR B).hom

/-- The padded reading of maps of the square is injective. -/
theorem readSq_injective {A B : C} : Function.Injective (Pd.readSq (A := A) (B := B)) := by
  intro F G h
  apply Pd.padMap_injective
  have := congrArg (fun k => (Pd.presL A).hom ≫ k ≫ (Pd.presR B).inv) h
  simpa [readSq] using this

/-- **The ordinary passage** of the probe through the padded word. -/
def ordinaryPassage {A : C} (r : Passage d X A) : Passage Coord.dagger Pd.Xo (Pd.padObj A) where
  map := Pd.readSq r.map
  unitary_left := by
    have h : Coord.dagger.adjoint (Pd.readSq r.map) =
        (Pd.presR A).inv ≫ Pd.padMap (d.adjoint r.map) ≫ (Pd.presL A).hom := by
      rw [readSq, Coord.dagger.adjoint_comp, Coord.dagger.adjoint_comp, Pd.presR_unitary,
        ← Pd.padMap_adjoint, ← Pd.presL_unitary, Coord.dagger.adjoint_adjoint, Category.assoc]
    rw [h, readSq]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (Pd.padMap r.map), ← Pd.padMap_comp, r.unitary_left, Pd.padMap_id,
      Category.id_comp, Iso.inv_hom_id]
  unitary_right := by
    have h : Coord.dagger.adjoint (Pd.readSq r.map) =
        (Pd.presR A).inv ≫ Pd.padMap (d.adjoint r.map) ≫ (Pd.presL A).hom := by
      rw [readSq, Coord.dagger.adjoint_comp, Coord.dagger.adjoint_comp, Pd.presR_unitary,
        ← Pd.padMap_adjoint, ← Pd.presL_unitary, Coord.dagger.adjoint_adjoint, Category.assoc]
    rw [h, readSq]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (Pd.padMap (d.adjoint r.map)), ← Pd.padMap_comp, r.unitary_right,
      Pd.padMap_id, Category.id_comp, Iso.inv_hom_id]

/-- **The padded reading** of a family of passages of `X`. -/
def toPaddedReading {ι : Type} (obj : ι → C) (r : ∀ i, Passage d X (obj i)) :
    PaddedReading X obj r where
  Xo := Pd.Xo
  Z i := Pd.padObj (obj i)
  ro i := Pd.ordinaryPassage (r i)
  pad f := Pd.padMap f
  pad_comp f g := Pd.padMap_comp f g
  pad_ne f hf h := hf (Pd.padMap_injective (by rw [h, map_zero]))
  readSq F := Pd.readSq F
  readSq_injective := fun {_ _} => Pd.readSq_injective
  read_left f := by
    change (Pd.presL _).inv ≫ Pd.padMap ((X ◁ f) ≫ (r _).map) ≫ (Pd.presR _).hom = _
    rw [Pd.padMap_comp, Pd.presL_natural]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  read_right f := by
    change (Pd.presL _).inv ≫ Pd.padMap ((r _).map ≫ (f ▷ X)) ≫ (Pd.presR _).hom = _
    rw [Pd.padMap_comp, Pd.presR_natural]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ordinaryPassage, readSq]

end PaddingData

end SymPlGH.Evaluation.Odd.Detectors
