module

public import SymPlGH.Evaluation.Symmetric.CodeExtras
public import SymPlGH.Evaluation.Symmetric.ExtensionLift
public import SymPlGH.Evaluation.Symmetric.CodeExtension

/-!
# The first opening inside the ambient with the extras, when every sector passes the extras

See Section 17. If every
sector of the first opening passes the extras, the central functor lifts to the ranges with the
extras (`extJ`), braided, with central image the inclusion of the old one on the nose (`extτ`,
monoidal). The passages are carried along, the comparisons and the half-braidings stay unitary, and
the sectors keep their daggers. With the compatibility of the change of ambient with the coend
daggers (`ExtMapAdjoint`) this is an extension of the first opening (`extensionOf`). For a
realization of the literal code category and extras passed by the code every sector passes the
extras (`CodeRealization.sector_passesExtras`), giving `CodeRealization.extension`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin) (E : Word Unit → Word Unit → Type)
  (t : ∀ {X Y : Word Unit}, E X Y → Word.Mat F₁.dim X Y)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := E) (t := t) ((centralImage K.J).obj A))

/-- **The central functor of the first opening with the extras.** -/
abbrev extJ : K.S ⥤ Center (ExtRanges (extendAlphabet F₁ E t)) := extLift K.J hG

/-- The central functor with the extras is braided. -/
@[instance_reducible]
def extJBraided : (K.extJ E t hG).Braided := extLiftBraided K.J hG K.passage_forward

attribute [local instance] extJBraided

/-- The central image with the extras is the inclusion of the central image. -/
def extτ : centralImage (K.extJ E t hG) ≅ centralImage K.J ⋙ rangeInclusion E t Φ :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The extension transformation is monoidal. -/
theorem extτ_monoidal : NatTrans.IsMonoidal (K.extτ E t hG).hom where
  unit := by
    change (𝟙 _ ≫ (rangeInclusion E t Φ).map (Functor.LaxMonoidal.ε (centralImage K.J))) ≫ 𝟙 _ =
      𝟙 _ ≫ (rangeInclusion E t Φ).map (Functor.LaxMonoidal.ε (centralImage K.J))
    rw [Category.id_comp, Category.comp_id]
  tensor A B := by
    change (𝟙 _ ≫ (rangeInclusion E t Φ).map (Functor.LaxMonoidal.μ (centralImage K.J) A B)) ≫ 𝟙 _ =
      (𝟙 ((rangeInclusion E t Φ).obj ((centralImage K.J).obj A)) ⊗ₘ
        𝟙 ((rangeInclusion E t Φ).obj ((centralImage K.J).obj B))) ≫
        (𝟙 _ ≫ (rangeInclusion E t Φ).map (Functor.LaxMonoidal.μ (centralImage K.J) A B))
    rw [id_tensorHom_id, Category.id_comp, Category.comp_id, Category.id_comp]
    erw [Category.id_comp]

attribute [local instance] extτ_monoidal

/-- The extension preserves the sector passages. -/
theorem ext_passage : PreservesSectorPassage (K := rangeInclusion E t Φ) (J := K.J)
    (J' := K.extJ E t hG) (K.extτ E t hG) := by
  intro A Z
  change (extBraid (hG A) ((rangeInclusion E t Φ).obj Z)).hom ≫
      (rangeInclusion E t Φ).obj Z ◁ 𝟙 _ ≫ 𝟙 _ =
    𝟙 _ ▷ (rangeInclusion E t Φ).obj Z ≫ 𝟙 _ ≫ (rangeInclusion E t Φ).map (centralPassage K.J A Z).hom
  simp only [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  rw [extBraid_incl, K.passage_forward]
  erw [Category.id_comp]
  rfl

/-- The extension preserves adjoints. -/
theorem ext_preserves {A B : K.S} (f : A ⟶ B) :
    (extRangeDagger (extendAlphabet F₁ E t)).adjoint ((centralImage (K.extJ E t hG)).map f) =
      (centralImage (K.extJ E t hG)).map (K.daggerS.adjoint f) :=
  (rangeInclusion_adjoint E t Φ ((centralImage K.J).map f)).trans
    (congrArg (rangeInclusion E t Φ).map (K.daggerFibre.preserves f))

/-- The unitor of the extension is unitary. -/
theorem ext_unit_unitary : (extRangeDagger (extendAlphabet F₁ E t)).adjoint
    (Functor.LaxMonoidal.ε (centralImage (K.extJ E t hG))) =
      Functor.OplaxMonoidal.η (centralImage (K.extJ E t hG)) := by
  change (extRangeDagger (extendAlphabet F₁ E t)).adjoint
      (𝟙 _ ≫ (rangeInclusion E t Φ).map (Functor.LaxMonoidal.ε (centralImage K.J))) =
    (rangeInclusion E t Φ).map (Functor.OplaxMonoidal.η (centralImage K.J)) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact (rangeInclusion_adjoint E t Φ _).trans
    (congrArg (rangeInclusion E t Φ).map K.daggerFibre.unitUnitary)

/-- The tensorators of the extension are unitary. -/
theorem ext_tensor_unitary (A B : K.S) : (extRangeDagger (extendAlphabet F₁ E t)).adjoint
    (Functor.OplaxMonoidal.δ (centralImage (K.extJ E t hG)) A B) =
      Functor.LaxMonoidal.μ (centralImage (K.extJ E t hG)) A B := by
  change (extRangeDagger (extendAlphabet F₁ E t)).adjoint
      ((rangeInclusion E t Φ).map (Functor.OplaxMonoidal.δ (centralImage K.J) A B) ≫ 𝟙 _) =
    𝟙 _ ≫ (rangeInclusion E t Φ).map (Functor.LaxMonoidal.μ (centralImage K.J) A B)
  rw [Category.id_comp, Category.comp_id]
  exact (rangeInclusion_adjoint E t Φ _).trans
    (congrArg (rangeInclusion E t Φ).map (K.daggerFibre.tensorUnitary A B))

/-- The passages of the extension are unitary. -/
theorem ext_passage_unitary (A : K.S) (Z : ExtRanges (extendAlphabet F₁ E t)) :
    (extRangeDagger (extendAlphabet F₁ E t)).adjoint (centralPassage (K.extJ E t hG) A Z).hom =
      (centralPassage (K.extJ E t hG) A Z).inv :=
  extBraid_unitary (hG A) Z

/-- The conjugate fibre of the opening with the extras. -/
def extDaggerFibre : DaggerFibre K.daggerS (extRangeDagger (extendAlphabet F₁ E t))
    (centralImage (K.extJ E t hG)) K.fib :=
  ⟨K.daggerFibre.vectors, K.ext_preserves E t hG, K.ext_unit_unitary E t hG, K.ext_tensor_unitary E t hG,
    K.daggerFibre.doubleVector, K.daggerFibre.tensorVector⟩

/-- **The change of ambient commutes with the coend daggers.** -/
def ExtMapAdjoint : Prop :=
  letI := monoidalOpened (K.extJ E t hG) K.fib
  ∀ {A B : K.Opened₁} (f : A ⟶ B),
    (mapOpened (centralImage K.J) (centralImage (K.extJ E t hG)) (rangeInclusion E t Φ)
        (K.extτ E t hG) K.fib).map (K.openedDagger.adjoint f) =
      (daggerMonoidalOpened (K.extDaggerFibre E t hG) (K.ext_passage_unitary E t hG)).adjoint
        ((mapOpened (centralImage K.J) (centralImage (K.extJ E t hG)) (rangeInclusion E t Φ)
          (K.extτ E t hG) K.fib).map f)

/-- **The extension of the first opening by extras passed by every sector.** -/
def extensionOf (hadj : K.ExtMapAdjoint E t hG) : K.Extension where
  E := E
  t := t
  J' := K.extJ E t hG
  J'_braided := K.extJBraided E t hG
  τ := K.extτ E t hG
  τ_monoidal := K.extτ_monoidal E t hG
  passage := K.ext_passage E t hG
  preserves' := K.ext_preserves E t hG
  unitUnitary' := K.ext_unit_unitary E t hG
  tensorUnitary' := K.ext_tensor_unitary E t hG
  passage_unitary' := K.ext_passage_unitary E t hG
  map_adjoint := hadj

end SymPlGH.Evaluation.Symmetric.CodeOpeningData

namespace SymPlGH.Evaluation.Symmetric.CodeRealization

open SymPlGH.Decision.Spaces

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {n : ℕ} {x₀ : Fin n} (R : CodeRealization Φ Kin n x₀) (X : CodeExtras Φ Kin)

/-- **The extension of the first opening of a realized code by extras passed by the code.** -/
def extension (hadj : R.toData.ExtMapAdjoint X.E X.t (fun A => R.sector_passesExtras X A)) :
    R.toData.Extension :=
  R.toData.extensionOf X.E X.t (fun A => R.sector_passesExtras X A) hadj

end SymPlGH.Evaluation.Symmetric.CodeRealization
