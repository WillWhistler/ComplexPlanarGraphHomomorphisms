module

public import SymPlGH.Evaluation.Symmetric.StructuralPaletteClosed

/-!
# Lemma 17.16(b): the simple wires of `S⁺` and their group

For symmetry inputs `S` with the structural pointed palette, let `S⁺` be the completed second opening
`Karoubi (Opened (centralImage J) S.fib)`. Then (Lemma 17.16(b)):

* its closed diagrams are numbers: the unit is scalar simple;
* a wire is simple (scalar simple) exactly when it is invertible;
* the isomorphism types of the simple wires (`InvertibleLabel`) form a finite abelian group
  (`invertibleLabel_mul_comm`, the braiding);
* the total grade maps this group onto the grading group, and the kernel is trivial or consists of the unit and
  one odd wire of grade zero (`NeutralKernel`: a transparent fermion of twist `-1`).

`hiddenStructure_simpleWires` states the clause in full.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric

universe u v w

section Braided

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [BraidedCategory K]

/-- In a braided category the invertible labels commute. -/
theorem invertibleLabel_mul_comm (a b : InvertibleLabel K) : a * b = b * a :=
  InvertibleLabel.eq_iff_iso.mpr
    ⟨(InvertibleLabel.tensorIso a b).symm ≪≫ β_ a.obj b.obj ≪≫ InvertibleLabel.tensorIso b a⟩

end Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C]
  [IsIdempotentComplete C]
variable {Γ : Type w} [CommGroup Γ] [Fintype Γ] {D : GradeProjectors C Γ}
  {T : D.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y)}

variable (S : SymmetryInput D T monodromy)

local instance hsOpenedMonoidal : MonoidalCategory (Opened (centralImage (D.evenCenter T)) S.fib) :=
  monoidalOpened (D.evenCenter T) S.fib
local instance hsOpenedPreadditive : MonoidalPreadditive (Opened (centralImage (D.evenCenter T)) S.fib) :=
  monoidal_opened_preadditive (D.evenCenter T) S.fib
local instance hsOpenedLinear : MonoidalLinear ℂ (Opened (centralImage (D.evenCenter T)) S.fib) :=
  monoidal_opened_linear (D.evenCenter T) S.fib
local instance hsOpenedLeftRigid : LeftRigidCategory (Opened (centralImage (D.evenCenter T)) S.fib) :=
  openedLeftRigid (D.evenCenter T) S.fib
local instance hsOpenedBraided : BraidedCategory (Opened (centralImage (D.evenCenter T)) S.fib) :=
  braidedOpenedOfNeutral (D.evenCenter T) S.fib T (D.evenCenter_neutral T) (D.evenCenter_passage T)
local instance hsKaroubiMonoidal : MonoidalCategory (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)) :=
  IdempotentCompletion.monoidal
local instance hsKaroubiLinear : Linear ℂ (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)) :=
  karoubiLinear ℂ
local instance hsKaroubiPreadditive :
    MonoidalPreadditive (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)) := karoubi_monoidal_preadditive
local instance hsKaroubiMonoidalLinear :
    MonoidalLinear ℂ (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)) := karoubi_monoidal_linear
local instance hsKaroubiLeftRigid : LeftRigidCategory (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)) :=
  IdempotentCompletion.leftRigid
local instance hsKaroubiBraided : BraidedCategory (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)) :=
  IdempotentCompletion.braided

/-- **Lemma 17.16(b)**: in the completed second opening `S⁺` of symmetry inputs with the structural pointed
palette, the closed diagrams are numbers; a wire is simple exactly when it is invertible; the isomorphism types of
the simple wires form a finite abelian group; the total grade maps it onto the grading group; and the kernel is
trivial or consists of the unit and one odd wire of grade zero (a transparent fermion of twist `-1`). -/
theorem hiddenStructure_simpleWires (hS : StructuralPointedPalette S) :
    ScalarSimple (𝟙_ (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib))) ∧
      (∀ X : Karoubi (Opened (centralImage (D.evenCenter T)) S.fib),
        ScalarSimple X ↔ Nonempty (TensorInverse X)) ∧
      (∀ a b : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)), a * b = b * a) ∧
      Finite (InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib))) ∧
      Function.Surjective ((GradeProjectors.toStructuralGrading
        (GradeProjectors.karoubi (GradeProjectors.opened (D.evenCenter T) S.fib D
          (D.evenCenter_neutral T)))).labelGrade
          (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib)) ∧
      (GradeProjectors.toStructuralGrading
        (GradeProjectors.karoubi (GradeProjectors.opened (D.evenCenter T) S.fib D
          (D.evenCenter_neutral T)))).NeutralKernel
          (openedKaroubiBalancedOfMonodromySum (D.evenCenter T) S.fib T D (D.evenCenter_neutral T)
            (D.evenCenter_neutral T) (D.evenCenter_even T) (D.evenCenter_passage T) monodromy)
          (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib) := by
  obtain ⟨inv, onto, kernel, fin, -, -⟩ := hS
  exact ⟨openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib,
    fun X => ⟨fun h => inv X h, fun ⟨h⟩ => InvertibleLabel.scalarSimple_of_tensorInverse h
      (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib)⟩,
    invertibleLabel_mul_comm, fin, onto, kernel⟩

end SymPlGH.Paper.OddMoment
