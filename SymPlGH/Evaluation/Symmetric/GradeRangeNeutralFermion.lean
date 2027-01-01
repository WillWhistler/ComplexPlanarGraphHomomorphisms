module

public import SymPlGH.Evaluation.Symmetric.GradeRangeSplitGraded

/-!
# The neutral objects of the completed structural opening are resolved by the unit and the fermion

See Lemma 17.16: the labels form a finite abelian group with a surjection onto `Γ` whose kernel is trivial or `{1,
f}`; the even part of a neutral object splits into units with trivial passage, and its odd part, if present, into
copies of the central fermion. Outside the plain case the neutral labels
of the completed second opening `K` of a structural pointed palette are the identity and the neutral fermion label
`f` (`neutral_label_eq_or`). A neutral object `V` of `K` is the range of its neutral grade projector, which is a
finite sum of terms through labels of the neutral grade (`gradeProjection_split_graded`); so `V` is resolved by copies
of the unit and of `f` (`neutral_resolution_fermion`). The grade projectors, natural and orthogonal, supply the
vanishing of the terms through labels of other grades.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening

universe u v w

section Generic

variable {Q : Type*} [Category Q] [Preadditive Q]

/-- **A resolution through objects each isomorphic to one of a family** is a resolution through the family. -/
theorem finiteResolution_of_sum_iso {ι : Type*} {Lt : ι → Q} {X : Q} {n : ℕ} {Y : Fin n → Q}
    (π : ∀ j, X ⟶ Y j) (e : ∀ j, Y j ⟶ X) (h : ∑ j, π j ≫ e j = 𝟙 X) (hiso : ∀ j, ∃ b, Nonempty (Y j ≅ Lt b)) :
    FiniteResolution Lt X := by
  choose b i using hiso
  refine ⟨n, b, fun j => π j ≫ (i j).some.hom, fun j => (i j).some.inv ≫ e j, ?_⟩
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h

end Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C]
  [IsIdempotentComplete C]
variable {Γ : Type w} [CommGroup Γ] [Fintype Γ] {D : GradeProjectors C Γ}
  {T : D.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y)}

local notation "J" => GradeProjectors.evenCenter D T
local notation "sectorNeutral" => GradeProjectors.evenCenter_neutral D T
local notation "sectorEven" => GradeProjectors.evenCenter_even D T

variable (S : SymmetryInput D T monodromy)

local notation "O" => Opened (centralImage (J)) S.fib
local notation "K" => Karoubi O

attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

local notation "DK" => GradeProjectors.karoubi (GradeProjectors.opened (J) S.fib D sectorNeutral)

/-- **Outside the plain case the neutral labels are the identity and the neutral fermion label** (Lemma 17.16). -/
theorem neutral_label_eq_or (hS : StructuralPointedPalette S) {fl : InvertibleLabel K}
    (hf : (GradeProjectors.toStructuralGrading (DK)).NeutralFermion
      (openedKaroubiBalancedOfMonodromySum (J) S.fib T D sectorNeutral sectorNeutral sectorEven
        (D.evenCenter_passage T) monodromy) (openedKaroubiUnit_scalarSimple (J) S.fib) fl)
    (a : InvertibleLabel K)
    (ha : (GradeProjectors.toStructuralGrading (DK)).labelGrade (openedKaroubiUnit_scalarSimple (J) S.fib) a = 1) :
    a = 1 ∨ a = fl := by
  rcases hS.2.2.1 with plain | ⟨f', _, hk⟩
  · exact absurd (plain fl hf.grade_one) hf.ne_one
  · rcases hk fl hf.grade_one with h1 | h1
    · exact absurd h1 hf.ne_one
    · rw [h1]
      exact hk a ha

/-- **A neutral object of the completed second opening is resolved by copies of the unit and of the neutral
fermion label** (Lemma 17.16). -/
theorem neutral_resolution_fermion (hS : StructuralPointedPalette S) {fl : InvertibleLabel K}
    (hf : (GradeProjectors.toStructuralGrading (DK)).NeutralFermion
      (openedKaroubiBalancedOfMonodromySum (J) S.fib T D sectorNeutral sectorNeutral sectorEven
        (D.evenCenter_passage T) monodromy) (openedKaroubiUnit_scalarSimple (J) S.fib) fl)
    (V : K) (hV : ((DK).projection 1).app V = 𝟙 V) :
    FiniteResolution (fun b : Bool => if b then (IdempotentCompletion.liftFunctor (𝟭 O)).obj fl.obj else 𝟙_ K) V := by
  obtain ⟨m, l, π, ι, hl, h⟩ := gradeProjection_split_graded S hS 1 V
  refine finiteResolution_of_sum_iso π ι (h.symm.trans hV) fun j => ?_
  rcases neutral_label_eq_or S hS hf (l j) (hl j) with h1 | h1
  · refine ⟨false, ⟨?_⟩⟩
    rw [h1]
    exact (IdempotentCompletion.liftFunctor (𝟭 O)).mapIso InvertibleLabel.unitIso ≪≫ eqToIso rfl
  · exact ⟨true, ⟨eqToIso (by rw [h1]; rfl)⟩⟩

end SymPlGH.Evaluation.Symmetric
