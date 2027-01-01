module

public import SymPlGH.Evaluation.Symmetric.GradeRangeSplit

/-!
# The grade projectors of the completed structural opening split through labels of their grade

See Lemma 17.16 and Section 17. The grade projector of `g` on an object of the completed second
opening is a finite sum of terms through labels
of grade `g` (`gradeProjection_split_graded`), with no hypothesis on the kernel of the grade of labels. Outside the
plain case the kernel is `{1, f}` for a neutral fermion label `f`, so two labels of one grade are equal or differ by
`f` (`label_eq_or_of_grade`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C]
  [IsIdempotentComplete C]
variable {Γ : Type w} [CommGroup Γ] [Fintype Γ] {D : GradeProjectors C Γ}
  {T : D.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y)}

local notation "J" => GradeProjectors.evenCenter D T
local notation "sectorNeutral" => GradeProjectors.evenCenter_neutral D T

variable (S : SymmetryInput D T monodromy)

local notation "O" => Opened (centralImage (J)) S.fib
local notation "K" => Karoubi O

attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

local notation "DK" => GradeProjectors.karoubi (GradeProjectors.opened (J) S.fib D sectorNeutral)

/-- The grade projector of `g` is a finite sum of terms through labels, every term through a label of another grade
vanishing. -/
theorem gradeProjection_split_graded_or (hS : StructuralPointedPalette S) (g : Γ) (V : K) :
    ∃ (n : ℕ) (l : Fin n → InvertibleLabel K)
      (π : ∀ i, V ⟶ (IdempotentCompletion.liftFunctor (𝟭 O)).obj (l i).obj)
      (ι : ∀ i, (IdempotentCompletion.liftFunctor (𝟭 O)).obj (l i).obj ⟶ V),
      (∀ i, (GradeProjectors.toStructuralGrading (DK)).labelGrade (openedKaroubiUnit_scalarSimple (J) S.fib) (l i) = g ∨
        π i ≫ ι i = 0) ∧ ((DK).projection g).app V = ∑ i, π i ≫ ι i := by
  obtain ⟨Sp⟩ := (DK).exists_split V
  obtain ⟨n, l, out, into, total⟩ := hS.2.2.2.2.2 (Sp.obj g)
  have hY : (DK).Homogeneous (Sp.obj g) g := Sp.homogeneous g
  refine ⟨n, l, fun i => Sp.out g ≫ out i, fun i => into i ≫ Sp.into g, fun i => ?_, ?_⟩
  · by_cases hgr : (GradeProjectors.toStructuralGrading (DK)).labelGrade
        (openedKaroubiUnit_scalarSimple (J) S.fib) (l i) = g
    · exact Or.inl hgr
    · refine Or.inr ?_
      have hli : (DK).Homogeneous ((IdempotentCompletion.liftFunctor (𝟭 O)).obj (l i).obj)
          ((GradeProjectors.toStructuralGrading (DK)).labelGrade (openedKaroubiUnit_scalarSimple (J) S.fib) (l i)) :=
        ((GradeProjectors.toStructuralGrading (DK)).labelGrade_eq_iff
          (openedKaroubiUnit_scalarSimple (J) S.fib) (l i)).mp rfl
      show (Sp.out g ≫ out i) ≫ (into i ≫ Sp.into g) = 0
      rw [gradeProjectors_hom_eq_zero (DK) hY hli (Ne.symm hgr) (out i), Limits.comp_zero, Limits.zero_comp]
  · rw [← Sp.read g]
    calc Sp.out g ≫ Sp.into g = Sp.out g ≫ (∑ i, out i ≫ into i) ≫ Sp.into g := by
          rw [total, Category.id_comp]
      _ = ∑ i, (Sp.out g ≫ out i) ≫ (into i ≫ Sp.into g) := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          simp only [Category.assoc]

/-- **The grade projector of `g` is a finite sum of terms through labels of grade `g`** (Section 17),
the terms through labels of other grades vanishing. -/
theorem gradeProjection_split_graded (hS : StructuralPointedPalette S) (g : Γ) (V : K) :
    ∃ (m : ℕ) (l : Fin m → InvertibleLabel K)
      (π : ∀ j, V ⟶ (IdempotentCompletion.liftFunctor (𝟭 O)).obj (l j).obj)
      (ι : ∀ j, (IdempotentCompletion.liftFunctor (𝟭 O)).obj (l j).obj ⟶ V),
      (∀ j, (GradeProjectors.toStructuralGrading (DK)).labelGrade (openedKaroubiUnit_scalarSimple (J) S.fib) (l j) =
        g) ∧
        ((DK).projection g).app V = ∑ j, π j ≫ ι j := by
  classical
  obtain ⟨n, l, π, ι, hl, h⟩ := gradeProjection_split_graded_or S hS g V
  let κ := {i : Fin n // (GradeProjectors.toStructuralGrading (DK)).labelGrade
    (openedKaroubiUnit_scalarSimple (J) S.fib) (l i) = g}
  let e := Fintype.equivFin κ
  refine ⟨Fintype.card κ, fun j => l (e.symm j).1, fun j => π (e.symm j).1, fun j => ι (e.symm j).1,
    fun j => (e.symm j).2, ?_⟩
  rw [h, Equiv.sum_comp e.symm (fun k : κ => π k.1 ≫ ι k.1)]
  rw [← Finset.sum_subtype (Finset.univ.filter fun i => (GradeProjectors.toStructuralGrading (DK)).labelGrade
    (openedKaroubiUnit_scalarSimple (J) S.fib) (l i) = g) (fun i => by simp) (fun i => π i ≫ ι i),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rfl
  · exact (hl i).resolve_left hi

end SymPlGH.Evaluation.Symmetric
