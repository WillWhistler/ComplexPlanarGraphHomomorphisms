module

public import SymPlGH.Evaluation.Symmetric.GradeRangeLabels

/-!
# The grade projectors of the completed structural opening split through one label

See Section 17. In the
completed second opening `K` of a structural pointed palette, every object `V` splits into its grade
summands, and the summand of grade `g` is a finite sum of scalar simples (semisimplicity), each an invertible
label of grade `g` (`gradeRange_label_of_palette`). In the plain case (the grade of labels has trivial kernel)
all of them are isomorphic to one label `x_g`, so the grade projector of `g` on `V` factors through copies of
`x_g`: `P_g = Σ_i π_i ≫ ι_i` with `π_i : V → x_g` and `ι_i : x_g → V` (`gradeProjection_split`).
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

/-- The monoidal structure on `O`. -/
local instance gradeSplitInst1 : MonoidalCategory O := monoidalOpened (J) S.fib
/-- The tensor product on `O` is additive in each variable. -/
local instance gradeSplitInst2 : MonoidalPreadditive O := monoidal_opened_preadditive (J) S.fib
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance gradeSplitInst3 : MonoidalLinear ℂ O := monoidal_opened_linear (J) S.fib
/-- `O` is left rigid: every object has a left dual. -/
local instance gradeSplitInst4 : LeftRigidCategory O := openedLeftRigid (J) S.fib
/-- The braiding on `O`. -/
local instance gradeSplitInst5 : BraidedCategory O :=
  braidedOpenedOfNeutral (J) S.fib T sectorNeutral (D.evenCenter_passage T)
/-- The monoidal structure on `K`. -/
local instance gradeSplitInst6 : MonoidalCategory K := IdempotentCompletion.monoidal
/-- `K` is a `ℂ`-linear category. -/
local instance gradeSplitInst7 : Linear ℂ K := karoubiLinear ℂ
/-- The tensor product on `K` is additive in each variable. -/
local instance gradeSplitInst8 : MonoidalPreadditive K := karoubi_monoidal_preadditive
/-- The tensor product on `K` is `ℂ`-linear in each variable. -/
local instance gradeSplitInst9 : MonoidalLinear ℂ K := karoubi_monoidal_linear
/-- `K` is left rigid: every object has a left dual. -/
local instance gradeSplitInst10 : LeftRigidCategory K := IdempotentCompletion.leftRigid
/-- The braiding on `K`. -/
local instance gradeSplitInst11 : BraidedCategory K := IdempotentCompletion.braided

local notation "DK" => GradeProjectors.karoubi (GradeProjectors.opened (J) S.fib D sectorNeutral)

/-- **Arrows between homogeneous objects of different grades vanish.** -/
theorem gradeProjectors_hom_eq_zero {Q : Type*} [Category Q] [MonoidalCategory Q] [Preadditive Q]
    {Γ' : Type*} [Group Γ'] [Fintype Γ'] (P : GradeProjectors Q Γ') {X Y : Q} {g h : Γ'}
    (hX : P.Homogeneous X g) (hY : P.Homogeneous Y h) (ne : g ≠ h) (f : X ⟶ Y) : f = 0 := by
  have natural := (P.projection g).naturality f
  change f ≫ (P.projection g).app Y = (P.projection g).app X ≫ f at natural
  rw [P.other_zero hY ne, hX, Limits.comp_zero] at natural
  exact (Category.id_comp f).symm.trans natural.symm

/-- In the plain case a label is determined by its grade. -/
theorem label_eq_of_grade
    (plain : ∀ a : InvertibleLabel K, (GradeProjectors.toStructuralGrading (DK)).labelGrade
      (openedKaroubiUnit_scalarSimple (J) S.fib) a = 1 → a = 1) {a b : InvertibleLabel K}
    (h : (GradeProjectors.toStructuralGrading (DK)).labelGrade (openedKaroubiUnit_scalarSimple (J) S.fib) a =
      (GradeProjectors.toStructuralGrading (DK)).labelGrade (openedKaroubiUnit_scalarSimple (J) S.fib) b) :
    a = b := by
  have h1 := plain (a * b⁻¹) (by rw [map_mul, map_inv, h, mul_inv_cancel])
  exact mul_inv_eq_one.mp h1

/-- The grade projector of `g` is a finite sum of terms through labels, every term through a label other
than the label `x` of grade `g` vanishing. -/
theorem gradeProjection_split_labels (hS : StructuralPointedPalette S)
    (plain : ∀ a : InvertibleLabel K, (GradeProjectors.toStructuralGrading (DK)).labelGrade
      (openedKaroubiUnit_scalarSimple (J) S.fib) a = 1 → a = 1) (g : Γ) (V : K) :
    ∃ (x : InvertibleLabel K) (n : ℕ) (l : Fin n → InvertibleLabel K)
      (π : ∀ i, V ⟶ (IdempotentCompletion.liftFunctor (𝟭 O)).obj (l i).obj)
      (ι : ∀ i, (IdempotentCompletion.liftFunctor (𝟭 O)).obj (l i).obj ⟶ V),
      (GradeProjectors.toStructuralGrading (DK)).labelGrade (openedKaroubiUnit_scalarSimple (J) S.fib) x = g ∧
        (∀ i, l i = x ∨ π i ≫ ι i = 0) ∧ ((DK).projection g).app V = ∑ i, π i ≫ ι i := by
  obtain ⟨x, hx⟩ := hS.2.1 g
  obtain ⟨Sp⟩ := (DK).exists_split V
  obtain ⟨n, l, out, into, total⟩ := hS.2.2.2.2.2 (Sp.obj g)
  have hY : (DK).Homogeneous (Sp.obj g) g := Sp.homogeneous g
  refine ⟨x, n, l, fun i => Sp.out g ≫ out i, fun i => into i ≫ Sp.into g, hx, fun i => ?_, ?_⟩
  · by_cases hl : l i = x
    · exact Or.inl hl
    · refine Or.inr ?_
      have hgr : (GradeProjectors.toStructuralGrading (DK)).labelGrade
          (openedKaroubiUnit_scalarSimple (J) S.fib) (l i) ≠ g := fun e =>
        hl (label_eq_of_grade S plain (e.trans hx.symm))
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

/-- **The grade projector of `g` factors through copies of the label of grade `g`** (Lemma 17.16, plain
case): there are a label `x` of grade `g` and arrows `π_i : V → x`, `ι_i : x → V` with
`P_g = Σ_i π_i ≫ ι_i`. -/
theorem gradeProjection_split (hS : StructuralPointedPalette S)
    (plain : ∀ a : InvertibleLabel K, (GradeProjectors.toStructuralGrading (DK)).labelGrade
      (openedKaroubiUnit_scalarSimple (J) S.fib) a = 1 → a = 1) (g : Γ) (V : K) :
    ∃ (x : InvertibleLabel K) (n : ℕ)
      (π : Fin n → (V ⟶ (IdempotentCompletion.liftFunctor (𝟭 O)).obj x.obj))
      (ι : Fin n → ((IdempotentCompletion.liftFunctor (𝟭 O)).obj x.obj ⟶ V)),
      (GradeProjectors.toStructuralGrading (DK)).labelGrade (openedKaroubiUnit_scalarSimple (J) S.fib) x = g ∧
        ((DK).projection g).app V = ∑ i, π i ≫ ι i := by
  obtain ⟨x, n, l, π, ι, hx, hl, h⟩ := gradeProjection_split_labels S hS plain g V
  classical
  let e : ∀ i, l i = x → ((IdempotentCompletion.liftFunctor (𝟭 O)).obj (l i).obj ⟶
      (IdempotentCompletion.liftFunctor (𝟭 O)).obj x.obj) := fun i h =>
    eqToHom (congrArg (fun a : InvertibleLabel K => (IdempotentCompletion.liftFunctor (𝟭 O)).obj a.obj) h)
  let e' : ∀ i, l i = x → ((IdempotentCompletion.liftFunctor (𝟭 O)).obj x.obj ⟶
      (IdempotentCompletion.liftFunctor (𝟭 O)).obj (l i).obj) := fun i h =>
    eqToHom (congrArg (fun a : InvertibleLabel K => (IdempotentCompletion.liftFunctor (𝟭 O)).obj a.obj) h.symm)
  refine ⟨x, n, fun i => if hi : l i = x then π i ≫ e i hi else 0,
    fun i => if hi : l i = x then e' i hi ≫ ι i else 0, hx, h.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  by_cases hi : l i = x
  · simp only [hi, ↓reduceDIte, e, e', Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · simp only [hi, ↓reduceDIte, Limits.zero_comp]
    exact (hl i).resolve_left hi

end SymPlGH.Evaluation.Symmetric
