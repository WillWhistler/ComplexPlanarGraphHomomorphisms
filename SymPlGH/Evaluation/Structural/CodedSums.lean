module

public import SymPlGH.Evaluation.Structural.CodedPoints

/-!
# Summed coded families: the centralizer count

See Lemma 17.15. For a point library whose
sum of points `u = Σ_a q_a` is in the class, and a closed arrow `T` read at three points
`D(c, a, b) = ((q_b ⊗ q_a) ⊗ q_c) T`, the family `a ↦ Σ_(b, c) D(c, a, b) D(c, b, a)` is a single
arrow of the class read at the point `q_a`: the two factors are one copy of the three points with
the first two exchanged by the braiding (`point_pair_braiding`), and the sums over `b` and `c` put
`u` in their places (`sum_pair_tagPoint`). So its pointwise powers have finitely many rays
(`finitePowers_centralizer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Two states exchanged by the braiding. -/
theorem states_braiding {X Y : C} (x : 𝟙_ C ⟶ X) (y : 𝟙_ C ⟶ Y) :
    ((λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y)) ≫ (β_ X Y).hom = (λ_ (𝟙_ C)).inv ≫ (y ⊗ₘ x) := by
  rw [Category.assoc, BraidedCategory.braiding_naturality, ← Category.assoc,
    braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, Category.comp_id]

/-- Two states tensored and braided are the states tensored in the other order. -/
theorem states_braiding' {X Y : C} (x : 𝟙_ C ⟶ X) (y : 𝟙_ C ⟶ Y) :
    (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ (β_ X Y).hom = (λ_ (𝟙_ C)).inv ≫ (y ⊗ₘ x) := by
  rw [← Category.assoc]; exact states_braiding x y

variable (L : PointLibrary C)

namespace PointLibrary

/-- The three-point shape `(b, a), c`. -/
abbrev triShape : TagShape := .node (.node .point .point) .point

/-- Braiding the first two points of a triple tag point. -/
theorem point_pair_braiding (a b c : L.Point) :
    L.tagPoint triShape ((b, a), c) ≫ (β_ L.A L.A).hom ▷ L.A = L.tagPoint triShape ((a, b), c) := by
  change ((λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (L.q b ⊗ₘ L.q a)) ⊗ₘ L.q c)) ≫ _ =
    (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (L.q a ⊗ₘ L.q b)) ⊗ₘ L.q c)
  rw [Category.assoc, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
    Category.assoc, states_braiding']

variable [Fintype L.Point]

/-- The sum of the points. -/
def unitState : 𝟙_ C ⟶ L.A := ∑ a, L.q a

/-- The arrow putting the sum of the points in the first and the last place. -/
def sumInsert : L.A ⟶ L.obj triShape :=
  (λ_ L.A).inv ≫ (L.unitState ▷ L.A) ≫ (ρ_ _).inv ≫ (_ ◁ L.unitState)

/-- The summed insertion is a library map when the unit state is. -/
theorem sumInsert_mem (hu : L.mem L.unitState) : L.mem L.sumInsert :=
  L.comp (L.leftUnitor_inv _) (L.comp (L.whiskerRight hu _)
    (L.comp (L.rightUnitor_inv _) (L.whiskerLeft _ hu)))

/-- Summing the triple tag points over two coordinates gives the point followed by the summed
    insertion. -/
theorem sum_pair_tagPoint (a : L.Point) :
    ∑ b, ∑ c, L.tagPoint triShape ((b, a), c) = L.q a ≫ L.sumInsert := by
  change ∑ b, ∑ c, (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (L.q b ⊗ₘ L.q a)) ⊗ₘ L.q c) = _
  simp only [← Preadditive.comp_sum, ← tensor_sum]
  simp only [← sum_tensor, ← Preadditive.comp_sum]
  change (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (L.unitState ⊗ₘ L.q a)) ⊗ₘ L.unitState) = _
  unfold sumInsert
  rw [MonoidalCategory.tensorHom_def' L.unitState, MonoidalCategory.tensorHom_def]
  monoidal

/-- The doubled arrow: one copy of the three points, the first two exchanged in the second. -/
def centralizerArrow (T : L.obj triShape ⟶ 𝟙_ C) : L.obj triShape ⟶ 𝟙_ C :=
  L.tagCopy triShape ≫ (T ⊗ₘ ((β_ L.A L.A).hom ▷ L.A ≫ T)) ≫ (λ_ (𝟙_ C)).hom

/-- The centralizer arrow of a library map is a library map. -/
theorem centralizerArrow_mem (T : L.obj triShape ⟶ 𝟙_ C) (hT : L.mem T) :
    L.mem (L.centralizerArrow T) :=
  L.comp (L.tagCopy_mem _) (L.comp (L.tensorHom hT
    (L.comp (L.whiskerRight (L.braiding _ _) _) hT)) (L.leftUnitor_hom _))

end PointLibrary

variable {D : MonoidalDagger C} (R : ClosedRead D)

open PointLibrary in
/-- The closed reading of the centralizer arrow at a point. -/
theorem PointLibrary.read_centralizerArrow (T : L.obj triShape ⟶ 𝟙_ C) (a b c : L.Point) :
    R.read (L.tagPoint triShape ((b, a), c) ≫ L.centralizerArrow T) =
      R.read (L.tagPoint triShape ((b, a), c) ≫ T) * R.read (L.tagPoint triShape ((a, b), c) ≫ T) := by
  rw [← R.read_comp]
  congr 1
  unfold centralizerArrow
  rw [← Category.assoc, L.tagCopy_point, comp_eq_tensor, Category.assoc, ← Category.assoc (_ ⊗ₘ _),
    tensorHom_comp_tensorHom, ← Category.assoc (L.tagPoint _ _), L.point_pair_braiding]

open PointLibrary in
/-- **The centralizer counts have finite type.** -/
theorem PointLibrary.finitePowers_centralizer [Fintype L.Point] (hu : L.mem L.unitState)
    (T : L.obj triShape ⟶ 𝟙_ C) (hT : L.mem T) :
    (projectiveRay ℂ '' Set.range (fun n : ℕ => (fun a : L.Point => ∑ b, ∑ c,
      R.read (L.tagPoint triShape ((b, a), c) ≫ T) *
        R.read (L.tagPoint triShape ((a, b), c) ≫ T)) ^ (n + 1))).Finite := by
  set X := L.sumInsert ≫ L.centralizerArrow T
  have hX : L.mem X := L.comp (L.sumInsert_mem hu) (L.centralizerArrow_mem T hT)
  have hF (a : L.Point) : ∑ b, ∑ c, R.read (L.tagPoint triShape ((b, a), c) ≫ T) *
      R.read (L.tagPoint triShape ((a, b), c) ≫ T) = R.read (L.q a ≫ X) := by
    simp only [← L.read_centralizerArrow R, ← map_sum, ← Preadditive.sum_comp]
    rw [L.sum_pair_tagPoint, Category.assoc]
  have hcoded : L.Coded .point (fun a => L.q a ≫ X) := by
    refine ⟨(β_ L.A (𝟙_ C)).hom ≫ (λ_ L.A).hom ≫ X,
      L.comp (L.braiding _ _) (L.comp (L.leftUnitor_hom _) hX), fun a => ?_⟩
    change L.q a ≫ X = (λ_ (𝟙_ C)).inv ≫ (L.q a ▷ 𝟙_ C) ≫ _
    rw [← Category.assoc (β_ _ _).hom, braiding_leftUnitor, ← Category.assoc (L.q a ▷ _),
      rightUnitor_naturality, unitors_inv_equal, Category.assoc, Iso.inv_hom_id_assoc]
  have fin := L.finitePowers_of_coded R .point hcoded id
  have e : (fun a : L.Point => ∑ b, ∑ c, R.read (L.tagPoint triShape ((b, a), c) ≫ T) *
      R.read (L.tagPoint triShape ((a, b), c) ≫ T)) = (fun a => R.read (L.q a ≫ X)) :=
    funext hF
  rw [e]
  exact fin

end SymPlGH.Evaluation.Symmetric
