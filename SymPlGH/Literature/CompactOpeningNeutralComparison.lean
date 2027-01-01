module

public import SymPlGH.Literature.CompactOpeningStructuralPointed

/-!
# The neutral Vec or SVect comparison

When the even neutral objects split into units, an odd scalar-simple
object is invertible and all odd scalar-simple objects are isomorphic.
Finite simple decompositions then give the neutral normal form.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] [BraidedCategory C]
  {Γ : Type w} [Group Γ]

namespace FiniteDecomposition

omit [MonoidalCategory C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C]
  [BraidedCategory C] in
/-- Replace each individual summand by an isomorphic label. -/
def ofSummandIso {I J : Type*} {L : I → C} {M : J → C} {X : C} {n : ℕ}
    (P : FiniteDecomposition L X n) (newLabel : Fin n → J)
    (iso : ∀ i, L (P.label i) ≅ M (newLabel i)) : FiniteDecomposition M X n where
  label := newLabel
  into i := (iso i).inv ≫ P.into i
  out i := P.out i ≫ (iso i).hom
  diagonal i := by
    simp only [Category.assoc, reassoc_of% P.diagonal i, Iso.inv_hom_id]
  offDiagonal i j ne := by
    simp only [Category.assoc, reassoc_of% P.offDiagonal i j ne, Limits.zero_comp, Limits.comp_zero]
  total := by simpa only [Category.assoc, Iso.hom_inv_id_assoc] using P.total

end FiniteDecomposition

/-- The left curl of the self-exchange with a specified cup and cap. -/
def selfExchangeCurl {X D : C} (cup : 𝟙_ C ⟶ D ⊗ X) (cap : D ⊗ X ⟶ 𝟙_ C) : X ⟶ X :=
  (λ_ X).inv ≫ cup ▷ X ≫ (α_ D X X).hom ≫ D ◁ (β_ X X).hom ≫
    (α_ D X X).inv ≫ cap ▷ X ≫ (λ_ X).hom

omit [LeftRigidCategory C] in
/-- On an invertible object the normalized curl reads precisely the
scalar of the self-exchange. -/
theorem selfExchange_eq_neg_of_curl {X D : C} (unit : ScalarSimple (𝟙_ C))
    (inverse : TensorInverse X) (cup : 𝟙_ C ⟶ D ⊗ X) (cap : D ⊗ X ⟶ 𝟙_ C)
    (normalized : cup ≫ cap = 𝟙 (𝟙_ C)) (odd : selfExchangeCurl cup cap = -𝟙 X) :
    (β_ X X).hom = -𝟙 (X ⊗ X) := by
  have simple := InvertibleLabel.scalarSimple_of_tensorInverse inverse unit
  have tensorSimple := InvertibleLabel.scalarSimple_of_tensorInverse (inverse.tensor inverse) unit
  obtain ⟨z, hz⟩ := tensorSimple.scalar (β_ X X).hom
  have read : selfExchangeCurl cup cap = z • 𝟙 X := by
    simp only [selfExchangeCurl, hz, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
      Linear.comp_smul, Linear.smul_comp, Category.id_comp, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, normalized, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  have zNeg : z = -1 := smul_left_injective ℂ simple.id_ne_zero
    (by
      change z • 𝟙 X = (-1 : ℂ) • 𝟙 X
      rw [← read, odd, neg_smul, one_smul])
  rw [hz, zNeg, neg_smul, one_smul]

namespace StructuralGrading

variable (G : StructuralGrading C Γ) (T : G.Balanced)
variable (unit : ScalarSimple (𝟙_ C))
variable (evenCopies : ∀ X, G.homogeneous X 1 → T.twist.app X = 𝟙 X → ∃ n, Nonempty (UnitCopies X n))

include unit in
omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] [BraidedCategory C] in
private theorem simple_iso_unit_of_copies {X : C} (simple : ScalarSimple X)
    (copies : ∃ n, Nonempty (UnitCopies X n)) : Nonempty (X ≅ 𝟙_ C) := by
  obtain ⟨n, ⟨R⟩⟩ := copies
  obtain ⟨_, i, p, split⟩ := simple.retract_of_resolution
    (show FiniteResolution (fun _ : Unit => 𝟙_ C) X from ⟨n, fun _ => (), R.out, R.into, R.total⟩)
  exact ⟨simple.isoOfRetract unit i p split⟩

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem simple_twist_sign {X : C} (simple : ScalarSimple X)
    (square : T.twist.app X ≫ T.twist.app X = 𝟙 X) :
    T.twist.app X = 𝟙 X ∨ T.twist.app X = -𝟙 X := by
  obtain ⟨c, hc⟩ := simple.scalar (T.twist.app X)
  have mult : T.twist.app X ≫ T.twist.app X = (c * c) • 𝟙 X :=
    (congrArg₂ (fun f g : X ⟶ X => f ≫ g) hc hc).trans
      (by simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul])
  have prod : c * c = 1 := smul_left_injective ℂ simple.id_ne_zero
    (mult.symm.trans (square.trans (one_smul ℂ _).symm))
  have eq : c ^ 2 = (1 : ℂ) ^ 2 := by simpa only [pow_two, mul_one] using prod
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with eq | eq
  · exact Or.inl (by rw [hc, eq, one_smul])
  · exact Or.inr (by rw [hc, eq, neg_smul, one_smul])

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem twist_iso_unit {X : C} (e : X ≅ 𝟙_ C) : T.twist.app X = 𝟙 X := by
  apply (cancel_mono e.hom).mp
  change (T.twist.app X : X ⟶ X) ≫ e.hom = 𝟙 X ≫ e.hom
  rw [Category.id_comp]
  simpa only [Functor.id_map, T.twist_unit, Category.comp_id, Category.id_comp] using
    (T.twist.naturality e.hom).symm

omit [MonoidalLinear ℂ C] in
private theorem twist_odd_tensor_odd {X Y : C} (hX : G.homogeneous X 1)
    (x : T.twist.app X = -𝟙 X) (y : T.twist.app Y = -𝟙 Y) :
    T.twist.app (X ⊗ Y) = 𝟙 (X ⊗ Y) := by
  rw [T.tensor_twist, T.neutral_transparent G hX, Category.id_comp, x, y]
  rw [tensorHom_def]
  change (tensorRight Y).map (-𝟙 X) ≫ (tensorLeft X).map (-𝟙 Y) = 𝟙 (X ⊗ Y)
  rw [(tensorRight Y).map_neg, (tensorLeft X).map_neg, (tensorRight Y).map_id, (tensorLeft X).map_id,
    Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.id_comp]
  rfl

omit [MonoidalLinear ℂ C] in
private theorem twist_inverse_of_odd {X : C} (inv : TensorInverse X)
    (grade : G.homogeneous inv.inverse 1) (odd : T.twist.app X = -𝟙 X) :
    T.twist.app inv.inverse = -𝟙 inv.inverse := by
  have tensor := T.tensor_twist inv.inverse X
  rw [twist_iso_unit G T inv.inverseTensorIso, T.neutral_transparent G grade,
    Category.id_comp, odd, tensorHom_def] at tensor
  change 𝟙 (inv.inverse ⊗ X) =
    T.twist.app inv.inverse ▷ X ≫ (tensorLeft inv.inverse).map (-𝟙 X) at tensor
  rw [(tensorLeft inv.inverse).map_neg, (tensorLeft inv.inverse).map_id] at tensor
  let f : inv.inverse ⊗ X ⟶ inv.inverse ⊗ X := T.twist.app inv.inverse ▷ X
  change 𝟙 (inv.inverse ⊗ X) = f ≫ (-𝟙 (inv.inverse ⊗ X)) at tensor
  have eq : 𝟙 (inv.inverse ⊗ X) = -f := by
    calc
      _ = f ≫ (-𝟙 (inv.inverse ⊗ X)) := tensor
      _ = -(f ≫ 𝟙 (inv.inverse ⊗ X)) := Preadditive.comp_neg _ _
      _ = -f := congrArg Neg.neg (Category.comp_id f)
  have neg := congrArg Neg.neg eq
  apply inv.tensorRightEquivalence.fullyFaithfulFunctor.map_injective
  change T.twist.app inv.inverse ▷ X = (tensorRight X).map (-𝟙 inv.inverse)
  rw [(tensorRight X).map_neg, (tensorRight X).map_id]
  change T.twist.app inv.inverse ▷ X = -𝟙 (inv.inverse ⊗ X)
  simpa only [neg_neg] using neg.symm

include unit evenCopies in
private theorem odd_simple_iso {X Y : C} (simpleX : ScalarSimple X) (simpleY : ScalarSimple Y)
    (gradeX : G.homogeneous X 1) (gradeY : G.homogeneous Y 1)
    (oddX : T.twist.app X = -𝟙 X) (oddY : T.twist.app Y = -𝟙 Y) :
    Nonempty (X ≅ Y) := by
  let invX := G.simpleTensorInverseOfEvenCopies T evenCopies simpleX
  let invY := G.simpleTensorInverseOfEvenCopies T evenCopies simpleY
  let U : C := invY.inverse
  have gradeU : G.homogeneous U 1 := by
    change G.homogeneous (ᘁ Y) 1
    simpa only [inv_one] using G.leftDual gradeY
  let invU : TensorInverse U := ⟨Y, invY.inverseTensorIso, invY.tensorInverseIso⟩
  have gradeUX : G.homogeneous (U ⊗ X) 1 := by
    simpa only [one_mul] using G.tensor gradeU gradeX
  have even : T.twist.app (U ⊗ X) = 𝟙 (U ⊗ X) :=
    twist_odd_tensor_odd G T gradeU (twist_inverse_of_odd G T invY gradeU oddY) oddX
  obtain ⟨e⟩ := simple_iso_unit_of_copies unit
    (InvertibleLabel.scalarSimple_of_tensorInverse (invU.tensor invX) unit) (evenCopies _ gradeUX even)
  exact ⟨(λ_ X).symm ≪≫ whiskerRightIso invY.tensorInverseIso.symm X ≪≫ α_ Y U X ≪≫
    whiskerLeftIso Y e ≪≫ ρ_ Y⟩

include unit evenCopies in
/-- The neutral direct-sum normal form follows from the even unit copies,
the involutive neutral twist, and the fermionic self-exchange of odd simples. -/
theorem neutralNormalForm_of_even_copies
    (semisimple : Semisimple (C := C))
    (twistSquare : ∀ X, G.homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    (oddExchange : ∀ X, ScalarSimple X → G.homogeneous X 1 → T.twist.app X = -𝟙 X →
      (β_ X X).hom = -𝟙 (X ⊗ X)) :
    G.NeutralNormalForm T := by
  classical
  by_cases hasOdd : ∃ f : C, ScalarSimple f ∧ G.homogeneous f 1 ∧ T.twist.app f = -𝟙 f
  · obtain ⟨f, simpleF, gradeF, oddF⟩ := hasOdd
    refine .super f simpleF gradeF oddF (oddExchange f simpleF gradeF oddF) ?_
    intro X gradeX
    obtain ⟨n, ⟨P⟩⟩ := semisimple X
    have oneOf (i : Fin n) :
        ∃ b : Bool, Nonempty ((P.label i).val ≅ if b then f else 𝟙_ C) := by
      have grade := G.retract (P.into i) (P.out i) (P.diagonal i) gradeX
      rcases simple_twist_sign G T (P.label i).property (twistSquare _ grade) with even | odd
      · exact ⟨false, simple_iso_unit_of_copies unit (P.label i).property (evenCopies _ grade even)⟩
      · exact ⟨true, odd_simple_iso G T unit evenCopies (P.label i).property simpleF grade gradeF odd oddF⟩
    choose label iso using oneOf
    exact ⟨n, ⟨P.ofSummandIso label (fun i => (iso i).some)⟩⟩
  · refine .even ?_
    intro X gradeX
    obtain ⟨n, ⟨P⟩⟩ := semisimple X
    have iso (i : Fin n) : Nonempty ((P.label i).val ≅ 𝟙_ C) := by
      have grade := G.retract (P.into i) (P.out i) (P.diagonal i) gradeX
      have sign := simple_twist_sign G T (P.label i).property (twistSquare _ grade)
      exact simple_iso_unit_of_copies unit (P.label i).property
        (evenCopies _ grade (sign.resolve_right (fun odd => hasOdd ⟨_, (P.label i).property, grade, odd⟩)))
    let Q := P.ofSummandIso (M := fun _ : Unit => 𝟙_ C) (fun _ => ()) (fun i => (iso i).some)
    exact ⟨n, ⟨Q.into, Q.out, Q.diagonal, Q.offDiagonal, Q.total⟩⟩

include unit evenCopies in
/-- The normalized canonical curl on odd simple objects supplies
the fermionic sign used by the neutral direct-sum comparison. -/
theorem neutralNormalForm_of_curl
    (semisimple : Semisimple (C := C))
    (twistSquare : ∀ X, G.homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    (oddCurl : ∀ X, ScalarSimple X → G.homogeneous X 1 → T.twist.app X = -𝟙 X →
      ∃ (D : C) (cup : 𝟙_ C ⟶ D ⊗ X) (cap : D ⊗ X ⟶ 𝟙_ C),
        cup ≫ cap = 𝟙 (𝟙_ C) ∧ T.twist.app X = selfExchangeCurl cup cap) :
    G.NeutralNormalForm T := by
  apply neutralNormalForm_of_even_copies G T unit evenCopies semisimple twistSquare
  intro X simple grade odd
  obtain ⟨_, cup, cap, normalized, curl⟩ := oddCurl X simple grade odd
  exact selfExchange_eq_neg_of_curl unit (G.simpleTensorInverseOfEvenCopies T evenCopies simple)
    cup cap normalized (curl.symm.trans odd)

end StructuralGrading
end SymPlGH.CompactOpening
