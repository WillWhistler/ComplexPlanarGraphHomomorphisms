module

public import SymPlGH.Evaluation.Symmetric.FrobeniusFibre

/-!
# The counit of a special dagger Frobenius algebra object is an ordinary trace in the fibre

See Section 15.

The cup of an algebra object `(X, m, η)` is `η ≫ m^†`. In every monoidal dagger category the unit laws and the
Frobenius law give its two zigzags (`frobeniusCup_zigzag`, `frobeniusCup_zigzag'`), that is, the snake equations of
the cup and its adjoint cap (`frobeniusCup_zig`, `frobeniusCup_zag`). When its two positive closures agree, i.e. for
every `f : X ⟶ X`

  `cup ≫ (X ◁ f) ≫ cup^† = cup ≫ (f ▷ X) ≫ cup^†`,

the positive bends of a unitary super fibre read the cup as an ordinary cup `Σ e_i ⊗ w e_i` and also as
`Σ w e_i ⊗ e_i`. So the coefficients of the cup are symmetric, and the counit `τ = η^†` read in the
fibre satisfies `τ(x y) = τ(y x)` (`trace_of_closure`). With it, `exists_frobeniusReading` gives the
finite `*`-superalgebra reading of `X` (`exists_frobeniusReading_of_closure`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix OrderedCoordinateMatrix SymPlGH.CompactOpening
open SymPlGH.Algebra.SuperStar
open scoped Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section Zigzag

omit [SymmetricCategory C]

variable (d : MonoidalDagger C) {X : C} (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X)

/-- The cup `η ≫ m^†` of an algebra object. -/
def frobeniusCup : 𝟙_ C ⟶ X ⊗ X := η ≫ d.adjoint m

/-- The adjoint of the Frobenius cup is the multiplication followed by the counit. -/
theorem adjoint_frobeniusCup : d.adjoint (frobeniusCup d m η) = m ≫ d.adjoint η := by
  rw [frobeniusCup, d.adjoint_comp, d.adjoint_adjoint]

/-- The adjoint of the Frobenius law `(X ◁ m^†) α⁻¹ (m ▷ X) = m m^†` is the mirrored law. -/
theorem frobenius_mirror
    (hfrob : (X ◁ d.adjoint m) ≫ (α_ X X X).inv ≫ (m ▷ X) = m ≫ d.adjoint m) :
    (d.adjoint m ▷ X) ≫ (α_ X X X).hom ≫ (X ◁ m) = m ≫ d.adjoint m := by
  have hα : d.adjoint (α_ X X X).inv = (α_ X X X).hom := by
    rw [← d.adjoint_associator, d.adjoint_adjoint]
  have h := congrArg d.adjoint hfrob
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft,
    d.adjoint_adjoint, hα] at h
  simpa only [Category.assoc] using h

/-- **The zigzag of the Frobenius cup** (Lemma 15.17, the cup and cap of the vacuum). -/
theorem frobeniusCup_zigzag
    (hunitL : (λ_ X).inv ≫ (η ▷ X) ≫ m = 𝟙 X) (hunitR : (ρ_ X).inv ≫ (X ◁ η) ≫ m = 𝟙 X)
    (hfrob : (X ◁ d.adjoint m) ≫ (α_ X X X).inv ≫ (m ▷ X) = m ≫ d.adjoint m) :
    (λ_ X).inv ≫ (frobeniusCup d m η ▷ X) ≫ (α_ X X X).hom ≫
      (X ◁ d.adjoint (frobeniusCup d m η)) ≫ (ρ_ X).hom = 𝟙 X := by
  have hρ : d.adjoint (ρ_ X).inv = (ρ_ X).hom := by
    rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  have hR := congrArg d.adjoint hunitR
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, hρ, d.adjoint_id] at hR
  rw [adjoint_frobeniusCup, frobeniusCup, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [reassoc_of% (frobenius_mirror d m hfrob), reassoc_of% hunitL]
  simpa only [Category.assoc] using hR

/-- **The second zigzag of the Frobenius cup**: `(k ⊗ 1)(1 ⊗ c) = 1`. -/
theorem frobeniusCup_zigzag'
    (hunitL : (λ_ X).inv ≫ (η ▷ X) ≫ m = 𝟙 X) (hunitR : (ρ_ X).inv ≫ (X ◁ η) ≫ m = 𝟙 X)
    (hfrob : (X ◁ d.adjoint m) ≫ (α_ X X X).inv ≫ (m ▷ X) = m ≫ d.adjoint m) :
    (ρ_ X).inv ≫ (X ◁ frobeniusCup d m η) ≫ (α_ X X X).inv ≫
      (d.adjoint (frobeniusCup d m η) ▷ X) ≫ (λ_ X).hom = 𝟙 X := by
  have hlu : d.adjoint (λ_ X).inv = (λ_ X).hom := by
    rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  have hL := congrArg d.adjoint hunitL
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerRight, hlu, d.adjoint_id] at hL
  rw [adjoint_frobeniusCup, frobeniusCup, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  simp only [Category.assoc]
  rw [reassoc_of% hfrob, reassoc_of% hunitR]
  simpa only [Category.assoc] using hL

/-- **The first snake equation of the Frobenius cup and its adjoint cap**: `frobeniusCup_zigzag'` with the unitors
moved to the right. -/
theorem frobeniusCup_zig
    (hunitL : (λ_ X).inv ≫ (η ▷ X) ≫ m = 𝟙 X) (hunitR : (ρ_ X).inv ≫ (X ◁ η) ≫ m = 𝟙 X)
    (hfrob : (X ◁ d.adjoint m) ≫ (α_ X X X).inv ≫ (m ▷ X) = m ≫ d.adjoint m) :
    X ◁ frobeniusCup d m η ≫ (α_ X X X).inv ≫ d.adjoint (frobeniusCup d m η) ▷ X = (ρ_ X).hom ≫ (λ_ X).inv := by
  refine (Iso.eq_comp_inv _).mpr ?_
  simpa only [Category.assoc, Category.comp_id] using
    (Iso.inv_comp_eq _).mp (frobeniusCup_zigzag' d m η hunitL hunitR hfrob)

/-- **The second snake equation of the Frobenius cup and its adjoint cap**: `frobeniusCup_zigzag` with the unitors
moved to the right. -/
theorem frobeniusCup_zag
    (hunitL : (λ_ X).inv ≫ (η ▷ X) ≫ m = 𝟙 X) (hunitR : (ρ_ X).inv ≫ (X ◁ η) ≫ m = 𝟙 X)
    (hfrob : (X ◁ d.adjoint m) ≫ (α_ X X X).inv ≫ (m ▷ X) = m ≫ d.adjoint m) :
    frobeniusCup d m η ▷ X ≫ (α_ X X X).hom ≫ X ◁ d.adjoint (frobeniusCup d m η) = (λ_ X).hom ≫ (ρ_ X).inv := by
  refine (Iso.eq_comp_inv _).mpr ?_
  simpa only [Category.assoc, Category.comp_id] using
    (Iso.inv_comp_eq _).mp (frobeniusCup_zigzag d m η hunitL hunitR hfrob)

end Zigzag

namespace UnitarySuperFibre

variable {d : MonoidalDagger C} (ω : UnitarySuperFibre C d) {X : C} (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X)

/-- The adjoint tensor isometry times the fibre of the Frobenius cup is the adjoint of the
    multiplication reading times the fibre of the unit. -/
theorem conjTranspose_J_map_frobeniusCup :
    (ω.J X X)ᴴ * ω.map (frobeniusCup d m η) = (ω.map m * ω.J X X)ᴴ * ω.map η := by
  rw [frobeniusCup, ω.map_comp, ω.map_adjoint, conjTranspose_mul, Matrix.mul_assoc]

/-- The counit read against the product is the pairing with the conjugated cup coefficients. -/
theorem counit_reading (v : Fin (ω.n X) × Fin (ω.n X) → ℂ) :
    star (ω.unitVec η) ⬝ᵥ ((ω.map m * ω.J X X) *ᵥ v) =
      ∑ r, star (((ω.map m * ω.J X X)ᴴ * ω.map η) r ω.unitIdx) * v r := by
  set M := ω.map m * ω.J X X
  simp only [dotProduct, mulVec, Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul', star_star,
    Finset.mul_sum, Finset.sum_mul, unitVec, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The counit of a special dagger Frobenius algebra object with equal positive closures is an
ordinary trace in the fibre** (Section 15). -/
theorem trace_of_closure
    (hunitL : (λ_ X).inv ≫ (η ▷ X) ≫ m = 𝟙 X) (hunitR : (ρ_ X).inv ≫ (X ◁ η) ≫ m = 𝟙 X)
    (hfrob : (X ◁ d.adjoint m) ≫ (α_ X X X).inv ≫ (m ▷ X) = m ≫ d.adjoint m)
    (hclos : ∀ f : X ⟶ X, frobeniusCup d m η ≫ (X ◁ f) ≫ d.adjoint (frobeniusCup d m η) =
      frobeniusCup d m η ≫ (f ▷ X) ≫ d.adjoint (frobeniusCup d m η)) :
    ∀ x y, star (ω.unitVec η) ⬝ᵥ ((ω.map m * ω.J X X) *ᵥ vecTensor x y) =
      star (ω.unitVec η) ⬝ᵥ ((ω.map m * ω.J X X) *ᵥ vecTensor y x) := by
  have zig := frobeniusCup_zigzag d m η hunitL hunitR hfrob
  obtain ⟨w, -, -, h1, h2⟩ := ω.positiveBends X X _ _ zig zig hclos
  have hJ := (ω.j_unitary X X).1
  have e1 : (ω.J X X)ᴴ * ω.map (frobeniusCup d m η) =
      ordinaryCup w * ofEquiv (finCongr ω.unit_dim) := by
    rw [h1, Matrix.mul_assoc, ← Matrix.mul_assoc (ω.J X X)ᴴ, hJ, Matrix.one_mul]
  have e2 : (ω.J X X)ᴴ * ω.map (frobeniusCup d m η) =
      ordinaryCup' w * ofEquiv (finCongr ω.unit_dim) := by
    rw [h2, Matrix.mul_assoc, ← Matrix.mul_assoc (ω.J X X)ᴴ, hJ, Matrix.one_mul]
  have hsym : ∀ i j, ((ω.map m * ω.J X X)ᴴ * ω.map η) (i, j) ω.unitIdx =
      ((ω.map m * ω.J X X)ᴴ * ω.map η) (j, i) ω.unitIdx := by
    intro i j
    rw [← conjTranspose_J_map_frobeniusCup, congrFun (congrFun e1 (i, j)) ω.unitIdx,
      congrFun (congrFun e2 (j, i)) ω.unitIdx]
    simp [Matrix.mul_apply, ordinaryCup, ordinaryCup']
  intro x y
  rw [counit_reading, counit_reading]
  simp only [Fintype.sum_prod_type, vecTensor]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hsym]
  ring

/-- **A special dagger Frobenius algebra object with equal positive closures has a finite
`*`-superalgebra reading** (Lemmas 15.21 and 15.17), in the form taken by `gradedSimple_iff_sepMor`. -/
theorem exists_frobeniusReading_of_closure
    (hassoc : (m ▷ X) ≫ m = (α_ X X X).hom ≫ (X ◁ m) ≫ m)
    (hunitL : (λ_ X).inv ≫ (η ▷ X) ≫ m = 𝟙 X) (hunitR : (ρ_ X).inv ≫ (X ◁ η) ≫ m = 𝟙 X)
    (hsp : d.adjoint m ≫ m = 𝟙 X)
    (hfrob : (X ◁ d.adjoint m) ≫ (α_ X X X).inv ≫ (m ▷ X) = m ≫ d.adjoint m)
    (hclos : ∀ f : X ⟶ X, frobeniusCup d m η ≫ (X ◁ f) ≫ d.adjoint (frobeniusCup d m η) =
      frobeniusCup d m η ≫ (f ▷ X) ≫ d.adjoint (frobeniusCup d m η)) :
    ∃ (B : FinSuperStarAlgebra) (hN : B.N = ω.n X),
      (∀ k i j, B.m k (i, j) = (ω.map m * ω.J X X) (Fin.cast hN k) (Fin.cast hN i, Fin.cast hN j)) ∧
      (∀ k, B.u k = ω.map η (Fin.cast hN k) ω.unitIdx) ∧
      (∀ k l, B.γ k l = ω.γ X (Fin.cast hN k) (Fin.cast hN l)) :=
  ω.exists_frobeniusReading m η hassoc hunitL hunitR hsp hfrob
    (ω.trace_of_closure m η hunitL hunitR hfrob hclos)

end UnitarySuperFibre

end SymPlGH.Evaluation.Symmetric
