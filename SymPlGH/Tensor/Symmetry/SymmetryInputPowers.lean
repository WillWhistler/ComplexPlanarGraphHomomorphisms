module

public import SymPlGH.Tensor.Symmetry.SymmetryInputProof

/-!
# The symmetry inputs from single tensor powers of a generator

See Theorem 13.32 (a countable list generating on objects, allowing duals, sums and
ranges) and Lemma 17.16. The generation used by the frames of Theorem 13.32 and
by its trace test is that every scalar simple has a nonzero arrow into one tensor power of the
generator (`SimpleRetracts`); with positive rows the arrow normalizes to an isometry. It holds when
every object is a retract of a single tensor power (`PowerRetracts.simple_retracts`), and it needs
no finite sums in the category. With this form of generation the unitary super fibre
(`exists_unitarySuperFibre_of_powers`) and the symmetry inputs of the structural palette
(`nonempty_symmetryInput_of_powers`) hold without finite biproducts.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Limits Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.CompactOpening
open SymPlGH.Evaluation.Symmetric SymPlGH.NeutralReconstruction
open scoped Matrix Kronecker TensorProduct

universe u v

/-- **Generation by retracts of single powers**: every object is a retract of one tensor power
of `V0`. -/
def PowerRetracts {A : Type u} [Category.{v} A] [MonoidalCategory A] (V0 : A) : Prop :=
  ∀ Y : A, ∃ (m : ℕ) (i : Y ⟶ SymPlGH.tensorPow A V0 m) (p : SymPlGH.tensorPow A V0 m ⟶ Y), i ≫ p = 𝟙 Y

/-- **Generation of the simples by single powers**: every scalar simple has a nonzero arrow into
one tensor power of `V0`. -/
def SimpleRetracts {A : Type u} [Category.{v} A] [MonoidalCategory A] [Preadditive A]
    [Linear ℂ A] (V0 : A) : Prop :=
  ∀ Y : A, ScalarSimple Y → ∃ (m : ℕ) (x : Y ⟶ SymPlGH.tensorPow A V0 m), x ≠ 0

/-- Retracts of single powers generate the simples. -/
theorem PowerRetracts.simple_retracts {A : Type u} [Category.{v} A] [MonoidalCategory A]
    [Preadditive A] [Linear ℂ A] {V0 : A} (gen : PowerRetracts V0) : SimpleRetracts V0 := by
  intro Y hY
  obtain ⟨m, i, p, h⟩ := gen Y
  refine ⟨m, i, fun z => hY.id_ne_zero ?_⟩
  rw [← h, z, Limits.zero_comp]

section Frames

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- A scalar simple with a nonzero arrow into a tensor power has an isometry into that power. -/
theorem exists_isometry_of_arrow (V : Bool → C) {S : C} (hS : ScalarSimple S)
    (row : d.toComplexDagger.RowState S) {m : ℕ} (ι : S ⟶ SymPlGH.tensorPow C (V true) m)
    (h : ι ≠ 0) :
    ∃ w : S ⟶ real V (powWord m), w ≫ d.adjoint w = 𝟙 S := by
  let x : S ⟶ real V (powWord m) := ι ≫ eqToHom (real_powWord V m).symm
  have hx : x ≠ 0 := by
    intro z
    apply h
    have : ι = x ≫ eqToHom (real_powWord V m) := by simp [x]
    rw [this, z, zero_comp]
  obtain ⟨c, hc, hcx⟩ := arrow_norm_pos hS row x hx
  refine ⟨((Real.sqrt c)⁻¹ : ℂ) • x, ?_⟩
  rw [map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, hcx, smul_smul, smul_smul]
  have e : ((Real.sqrt c)⁻¹ : ℂ) * (starRingEnd ℂ) ((Real.sqrt c)⁻¹ : ℂ) * (c : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    rw [show ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * c : ℝ) = 1 by
      rw [← sq, inv_pow, Real.sq_sqrt hc.le, inv_mul_cancel₀ hc.ne']]
    simp
  rw [e, one_smul]

/-- **Every object has a frame in the words of `V`** when every scalar simple has a nonzero arrow
into a single power of `V true`. -/
theorem exists_frame_of_powers (V : Bool → C) (rows : ∀ A : C, d.toComplexDagger.RowState A)
    (fin : ∀ A : C, FiniteDimensional ℂ (A ⟶ A)) (ranges : HasProjectionRanges d.toComplexDagger)
    (gen : SimpleRetracts (V true)) (Y : C) : Nonempty (WordFrame d V Y) := by
  obtain ⟨n, D, orth⟩ := exists_orthogonalDecomposition rows fin ranges Y
  have hw : ∀ j, ∃ (m : ℕ) (w : (D.label j).val ⟶ real V (powWord m)), w ≫ d.adjoint w = 𝟙 _ := by
    intro j
    obtain ⟨m, ι, h⟩ := gen (D.label j).val (D.label j).property
    exact ⟨m, exists_isometry_of_arrow V (D.label j).property (rows _) ι h⟩
  choose m w hw using hw
  refine ⟨{ ι := Fin n, U := fun j => powWord (m j), a := fun j => D.out j ≫ w j, total := ?_ }⟩
  have e : ∀ j, (D.out j ≫ w j) ≫ d.adjoint (D.out j ≫ w j) = D.out j ≫ D.into j := by
    intro j
    rw [d.adjoint_comp, orth j, d.adjoint_adjoint, Category.assoc, ← Category.assoc (w j), hw j,
      Category.id_comp]
  simp only [e]
  exact D.total

end Frames

section Fibre

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RightRigidCategory C] [IsIdempotentComplete C]

/-- Tensor powers of an even object are even. -/
theorem parity_tensorPow_of_zero {d : MonoidalDagger C} (S : SymmetricSetting d) {V0 : C}
    (h : S.parity V0 = 0) : ∀ m, S.parity (SymPlGH.tensorPow C V0 m) = 0
  | 0 => S.parity_unit
  | m + 1 => by
    change S.parity (SymPlGH.tensorPow C V0 m ⊗ V0) = 0
    rw [S.parity_tensor, parity_tensorPow_of_zero S h m, h]
    simp

/-- **Trace test for a power generator**: if the generator has cups exchanged by the original
symmetry, no scalar simple is minus, so every parity vanishes. -/
theorem parity_eq_zero_of_simpleRetracts {d : MonoidalDagger C} (S : SymmetricSetting d)
    {V0 : C} (gen : SimpleRetracts V0) (P : ConjugatePair d V0)
    (hP : P.r ≫ (β_ P.dual V0).hom = P.s) (Y : C) : S.parity Y = 0 := by
  have h0 := parity_tensorPow_of_zero S (S.parity_eq_zero_of_exchanged P hP)
  have plus : ∀ L : C, ScalarSimple L → ¬ S.IsMinus L := by
    intro L hL minus
    obtain ⟨m, x, hx⟩ := gen L hL
    have e := S.comp_parity_of_simple hL x
    simp only [h0 m, comp_zero, minus, ite_true] at e
    exact hx e.symm
  unfold SymmetricSetting.parity
  exact Finset.sum_eq_zero fun j _ => by simp [plus _ ((S.decomp Y).label j).property]

/-- **The unitary super fibre with its parity**, for a generator with a nonzero arrow from every
scalar simple into one of its powers. -/
theorem exists_unitarySuperFibre_of_powers (d : MonoidalDagger C)
    (hunit : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : SymPlGH.HasFinDimHom C)
    (unit : ScalarSimple (𝟙_ C)) (V0 : C) (hgen : SimpleRetracts V0) :
    ∃ ω : UnitarySuperFibre C d,
      (∀ (X : C) (P : ConjugatePair d X), P.r ≫ (β_ P.dual X).hom = P.s → ω.γ X = 1) ∧
      ((∃ P : ConjugatePair d V0, P.r ≫ (β_ P.dual V0).hom = P.s) → ∀ X : C, ω.γ X = 1) := by
  have ranges : HasProjectionRanges d.toComplexDagger := hasProjectionRanges_of_isIdempotentComplete
  let S : SymmetricSetting d := ⟨hunit, unit, rows, fun A => fin A A, ranges⟩
  obtain ⟨P, hP⟩ := S.exists_exchanged V0
  let V : Bool → C := fun b => cond b V0 P.dual
  have hex : P.s ≫ (S.changedBraiding V0 P.dual).hom = P.r := by
    rw [← hP, Category.assoc, S.changed_symmetry, Category.comp_id]
  obtain ⟨ω, hβ⟩ := exists_wordReading S.changedSymmetric d S.changed_unitary unit rows
    (fun X Y => fin X Y) V P.r P.s (conjugateCups_of_pair P) hex
  have frames : ∀ Y : C, WordFrame d V Y := fun Y =>
    Classical.choice (exists_frame_of_powers V rows (fun A => fin A A) ranges hgen Y)
  let c := coordOf ω frames
  have hc : c (𝟙_ C) = unitCoord ω := coordOf_unit ω frames
  have h1 : (c (𝟙_ C)).m = 1 := by
    change (coordOf ω frames (𝟙_ C)).m = 1
    rw [coordOf_unit]
    rfl
  have hγ : ∀ X : C, S.parity X = 0 → gamma S c X = 1 := by
    intro X hX
    rw [gamma, gradeArrow, hX, smul_zero, sub_zero, cmap_id]
  refine ⟨{
    n := fun Y => (c Y).m
    γ := gamma S c
    map := cmap c
    J := Jmat c
    involution := gamma_sq S c
    selfAdjoint := gamma_adjoint S c
    injective := @fun _ _ => cmap_injective c
    map_id := cmap_id c
    map_comp := cmap_comp c
    map_adjoint := cmap_adjoint c
    even := gamma_even S c
    j_unitary := j_unitary c
    J_even := j_gamma S c
    j_natural := j_natural c
    J_assoc := J_assoc c
    unit_dim := h1
    unit_even := gamma_unit S c
    J_unitLeft := J_unitLeft c hc h1
    j_unitRight := j_unitRight c hc h1
    braiding := cmap_braiding S hβ c
    positiveBends := positive_bends S hβ c hc h1 }, ?_, ?_⟩
  · intro X Q hQ
    exact hγ X (S.parity_eq_zero_of_exchanged Q hQ)
  · rintro ⟨Q, hQ⟩ X
    exact hγ X (parity_eq_zero_of_simpleRetracts S hgen Q hQ X)

end Fibre

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C]
  [IsIdempotentComplete C] [RightRigidCategory C]
  {Γ : Type*} [CommGroup Γ] [Fintype Γ] (D : GradeProjectors C Γ)
  (T : D.toStructuralGrading.Balanced)
  (monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y))

end SymPlGH.Tensor.Symmetry
