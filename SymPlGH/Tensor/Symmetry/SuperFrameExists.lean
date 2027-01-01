module

public import SymPlGH.Tensor.Symmetry.SuperFrames
public import SymPlGH.Tensor.Symmetry.Semisimple
public import SymPlGH.Tensor.Category.TensorPow

/-!
# Every object has a frame in words

Theorem 13.32: it suffices to work on a countable list of generating objects and their words and then to split
projections, and the list of all simples may be taken. Every object is an orthogonal sum of scalar simples
(`exists_orthogonalDecomposition`). A scalar simple that is a
retract of a sum of tensor powers of `V` has a nonzero arrow into one power; rescaled, it is an
isometry (`exists_isometry_pow`), since the squared norm of an arrow out of a scalar simple is a
positive scalar (`arrow_norm_pos`). The powers are words in `D = V` (`real_powWord`). Hence every
object has a frame (`exists_frame`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Limits
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.CompactOpening
open scoped ComplexOrder

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The squared norm of a nonzero arrow out of a scalar simple is a positive scalar.** -/
theorem arrow_norm_pos {S Z : C} (hS : ScalarSimple S) (row : d.toComplexDagger.RowState S)
    (x : S ⟶ Z) (hx : x ≠ 0) : ∃ c : ℝ, 0 < c ∧ x ≫ d.adjoint x = (c : ℂ) • 𝟙 S := by
  obtain ⟨c, hc⟩ := hS.scalar (x ≫ d.adjoint x)
  set φ := row.functional
  have h1 : φ (𝟙 S) = star (φ (𝟙 S)) := by rw [← row.hermitian, d.adjoint_id]
  have h1ne : φ (𝟙 S) ≠ 0 := by
    intro z
    apply hS.id_ne_zero
    apply row.faithful S (𝟙 S)
    rw [d.adjoint_id, Category.id_comp, z]
  have h1re : 0 ≤ (φ (𝟙 S)).re := by
    have := row.positive S (𝟙 S)
    rwa [d.adjoint_id, Category.id_comp] at this
  have h1pos : 0 < φ (𝟙 S) := by
    have him : (φ (𝟙 S)).im = 0 := by
      have := congrArg Complex.im h1
      simp at this; linarith
    refine Complex.lt_def.mpr ⟨?_, by simp [him]⟩
    rcases h1re.lt_or_eq with hl | he
    · simpa using hl
    · exact absurd (Complex.ext (by simpa using he.symm) (by simpa using him)) h1ne
  have h2 : φ (x ≫ d.adjoint x) = star (φ (x ≫ d.adjoint x)) := by
    rw [← row.hermitian, d.adjoint_comp, d.adjoint_adjoint]
  have h2ne : φ (x ≫ d.adjoint x) ≠ 0 := fun z => hx (row.faithful Z x z)
  have h2pos : 0 < φ (x ≫ d.adjoint x) := by
    have hre := row.positive Z x
    have him : (φ (x ≫ d.adjoint x)).im = 0 := by
      have := congrArg Complex.im h2
      simp at this; linarith
    refine Complex.lt_def.mpr ⟨?_, by simp [him]⟩
    rcases hre.lt_or_eq with hl | he
    · simpa using hl
    · exact absurd (Complex.ext (by simpa using he.symm) (by simpa using him)) h2ne
  rw [hc, map_smul, smul_eq_mul] at h2pos
  have hcpos : 0 < c := by
    have e : c = (c * φ (𝟙 S)) * (φ (𝟙 S))⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ h1ne, mul_one]
    rw [e]
    exact mul_pos h2pos (inv_pos.mpr h1pos)
  obtain ⟨hre, him⟩ := Complex.lt_def.mp hcpos
  refine ⟨c.re, by simpa using hre, ?_⟩
  rw [hc]
  congr 1
  exact Complex.ext (by simp) (by simpa using him.symm)

/-- The word `D ⋯ D` of a tensor power. -/
def powWord : ℕ → Word Bool
  | 0 => .empty
  | m + 1 => .tensor (powWord m) (.letter true)

/-- The realization of the power word of length `m` is the `m`-th tensor power of the true
    generator. -/
theorem real_powWord (V : Bool → C) : ∀ m, real V (powWord m) = SymPlGH.tensorPow C (V true) m
  | 0 => rfl
  | m + 1 => by
    change real V (powWord m) ⊗ V true = SymPlGH.tensorPow C (V true) m ⊗ V true
    rw [real_powWord V m]

/-- **A scalar-simple retract of tensor powers has an isometry into a power.** -/
theorem exists_isometry_pow [HasFiniteBiproducts C] (V : Bool → C) {S : C} (hS : ScalarSimple S)
    (row : d.toComplexDagger.RowState S) {k : ℕ} (ns : Fin k → ℕ)
    (ι : S ⟶ ⨁ fun i => SymPlGH.tensorPow C (V true) (ns i))
    (π : (⨁ fun i => SymPlGH.tensorPow C (V true) (ns i)) ⟶ S) (h : ι ≫ π = 𝟙 S) :
    ∃ (m : ℕ) (w : S ⟶ real V (powWord m)), w ≫ d.adjoint w = 𝟙 S := by
  have hne : ∃ i, ι ≫ biproduct.π _ i ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply hS.id_ne_zero
    rw [← h, ← Category.id_comp π, ← biproduct.total, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Category.assoc, ← Category.assoc, hall i, zero_comp, zero_comp]
  obtain ⟨i, hi⟩ := hne
  let x : S ⟶ real V (powWord (ns i)) :=
    ι ≫ biproduct.π _ i ≫ eqToHom (real_powWord V (ns i)).symm
  have hx : x ≠ 0 := by
    intro z
    apply hi
    have : x ≫ eqToHom (real_powWord V (ns i)) = ι ≫ biproduct.π _ i := by simp [x]
    rw [← this, z, zero_comp]
  obtain ⟨c, hc, hcx⟩ := arrow_norm_pos hS row x hx
  refine ⟨ns i, ((Real.sqrt c)⁻¹ : ℂ) • x, ?_⟩
  rw [map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, hcx, smul_smul, smul_smul]
  have hs : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have e : ((Real.sqrt c)⁻¹ : ℂ) * (starRingEnd ℂ) ((Real.sqrt c)⁻¹ : ℂ) * (c : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    rw [show ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * c : ℝ) = 1 by
      rw [← sq, inv_pow, Real.sq_sqrt hc.le, inv_mul_cancel₀ hc.ne']]
    simp
  rw [e, one_smul]

/-- **Every object has a frame in the words of `D`.** -/
theorem exists_frame [HasFiniteBiproducts C] (V : Bool → C) (rows : ∀ A : C, d.toComplexDagger.RowState A)
    (fin : ∀ A : C, FiniteDimensional ℂ (A ⟶ A)) (ranges : HasProjectionRanges d.toComplexDagger)
    (gen : SymPlGH.RetractGeneratedBy C (V true)) (Y : C) : Nonempty (WordFrame d V Y) := by
  obtain ⟨n, D, orth⟩ := exists_orthogonalDecomposition rows fin ranges Y
  have hw : ∀ j, ∃ (m : ℕ) (w : (D.label j).val ⟶ real V (powWord m)), w ≫ d.adjoint w = 𝟙 _ := by
    intro j
    obtain ⟨k, ns, ι, π, h⟩ := gen (D.label j).val
    exact exists_isometry_pow V (D.label j).property (rows _) ns ι π h
  choose m w hw using hw
  refine ⟨{ ι := Fin n, U := fun j => powWord (m j), a := fun j => D.out j ≫ w j, total := ?_ }⟩
  have e : ∀ j, (D.out j ≫ w j) ≫ d.adjoint (D.out j ≫ w j) = D.out j ≫ D.into j := by
    intro j
    rw [d.adjoint_comp, orth j, d.adjoint_adjoint, Category.assoc, ← Category.assoc (w j), hw j,
      Category.id_comp]
  simp only [e]
  exact D.total

end SymPlGH.Tensor.Symmetry
