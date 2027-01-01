module

public import SymPlGH.Problem.Placed.PlacedFieldChannel
public import SymPlGH.Core.NormalizedKrausChannel
public import SymPlGH.Problem.WeightedFieldCurrentNorms

/-!
# Anchors of the native field channel

The two mixed powers are Hadamard. Normalization uses the
exact mass of the fixed field, including any zero entries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype I] in
private theorem map_conjugate_sum (B : J → Matrix I I ℂ) :
    (∑ y, B y).map (starRingEnd ℂ) = ∑ y, (B y).map (starRingEnd ℂ) := by
  ext i j
  simp only [Matrix.map_apply,Matrix.sum_apply,map_sum]

omit [Fintype I] [Fintype J] in
private theorem map_conjugate_adjoint (B : Matrix I I ℂ) :
    Bᴴ.map (starRingEnd ℂ) = (B.map (starRingEnd ℂ))ᴴ :=
  Matrix.conjTranspose_map _ (fun _ => rfl)

omit [Fintype I] [Fintype J] in
private theorem map_conjugate_one [DecidableEq I] : (1 : Matrix I I ℂ).map (starRingEnd ℂ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

omit [Fintype J] in
private theorem conjugate_rowSum (B : Matrix I I ℂ) (z : ℂ) (rows : ∀ i, ∑ j, B i j = z) :
    B.map (starRingEnd ℂ) *ᵥ (fun _ => 1) = star z • (fun _ => 1) := by
  funext i
  have read := congrArg (starRingEnd ℂ) (rows i)
  simpa only [map_sum,starRingEnd_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,mul_one,
    Pi.smul_apply,smul_eq_mul] using read

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z))
  (A B : Matrix (Fin q) (Fin q) P.field.K) (f : Fin q → P.field.K)

/-- The field-current family in its two left host coordinates. -/
def fieldCurrentHost (conj : P.field.K →+* P.field.K)
    (A B : Matrix (Fin q) (Fin q) P.field.K) (f : Fin q → P.field.K) :
    Fin q → Fin q × Fin q → P.field.K :=
  fun y p => fieldCurrent conj A B f y p.1 p.2

include compatible in
/-- The adjacent Kraus operator at `y` of the field current host channel is the complex conjugate
    of the embedded field current at `y`. -/
theorem adjacentKraus_fieldCurrentHost (y : Fin q) :
    adjacentKraus (fieldChannelFactor embed (fieldCurrentHost conj A B f)) y =
      (fieldCurrent (starRingEnd ℂ) (A.map embed) (B.map embed) (embed ∘ f) y).map
        (starRingEnd ℂ) := by
  ext x z
  change star (embed (fieldCurrent conj A B f y x z)) = _
  rw [fieldCurrent_embed embed conj compatible]
  rfl

/-- The supported entry count normalizes the right covariances.
Zero values contribute exactly zero. -/
theorem fieldSupport_mass
    (unitOnSupport : ∀ y, f y ≠ 0 → ‖embed (f y)‖ = 1) :
    (∑ y, embed (f y) * star (embed (f y))) =
      (((Finset.univ : Finset (Fin q)).filter (fun y => f y ≠ 0)).card : ℂ) := by
  have term (y : Fin q) :
      embed (f y) * star (embed (f y)) = if f y ≠ 0 then (1 : ℂ) else 0 := by
    by_cases live : f y ≠ 0
    · rw [ite_eq_left live, Complex.star_def, Complex.mul_conj', unitOnSupport y live,
        Complex.ofReal_one,one_pow]
    · simp [not_ne_iff.mp live]
  simp_rw [term]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

include compatible in
/-- The normalized adjoint and forward channel fix both the
identity and the uniform rank-one matrix on the left shore. -/
theorem normalizedFieldChannel_anchors
    (order : 0 < q) {mass : ℕ} (positive : 0 < mass)
    (leftHadamard : (A.map embed).IsHadamard) (rightHadamard : (B.map embed).IsHadamard)
    (norm : (∑ y, embed (f y) * star (embed (f y))) = (mass : ℂ)) :
    let U := fieldChannelFactor embed (fieldCurrentHost conj A B f)
    let T := normalizedGramChannel U mass
    let one := entries (1 : Matrix (Fin q) (Fin q) ℂ)
    let uniform : Fin q × Fin q → ℂ := fun _ => 1
    T *ᵥ one = one ∧ Tᴴ *ᵥ one = one ∧ T *ᵥ uniform = uniform ∧ Tᴴ *ᵥ uniform = uniform := by
  let _ : Nonempty (Fin q) := ⟨⟨0,order⟩⟩
  let U := fieldChannelFactor embed (fieldCurrentHost conj A B f)
  let C := fieldCurrent (starRingEnd ℂ) (A.map embed) (B.map embed) (embed ∘ f)
  have kraus (y : Fin q) : adjacentKraus U y = (C y).map (starRingEnd ℂ) :=
    adjacentKraus_fieldCurrentHost embed conj compatible A B f y
  have rowCovariance : (∑ y, C y * (C y)ᴴ) = (mass : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) :=
    (fieldCurrent_sum_rowGram _ _ _ leftHadamard rightHadamard).trans (congrArg (· • _) norm)
  have columnCovariance : (∑ y, (C y)ᴴ * C y) = (mass : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) :=
    (fieldCurrent_sum_columnGram _ _ _ leftHadamard rightHadamard).trans (congrArg (· • _) norm)
  have massScalar :
      ((mass : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ)).map (starRingEnd ℂ) =
        (mass : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) := by
    rw [Matrix.map_smul' _ _ _ (map_mul _),starRingEnd_apply,star_natCast,map_conjugate_one]
  have rowEta (y : Fin q) : adjacentKraus U y *ᵥ (fun _ => 1) = star (embed (f y)) • (fun _ => 1) := by
    rw [kraus]
    exact conjugate_rowSum _ _ (fieldCurrent_rowSum _ _ _ rightHadamard leftHadamard y)
  have columnEta (y : Fin q) : (adjacentKraus U y)ᴴ *ᵥ (fun _ => 1) = embed (f y) • (fun _ => 1) := by
    rw [kraus,← map_conjugate_adjoint]
    simpa only [star_star] using conjugate_rowSum (C y)ᴴ (star (embed (f y)))
      (fieldCurrent_adjoint_rowSum _ _ _ leftHadamard rightHadamard y)
  have uniformRead : entries (Matrix.vecMulVec (fun _ : Fin q => 1) (star (fun _ : Fin q => (1 : ℂ)))) =
      (fun _ : Fin q × Fin q => 1) := by
    funext ⟨x,z⟩
    simp only [entries,Matrix.vecMulVec_apply,Pi.star_apply,star_one,mul_one]
  refine ⟨normalizedGramChannel_identity U positive ?_,
    normalizedGramChannel_adjoint_identity U positive ?_,?_,?_⟩
  · simp_rw [kraus,← map_conjugate_adjoint,← Matrix.map_mul]
    rw [← map_conjugate_sum,rowCovariance,massScalar]
  · simp_rw [kraus,← map_conjugate_adjoint,← Matrix.map_mul]
    rw [← map_conjugate_sum,columnCovariance,massScalar]
  · rw [← uniformRead]
    exact normalizedGramChannel_eigenline U positive (fun _ => 1) (fun y => star (embed (f y)))
      rowEta (by simpa only [star_star,mul_comm (star _)] using norm)
  · rw [← uniformRead,normalizedGramChannel_adjoint]
    exact normalizedGramChannel_eigenline (adjointAdjacentFactor U) positive (fun _ => 1) (embed ∘ f)
      (by simpa only [adjacentKraus_adjointAdjacentFactor,Function.comp_apply] using columnEta) norm

end SymPlGH.TwoSorted.FieldReaderCycle
