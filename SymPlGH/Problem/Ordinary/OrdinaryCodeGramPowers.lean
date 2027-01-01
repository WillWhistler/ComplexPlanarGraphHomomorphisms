module

public import SymPlGH.Core.OrdinaryReducedGramCoefficientRead
public import SymPlGH.Problem.Ordinary.OrdinaryRectangularValue
public import SymPlGH.Problem.Binary.BinaryFrameCoefficientEmbedding
public import SymPlGH.Problem.SupportedCodePair

/-!
# The even-code Gram test with an ordinary graph witness

Serial powers of the actual Gram stay in the same ordinary
palette. The fixed code inclusion reads those same projective
rays as powers of the literal Gram of the categorical code.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH
open SymPlGH.TwoSorted (operatorContour supportCongruence)
open scoped Classical Matrix

variable {C K I : Type} [Fintype C] [Field K] [Fintype I] [DecidableEq I] {n : ℕ}
  {tables : Set (Matrix C C K)}

local notation "Slot" => Fin n → C
local notation "Contour" => Fin (n+n) → C

/-- Finiteness of the ordinary graph rays at the actual contour
controls the positive powers of the supported code read. -/
theorem OrderedTensorLibrary.Rectangular.finite_supportedPowerRays {L : OrderedTensorLibrary C K}
    {T : Matrix Slot Slot K} (actual : L.Rectangular T)
    (embed : K →+* ℂ) (J : Matrix Slot I ℂ) (iso : Jᴴ * J = 1)
    (A : Matrix I I ℂ) (s : ℂ) (live : s ≠ 0)
    (read : T.map embed = s • (J * A * Jᴴ))
    (finite : (projectiveRay K '' L.values (n+n)).Finite) :
    (Set.range (fun k : ℕ => projectiveRay ℂ (A ^ (k+1)))).Finite := by
  have actualPower (k : ℕ) : L.Rectangular (T ^ (k+1)) := by
    induction k with
    | zero => simpa only [Nat.zero_add, pow_one]
    | succ k ih =>
      rw [pow_succ _ (k+1)]
      exact L.series actual ih
  let body (k : ℕ) := ordinaryRectangularTensor (T ^ (k+1))
  have bodyRays : (projectiveRay K '' Set.range body).Finite :=
    finite.subset (Set.image_mono (Set.range_subset_iff.mpr actualPower))
  let cut : (Contour → K) →ₗ[K] (Slot × Slot → K) :=
    { toFun := fun f p => f (operatorContour p.2 p.1)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have entries := finite_projectiveRay_image K cut (Set.range body) bodyRays
  have mapped := finite_projectiveRays_coefficientMap embed _ entries
  let assemble := (matrixFromEntries : (Slot × Slot → ℂ) ≃ₗ[ℂ] Matrix Slot Slot ℂ).toLinearMap
  let pull := (supportCongruence Jᴴ).comp assemble
  apply (finite_projectiveRay_image ℂ pull _ mapped).subset
  rintro _ ⟨k, rfl⟩
  have old : cut (body k) ∈ cut '' Set.range body := ⟨body k, Set.mem_range_self k, rfl⟩
  refine ⟨pull (embed ∘ cut (body k)), ⟨_, ⟨cut (body k), old, rfl⟩, rfl⟩, ?_⟩
  have table : assemble (embed ∘ cut (body k)) = (T ^ (k+1)).map embed := by
    ext y x
    change embed (ordinaryRectangularTensor (T ^ (k+1)) (operatorContour x y)) =
      embed ((T ^ (k+1)) y x)
    rw [ordinaryRectangularTensor_contour]
  change projectiveRay ℂ (Jᴴ * assemble (embed ∘ cut (body k)) * (Jᴴ)ᴴ) = _
  rw [table, Matrix.conjTranspose_conjTranspose, Matrix.map_pow, read, smul_pow,
    Matrix.mul_smul, Matrix.smul_mul, projectiveRay_smul_nonzero ℂ _ (pow_ne_zero _ live)]
  have power (k : ℕ) : (J * A * Jᴴ) ^ (k+1) = J * A^(k+1) * Jᴴ := by
    induction k with
    | zero => simp only [Nat.zero_add, pow_one]
    | succ k ih =>
      rw [pow_succ _ (k+1), ih, pow_succ A (k+1)]
      calc
        _ = J * A^(k+1) * (Jᴴ * J) * A * Jᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [iso, Matrix.mul_one, Matrix.mul_assoc J]
  rw [power]
  congr 1
  calc
    _ = (Jᴴ * J) * A^(k+1) * (Jᴴ * J) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [iso, Matrix.one_mul, Matrix.mul_one]

/-- Finiteness of the ordinary graph rays at the actual contour
controls the positive powers of the supported code read. -/
theorem IsOrdinaryRectangularValue.finite_supportedPowerRays
    {T : Matrix Slot Slot K} (actual : IsOrdinaryRectangularValue tables T)
    (embed : K →+* ℂ) (J : Matrix Slot I ℂ) (iso : Jᴴ * J = 1)
    (A : Matrix I I ℂ) (s : ℂ) (live : s ≠ 0)
    (read : T.map embed = s • (J * A * Jᴴ))
    (finite : (projectiveRay K '' orderedBoundaryGraphValues tables (n+n)).Finite) :
    (Set.range (fun k : ℕ => projectiveRay ℂ (A ^ (k+1)))).Finite :=
  OrderedTensorLibrary.Rectangular.finite_supportedPowerRays (L := .ordinary tables) actual embed J iso A s live read finite

end SymPlGH
