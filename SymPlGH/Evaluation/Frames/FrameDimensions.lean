module

public import SymPlGH.Evaluation.Frames.FrameAmbient

/-!
# The dimensions of the frame category

See Section 43.

The basis of a reference Frobenius normalization of an algebra is linearly independent, so its size is at
most the dimension of the algebra (`RefFrobenius.k_le_finrank`). The algebra of left multiplications of a
special Frobenius algebra on `X` is determined by its value on the unit, so it has dimension at most `|X|`
(`regularAlg_finrank_le`). Hence the reference of the frame category has size at most the dimension of the
realized frame (`refFrobenius_k_le`), which is `(k - 1)!` for the full frame (`frameN_full`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
open scoped Kronecker

/-- **The basis of a reference Frobenius normalization is linearly independent**, so it has at most the
dimension of the algebra. -/
theorem RefFrobenius.k_le_finrank {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] [FiniteDimensional ℂ K]
    (F : RefFrobenius K) : F.k ≤ Module.finrank ℂ K := by
  have hli : LinearIndependent ℂ F.b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrArg (fun x => F.τ (F.b j * x)) hc
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, F.orthonormal, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_zero, map_zero] at h
    exact h
  simpa using hli.fintype_card_le_finrank

/-- **The algebra of left multiplications of a special Frobenius algebra on `X` has dimension at most
`|X|`**: a left multiplication is determined by its value on the unit. -/
theorem regularAlg_finrank_le {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ)
    {η : Matrix X Unit ℂ} (laws : SpecialDaggerFrobeniusMatrix m η 1) :
    Module.finrank ℂ (regularAlg m laws) ≤ Fintype.card X := by
  let φ : regularAlg m laws →ₗ[ℂ] Matrix X Unit ℂ :=
    { toFun := fun T => (T : Matrix X X ℂ) * η
      map_add' := fun T S => Matrix.add_mul _ _ _
      map_smul' := fun c T => Matrix.smul_mul _ _ _ }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro T hT
    have hTη : (T : Matrix X X ℂ) * η = 0 := hT
    have hT' : (T : Matrix X X ℂ) * m = m * ((T : Matrix X X ℂ) ⊗ₖ (1 : Matrix X X ℂ)) := T.2
    have hins : ((T : Matrix X X ℂ) ⊗ₖ (1 : Matrix X X ℂ)) * insertLeftUnit η =
        insertLeftUnit ((T : Matrix X X ℂ) * η) := by
      ext ⟨a, b⟩ c
      simp [insertLeftUnit, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    apply Subtype.ext
    change (T : Matrix X X ℂ) = 0
    calc (T : Matrix X X ℂ) = (T : Matrix X X ℂ) * (m * insertLeftUnit η) := by
          rw [laws.leftUnit, Matrix.mul_one]
      _ = m * insertLeftUnit ((T : Matrix X X ℂ) * η) := by
          rw [← Matrix.mul_assoc, hT', Matrix.mul_assoc, hins]
      _ = 0 := by
          rw [hTη]
          ext i j
          simp [insertLeftUnit, Matrix.mul_apply]
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_matrix] using h

namespace FrameCat

variable (U : FrameCat.Input)

/-- **The reference of the frame category has size at most the dimension of the realized frame.** -/
theorem refFrobenius_k_le : (refFrobenius U).k ≤ U.N := by
  have : FiniteDimensional ℂ (cornerAlg (U.B.frame_corner U.D U.m)) :=
    Module.Finite.of_basis (refFrobenius U).basis
  have : FiniteDimensional ℂ (regularAlg (U.B.frameMulCo U.D U.m) (U.B.frameCo_sdf U.D U.m)) :=
    FiniteDimensional.finiteDimensional_submodule
      (regularAlg (U.B.frameMulCo U.D U.m) (U.B.frameCo_sdf U.D U.m)).toSubalgebra.toSubmodule
  have h1 := RefFrobenius.k_le_finrank (refFrobenius U)
  let ψ : regularAlg (U.B.frameMulCo U.D U.m) (U.B.frameCo_sdf U.D U.m) →ₗ[ℂ]
      cornerAlg (U.B.frame_corner U.D U.m) :=
    { toFun := fun T => ⟨cornerHom (U.B.frame_corner U.D U.m) T, ⟨T, rfl⟩⟩
      map_add' := fun T S => Subtype.ext (map_add (cornerHom (U.B.frame_corner U.D U.m)) T S)
      map_smul' := fun c T => Subtype.ext (map_smul (cornerHom (U.B.frame_corner U.D U.m)) c T) }
  have hsurj : Function.Surjective ψ := by
    rintro ⟨x, ⟨T, hT⟩⟩
    exact ⟨T, Subtype.ext hT⟩
  have h2 := LinearMap.finrank_range_le ψ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h2
  have h3 := regularAlg_finrank_le (U.B.frameMulCo U.D U.m) (U.B.frameCo_sdf U.D U.m)
  rw [Fintype.card_fin] at h3
  exact h1.trans (h2.trans h3)

/-- **The realized full frame has dimension `(k - 1)!`.** -/
theorem frameN_full (hm : U.m = U.k - 1) : U.N = (U.k - 1).factorial := by
  change U.B.frameDim U.D U.m = _
  rw [U.B.frameDim_eq U.D U.m U.hD, hm, Nat.descFactorial_self]

end FrameCat

end SymPlGH.Evaluation.Frames
