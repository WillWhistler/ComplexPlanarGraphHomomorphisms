module

public import SymPlGH.Evaluation.Frames.Transport

/-!
# Lemma 13.3 (the range lemma), the mirror form

Let `U : Y ⊗ X → X ⊗ Y'` be a unitary with `U (𝟙_Y ⊗ x) = x ⊗ 𝟙_{Y'}` for all `x`, where `𝟙_Y`, `𝟙_{Y'}` are
nonzero vectors, let `P` be a projection on `Y` that fixes `𝟙_Y`, and let `P'` be the normalised partial trace of
`U (P ⊗ 1) U^*` over the first factor `X`. If the powers of `P'` lie on finitely many lines, then `P'` is a
projection of the rank of `P` that fixes `𝟙_{Y'}`, and `U (P ⊗ 1) U^* = 1 ⊗ P'`; if moreover `Y' = Y` and
`U (y ⊗ ξ) = ξ ⊗ y` for one nonzero vector `ξ` of `X` and all `y`, then `P' = P`.

The proof applies the range lemma (`RangeTransport`) to the unitary obtained from `U` by exchanging the two
tensor factors of its source and those of its target.

* `mirrorRange`, `partialTraceLeft`, `mirrorProjection`: `U (P ⊗ 1) U^*` and its normalised partial trace over `X`.
* `rangeLemma_mirror`: the mirror form for `Y'` arbitrary.
* `rangeLemma_mirror_eq`: the last clause, `P' = P`.
* `rangeLemma_mirror_full`: the whole statement for `Y' = Y`, the last clause included.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.RangeLemmaMirror

open Matrix SymPlGH.Evaluation.Frames
open scoped Matrix Kronecker

variable {X Y Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y']

/-- `U (P ⊗ 1) U^*`, on `X ⊗ Y'`. -/
def mirrorRange (U : Matrix (X × Y') (Y × X) ℂ) (P : Matrix Y Y ℂ) : Matrix (X × Y') (X × Y') ℂ :=
  U * (P ⊗ₖ (1 : Matrix X X ℂ)) * Uᴴ

/-- The partial trace over the first leg. -/
def partialTraceLeft (Z : Matrix (X × Y') (X × Y') ℂ) : Matrix Y' Y' ℂ :=
  fun b b' => ∑ x, Z (x, b) (x, b')

/-- `P'`, the normalised partial trace of `U (P ⊗ 1) U^*` over the first factor `X`. -/
def mirrorProjection (U : Matrix (X × Y') (Y × X) ℂ) (P : Matrix Y Y ℂ) : Matrix Y' Y' ℂ :=
  ((Fintype.card X : ℂ)⁻¹) • partialTraceLeft (mirrorRange U P)

/-- The unitary with the two factors of its source and of its target exchanged. -/
def swapped (U : Matrix (X × Y') (Y × X) ℂ) : Matrix (Y' × X) (X × Y) ℂ :=
  U.submatrix (Equiv.prodComm Y' X) (Equiv.prodComm X Y)

theorem one_kron_eq_submatrix (P : Matrix Y Y ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ P) = (P ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodComm X Y) (Equiv.prodComm X Y) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp [kroneckerMap_apply, mul_comm]

theorem swapped_conjTranspose (U : Matrix (X × Y') (Y × X) ℂ) :
    (swapped U)ᴴ = Uᴴ.submatrix (Equiv.prodComm X Y) (Equiv.prodComm Y' X) := by
  unfold swapped
  rw [conjTranspose_submatrix]

theorem transportedRange_swapped (U : Matrix (X × Y') (Y × X) ℂ) (P : Matrix Y Y ℂ) :
    transportedRange (swapped U) P =
      (mirrorRange U P).submatrix (Equiv.prodComm Y' X) (Equiv.prodComm Y' X) := by
  unfold transportedRange mirrorRange
  rw [swapped_conjTranspose, one_kron_eq_submatrix, swapped, submatrix_mul_equiv, submatrix_mul_equiv]

theorem transportedProjection_swapped (U : Matrix (X × Y') (Y × X) ℂ) (P : Matrix Y Y ℂ) :
    transportedProjection (swapped U) P = mirrorProjection U P := by
  unfold transportedProjection mirrorProjection
  rw [transportedRange_swapped]
  rfl

theorem swapped_mulVec_tensorVec (U : Matrix (X × Y') (Y × X) ℂ) (x : X → ℂ) (y : Y → ℂ) :
    swapped U *ᵥ tensorVec x y = (U *ᵥ tensorVec y x) ∘ (Equiv.prodComm Y' X) := by
  unfold swapped
  rw [submatrix_mulVec_equiv]
  congr 2
  funext p
  simp [tensorVec, mul_comm]

theorem comp_prodComm_tensorVec {A B : Type} (u : A → ℂ) (v : B → ℂ) :
    tensorVec u v ∘ (Equiv.prodComm B A) = tensorVec v u := by
  funext p
  simp [tensorVec, mul_comm]

private theorem trace_eq_rank_of_idem {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (h : A * A = A) : A.trace = (A.rank : ℂ) := by
  have he : IsIdempotentElem A.mulVecLin := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, h]
  have h2 := LinearMap.IsProj.trace ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he)
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ n), LinearMap.toMatrix_eq_toMatrix',
    ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] at h2
  rw [h2, ← Matrix.finrank_range_mulVecLin, Matrix.toLin'_apply']

variable {U : Matrix (X × Y') (Y × X) ℂ} {ηY : Y → ℂ} {ηY' : Y' → ℂ} {P : Matrix Y Y ℂ}

/-- The hypotheses of the range lemma for the exchanged unitary. -/
theorem rangeTransport_swapped (unitaryLeft : Uᴴ * U = 1) (unitaryRight : U * Uᴴ = 1)
    (anchor : ∀ x : X → ℂ, U *ᵥ tensorVec ηY x = tensorVec x ηY')
    (projection : IsOrthProjection P) (fixed : P *ᵥ ηY = ηY) :
    RangeTransport (swapped U) ηY ηY' P where
  unitaryLeft := by
    rw [swapped_conjTranspose, swapped, submatrix_mul_equiv, unitaryLeft, submatrix_one_equiv]
  unitaryRight := by
    rw [swapped_conjTranspose, swapped, submatrix_mul_equiv, unitaryRight, submatrix_one_equiv]
  anchor := fun x => by
    rw [swapped_mulVec_tensorVec, anchor, comp_prodComm_tensorVec]
  projection := projection
  fixed := fixed

/-- **Lemma 13.3, the mirror form**, first part. Let `U : Y ⊗ X → X ⊗ Y'` be a unitary with
`U (𝟙_Y ⊗ x) = x ⊗ 𝟙_{Y'}` for all `x`, where `𝟙_Y` and `𝟙_{Y'}` are nonzero vectors, let `P` be a projection on `Y`
that fixes `𝟙_Y`, and let `P'` be the normalised partial trace of `U (P ⊗ 1) U^*` over the first factor `X`. If the
powers of `P'` lie on finitely many lines, then `P'` is a projection of the rank of `P` that fixes `𝟙_{Y'}`, and
`U (P ⊗ 1) U^* = 1 ⊗ P'`. -/
theorem rangeLemma_mirror [Nonempty X] (unitaryLeft : Uᴴ * U = 1) (unitaryRight : U * Uᴴ = 1)
    (anchor : ∀ x : X → ℂ, U *ᵥ tensorVec ηY x = tensorVec x ηY') (_hηY : ηY ≠ 0) (hηY' : ηY' ≠ 0)
    (projection : IsOrthProjection P) (fixed : P *ᵥ ηY = ηY)
    (finite : FinitePowerRays (mirrorProjection U P)) :
    IsOrthProjection (mirrorProjection U P) ∧ (mirrorProjection U P).rank = P.rank ∧
      trace (mirrorProjection U P) = trace P ∧ mirrorProjection U P *ᵥ ηY' = ηY' ∧
      U * (P ⊗ₖ (1 : Matrix X X ℂ)) * Uᴴ = (1 : Matrix X X ℂ) ⊗ₖ mirrorProjection U P := by
  have T := rangeTransport_swapped unitaryLeft unitaryRight anchor projection fixed
  rw [← transportedProjection_swapped] at finite ⊢
  have hproj := T.projection_isOrthProjection hηY' finite
  have htr := T.trace_projection_eq
  refine ⟨hproj, ?_, htr, T.projection_fixes, ?_⟩
  · have e1 := trace_eq_rank_of_idem hproj.idempotent
    have e2 := trace_eq_rank_of_idem projection.idempotent
    rw [htr, e2] at e1
    exact_mod_cast e1.symm
  · have hk := T.range_eq_kronecker hηY' finite
    rw [transportedRange_swapped] at hk
    have := congrArg (fun Z => Z.submatrix (Equiv.prodComm X Y') (Equiv.prodComm X Y')) hk
    simp only [submatrix_submatrix] at this
    have c : (Equiv.prodComm Y' X) ∘ (Equiv.prodComm X Y') = id := by
      funext p; simp
    rw [c, submatrix_id_id] at this
    unfold mirrorRange at this
    rw [transportedProjection_swapped, this]
    ext ⟨x, b⟩ ⟨x', b'⟩
    simp [kroneckerMap_apply, mul_comm, transportedProjection_swapped]

/-- **Lemma 13.3, the mirror form, last clause**: with `Y' = Y` and `U (y ⊗ ξ) = ξ ⊗ y` for one nonzero `ξ` and all
`y`, `P' = P`. -/
theorem rangeLemma_mirror_eq [Nonempty X] {V : Matrix (X × Y) (Y × X) ℂ} {η : Y → ℂ}
    (unitaryLeft : Vᴴ * V = 1) (unitaryRight : V * Vᴴ = 1)
    (anchor : ∀ x : X → ℂ, V *ᵥ tensorVec η x = tensorVec x η) (hη : η ≠ 0)
    (projection : IsOrthProjection P) (fixed : P *ᵥ η = η)
    (finite : FinitePowerRays (mirrorProjection V P)) {ξ : X → ℂ} (hξ : ξ ≠ 0)
    (second : ∀ y : Y → ℂ, V *ᵥ tensorVec y ξ = tensorVec ξ y) :
    mirrorProjection V P = P := by
  have T := rangeTransport_swapped unitaryLeft unitaryRight anchor projection fixed
  rw [← transportedProjection_swapped] at finite ⊢
  exact T.projection_eq_of_anchor hη finite hξ fun y => by
    rw [swapped_mulVec_tensorVec, second, comp_prodComm_tensorVec]

/-- **Lemma 13.3, the mirror form, the whole statement when `Y' = Y`**: the conclusions of `rangeLemma_mirror`, and
`P' = P` as soon as `U (y ⊗ ξ) = ξ ⊗ y` for one nonzero vector `ξ` of `X` and all `y`. -/
theorem rangeLemma_mirror_full [Nonempty X] {V : Matrix (X × Y) (Y × X) ℂ} {η : Y → ℂ}
    (unitaryLeft : Vᴴ * V = 1) (unitaryRight : V * Vᴴ = 1)
    (anchor : ∀ x : X → ℂ, V *ᵥ tensorVec η x = tensorVec x η) (hη : η ≠ 0)
    (projection : IsOrthProjection P) (fixed : P *ᵥ η = η)
    (finite : FinitePowerRays (mirrorProjection V P)) :
    (IsOrthProjection (mirrorProjection V P) ∧ (mirrorProjection V P).rank = P.rank ∧
      trace (mirrorProjection V P) = trace P ∧ mirrorProjection V P *ᵥ η = η ∧
      V * (P ⊗ₖ (1 : Matrix X X ℂ)) * Vᴴ = (1 : Matrix X X ℂ) ⊗ₖ mirrorProjection V P) ∧
    ∀ ξ : X → ℂ, ξ ≠ 0 → (∀ y : Y → ℂ, V *ᵥ tensorVec y ξ = tensorVec ξ y) → mirrorProjection V P = P :=
  ⟨rangeLemma_mirror unitaryLeft unitaryRight anchor hη hη projection fixed finite,
    fun _ hξ second => rangeLemma_mirror_eq unitaryLeft unitaryRight anchor hη projection fixed finite hξ second⟩

end SymPlGH.Paper.RangeLemmaMirror
