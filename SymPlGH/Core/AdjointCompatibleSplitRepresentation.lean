module

public import SymPlGH.Core.AdjointClosedMatrixAlgebraSplit
public import SymPlGH.Core.SplitMatrixBlockEmbedding
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Adjoint-compatible split matrix coordinates

A faithful finite matrix representation contains the
defining module of each simple block. Choose orthonormal
coordinates on these invariant modules. Restriction
of an operator and its adjoint to the same module then
gives the two conjugate transpose matrices in the chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Module
open scoped Classical InnerProductSpace

variable {H : Type*} [Fintype H] [DecidableEq H]

private theorem isometricIntertwiner_adjoint {K : Type*} [Fintype K] [DecidableEq K]
    (incl : EuclideanSpace ℂ K →ₗᵢ[ℂ] EuclideanSpace ℂ H)
    (A B : Matrix H H ℂ) (C D : Matrix K K ℂ)
    (left : ∀ x, incl (C.toEuclideanLin x) = A.toEuclideanLin (incl x))
    (right : ∀ x, incl (D.toEuclideanLin x) = B.toEuclideanLin (incl x))
    (dag : B = Aᴴ) : D = Cᴴ := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  calc
    ⟪D.toEuclideanLin x, y⟫_ℂ =
      ⟪incl (D.toEuclideanLin x), incl y⟫_ℂ := (incl.inner_map_map _ _).symm
    _ = ⟪B.toEuclideanLin (incl x), incl y⟫_ℂ := by rw [right]
    _ = ⟪incl x, A.toEuclideanLin (incl y)⟫_ℂ := by
      rw [dag, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    _ = _ := by rw [← left, incl.inner_map_map]

private def conjugateEuclideanMatrices {K : Type*} [Fintype K] [DecidableEq K]
    (T : EuclideanSpace ℂ K ≃ₗ[ℂ] EuclideanSpace ℂ K) :
    Matrix K K ℂ ≃ₐ[ℂ] Matrix K K ℂ :=
  let mat := Matrix.toLpLinAlgEquiv (R := ℂ) (n := K) 2
  mat.trans ((T.conjAlgEquiv ℂ).trans mat.symm)

private theorem conjugateEuclideanMatrices_apply {K : Type*} [Fintype K] [DecidableEq K]
    (T : EuclideanSpace ℂ K ≃ₗ[ℂ] EuclideanSpace ℂ K)
    (A : Matrix K K ℂ) (x : EuclideanSpace ℂ K) :
    (conjugateEuclideanMatrices T A).toEuclideanLin x = T (A.toEuclideanLin (T.symm x)) := by
  let mat := Matrix.toLpLinAlgEquiv (R := ℂ) (n := K) 2
  let L : Module.End ℂ (EuclideanSpace ℂ K) := (T.conjAlgEquiv ℂ) (mat A)
  change mat (mat.symm L) x = L x
  rw [mat.apply_symm_apply]

private theorem blockCoordinates_compatible {r : ℕ} (d : Fin r → ℕ)
    (represent : SplitMatrixProduct d →ₐ[ℂ] Matrix H H ℂ)
    (i : Fin r) (W : (Fin (d i) → ℂ) →ₗ[ℂ] (H → ℂ)) (inj : Function.Injective W)
    (act : ∀ A : SplitMatrixProduct d, ∀ x, represent A *ᵥ W x = W (A i *ᵥ x)) :
    ∃ C : Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ,
      ∀ A B : SplitMatrixProduct d, represent B = (represent A)ᴴ → C (B i) = (C (A i))ᴴ := by
  let Y := EuclideanSpace ℂ H
  let Z := EuclideanSpace ℂ (Fin (d i))
  let h := WithLp.linearEquiv 2 ℂ (H → ℂ)
  let k := WithLp.linearEquiv 2 ℂ (Fin (d i) → ℂ)
  let D : Z →ₗ[ℂ] Y := h.symm.toLinearMap ∘ₗ W ∘ₗ k.toLinearMap
  have injective : Function.Injective D := h.symm.injective.comp (inj.comp k.injective)
  let V := LinearMap.range D
  let onto : Z ≃ₗ[ℂ] V := LinearEquiv.ofInjective D injective
  have dim : finrank ℂ V = d i := onto.finrank_eq.symm.trans finrank_euclideanSpace_fin
  let basis : OrthonormalBasis (Fin (d i)) ℂ V :=
    (stdOrthonormalBasis ℂ V).reindex (finCongr dim)
  let coords := basis.repr
  let T : Z ≃ₗ[ℂ] Z := onto.trans coords.toLinearEquiv
  let incl : Z →ₗᵢ[ℂ] Y := V.subtypeₗᵢ.comp coords.symm.toLinearIsometry
  let C := conjugateEuclideanMatrices T
  have readIncl (x : Z) : incl x = D (T.symm x) := by
    change (↑(coords.symm x) : Y) = D (onto.symm (coords.symm x))
    have eq := onto.apply_symm_apply (coords.symm x)
    exact (congrArg Subtype.val eq).symm
  have interpret (A : SplitMatrixProduct d) (x : Z) :
      (represent A).toEuclideanLin (D x) = D ((A i).toEuclideanLin x) := by
    change WithLp.toLp 2 (represent A *ᵥ W x.ofLp) =
      WithLp.toLp 2 (W (A i *ᵥ x.ofLp))
    rw [act]
  have read (A : SplitMatrixProduct d) (x : Z) :
      incl ((C (A i)).toEuclideanLin x) = (represent A).toEuclideanLin (incl x) := by
    let M := (A i).toEuclideanLin
    have next : (C (A i)).toEuclideanLin x = T (M (T.symm x)) :=
      conjugateEuclideanMatrices_apply T (A i) x
    calc
      _ = D (T.symm ((C (A i)).toEuclideanLin x)) := readIncl _
      _ = D (M (T.symm x)) := by rw [next, T.symm_apply_apply]
      _ = (represent A).toEuclideanLin (D (T.symm x)) := (interpret A (T.symm x)).symm
      _ = _ := congrArg (represent A).toEuclideanLin (readIncl x).symm
  exact ⟨C, fun A B dag =>
    isometricIntertwiner_adjoint incl (represent A) (represent B) (C (A i)) (C (B i))
      (read A) (read B) dag⟩

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- A faithful adjoint-closed representation admits split
coordinates that carry represented adjoints to conjugate
transpose in each block. -/
theorem adjointClosedMatrixRepresentation_compatibleSplit
    (represent : A →ₐ[ℂ] Matrix H H ℂ) (faithful : Function.Injective represent)
    (closed : ∀ a : A, ∃ b : A, represent b = (represent a)ᴴ) :
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, NeZero (d i)) ∧
      ∃ chart : A ≃ₐ[ℂ] SplitMatrixProduct d,
        ∀ (a b : A), represent b = (represent a)ᴴ → ∀ i, chart b i = (chart a i)ᴴ := by
  obtain ⟨r, d, nonzero, ⟨raw⟩⟩ := adjointClosedMatrixRepresentation_split represent faithful closed
  let ρ := represent.comp raw.symm.toAlgHom
  have charts (i : Fin r) :
      ∃ C : Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ,
        ∀ X Y : SplitMatrixProduct d, ρ Y = (ρ X)ᴴ → C (Y i) = (C (X i))ᴴ := by
    let : NeZero (d i) := nonzero i
    obtain ⟨W, inj, action⟩ := faithfulSplitMatrixRepresentation_exists_blockEmbedding d ρ
      (faithful.comp raw.symm.injective) i 0
    exact blockCoordinates_compatible d ρ i W inj action
  choose localChart compatible using charts
  refine ⟨r, d, nonzero, raw.trans (AlgEquiv.piCongrRight localChart), ?_⟩
  intro a b dag i
  apply compatible i (raw a) (raw b)
  simpa only [ρ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, raw.symm_apply_apply] using dag

end SymPlGH.CopyPartition
