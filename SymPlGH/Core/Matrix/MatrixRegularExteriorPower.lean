module

public import SymPlGH.Core.Matrix.MatrixRegularLinearRepresentation
public import SymPlGH.Core.ExteriorPowerGroupRepresentation
public import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Exterior powers preserve regular matrix coefficients

The determinant formula for exterior-power basis coefficients gives a
finite polynomial expression in the original regular coefficients.
-/

@[expose] public section

namespace SymPlGH

variable {K X V : Type*} [Field K] [Infinite K]
  [Fintype X] [DecidableEq X]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [Infinite K] in
/-- Pointwise determinants of matrices of regular functions are
regular functions. -/
theorem matrixDetLocalizedRepresentable_det
    {G : Subgroup (Matrix X X K)ˣ}
    {I : Type*} [Fintype I] [DecidableEq I]
    (matrix : Matrix I I (G → K))
    (hentry : ∀ i j, MatrixDetLocalizedRepresentable G (matrix i j)) :
    MatrixDetLocalizedRepresentable G
      (fun g => (matrix.map (fun f => f g)).det) := by
  let regular := matrixDetLocalizedRegularAlgebra G
  let lifted : Matrix I I regular :=
    fun i j => ⟨matrix i j, hentry i j⟩
  have hdet : (lifted.det : regular).1 ∈ regular :=
    (lifted.det : regular).2
  have heq : (fun g : G => (matrix.map (fun f => f g)).det) =
      (lifted.det : regular).1 := by
    funext g
    let eval : regular →+* K :=
      (Pi.evalRingHom (fun _ : G => K) g).comp
        (Subalgebra.val regular).toRingHom
    have hmatrix : eval.mapMatrix lifted =
        matrix.map (fun f => f g) := by
      ext i j
      rfl
    have hmap := eval.map_det lifted
    rw [hmatrix] at hmap
    exact hmap.symm
  change (fun g : G => (matrix.map (fun f => f g)).det) ∈ regular
  rw [heq]
  exact hdet

omit [Infinite K] in
/-- A matrix coefficient between an exterior-power basis vector
and dual basis covector is a determinant of original coefficients. -/
theorem MatrixRegularLinearRepresentation.exteriorPower_basisCoefficient
    {G : Subgroup (Matrix X X K)ˣ}
    {representation : G →* (V ≃ₗ[K] V)}
    (hregular : MatrixRegularLinearRepresentation G representation)
    (degree : ℕ)
    (source target : Set.powersetCard
      (Fin (Module.finrank K V)) degree) :
    MatrixDetLocalizedRepresentable G
      (fun g =>
        ((Module.finBasis K V).exteriorPower degree).dualBasis target
          (exteriorPowerGroupRepresentation degree representation g
            ((Module.finBasis K V).exteriorPower degree source))) := by
  let basis := Module.finBasis K V
  let matrix : Matrix (Fin degree) (Fin degree) (G → K) :=
    fun i j g =>
      basis.coord (Set.powersetCard.ofFinEmbEquiv.symm target j)
        (representation g
          (basis (Set.powersetCard.ofFinEmbEquiv.symm source i)))
  have hdet : MatrixDetLocalizedRepresentable G
      (fun g => (matrix.map (fun f => f g)).det) :=
    matrixDetLocalizedRepresentable_det matrix (by
      intro i j
      exact hregular
        (basis (Set.powersetCard.ofFinEmbEquiv.symm source i))
        (basis.coord (Set.powersetCard.ofFinEmbEquiv.symm target j)))
  convert hdet using 1
  funext g
  rw [Module.Basis.dualBasis_apply]
  rw [exteriorPower.basis_repr_apply]
  rw [exteriorPower.basis_apply]
  rw [exteriorPower.ιMulti_family]
  change exteriorPower.ιMultiDual K degree (Module.finBasis K V) target
    (exteriorPowerLinearEquiv degree (representation g)
      (exteriorPower.ιMulti K degree
        ((Module.finBasis K V) ∘
          (Set.powersetCard.ofFinEmbEquiv.symm source)))) = _
  rw [exteriorPowerLinearEquiv_apply_ιMulti]
  rw [exteriorPower.ιMultiDual_apply_ιMulti]
  rfl

omit [Infinite K] in
/-- All coefficients of an exterior power remain regular over the
original field. -/
theorem MatrixRegularLinearRepresentation.exteriorPower
    {G : Subgroup (Matrix X X K)ˣ}
    {representation : G →* (V ≃ₗ[K] V)}
    (hregular : MatrixRegularLinearRepresentation G representation)
    (degree : ℕ) :
    MatrixRegularLinearRepresentation G
      (exteriorPowerGroupRepresentation degree representation) := by
  let exteriorBasis := (Module.finBasis K V).exteriorPower degree
  intro vector functional
  have hvector : vector ∈ Submodule.span K (Set.range exteriorBasis) := by
    rw [exteriorBasis.span_eq]
    trivial
  induction hvector using Submodule.span_induction with
  | mem basisVector hbasisVector =>
      obtain ⟨source, rfl⟩ := hbasisVector
      have hfunctional : functional ∈
          Submodule.span K (Set.range exteriorBasis.dualBasis) := by
        rw [exteriorBasis.dualBasis.span_eq]
        trivial
      induction hfunctional using Submodule.span_induction with
      | mem basisFunctional hbasisFunctional =>
          obtain ⟨target, rfl⟩ := hbasisFunctional
          exact hregular.exteriorPower_basisCoefficient degree source target
      | zero =>
          convert MatrixDetLocalizedRepresentable.constant G 0 using 1
      | add first second hfirst hsecond ihfirst ihsecond =>
          convert ihfirst.add G ihsecond using 1
      | smul scalar f hf ihf =>
          have hsmul := (matrixDetLocalizedRegularAlgebra G).toSubmodule.smul_mem
            scalar ihf
          change (scalar • (fun g : G => f
            (exteriorPowerGroupRepresentation degree representation g
              (exteriorBasis source)))) ∈
              matrixDetLocalizedRegularAlgebra G at hsmul
          change (fun g : G => (scalar • f)
            (exteriorPowerGroupRepresentation degree representation g
              (exteriorBasis source))) ∈
              matrixDetLocalizedRegularAlgebra G
          convert hsmul using 1
  | zero =>
      convert MatrixDetLocalizedRepresentable.constant G 0 using 1
      funext g
      simp
  | add first second hfirst hsecond ihfirst ihsecond =>
      convert ihfirst.add G ihsecond using 1
      funext g
      simp
  | smul scalar v hv ihv =>
      have hsmul := (matrixDetLocalizedRegularAlgebra G).toSubmodule.smul_mem
        scalar ihv
      change (scalar • (fun g : G => functional
        (exteriorPowerGroupRepresentation degree representation g v))) ∈
          matrixDetLocalizedRegularAlgebra G at hsmul
      change (fun g : G => functional
        (exteriorPowerGroupRepresentation degree representation g
          (scalar • v))) ∈ matrixDetLocalizedRegularAlgebra G
      convert hsmul using 1
      funext g
      simp

end SymPlGH
