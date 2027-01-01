module

public import SymPlGH.Core.LaurentProjectionSample
public import SymPlGH.Problem.Actual.ActualCrossLaurentAnchor

/-!
# An exact dressed sample activating specified Laurent axes

The finite parameter test is applied in the algebraic closure.
The numbering of the physical shores identifies its projected
entry with the corresponding actual cross projection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
variable {T I : Type} [Fintype T] [Fintype I]
local notation "Dom" => crossDomains l r

omit [Fintype I] in
/-- The dressed cross table at a Laurent sample is a finite Laurent row table. -/
theorem numberedDressedExact_laurent
    (exponent : Fin l → Fin r → T → ℤ) (z : T → Qbarˣ) :
    let e := leftDomainEquiv l r
    let f := rightDomainEquiv l r
    (D.dressedCrossTable (laurentDresser exponent z)).submatrix e f =
      Matrix.of (finiteLaurentRowTable ((D.dressedCrossTable 1).submatrix e f)
        exponent (fun t => (z t : Qbar))) := by
  dsimp only
  ext i j
  let e := leftDomainEquiv l r
  let f := rightDomainEquiv l r
  change F.intoQbar (D.nativeTable (e i).val (f j).val) *
    (laurentDresser exponent z (e i,f j) : Qbar) =
    (F.intoQbar (D.nativeTable (e i).val (f j).val) * (1 : Qbar)) *
      ∏ t, (z t : Qbar) ^ exponent i j t
  rw [mul_one, laurentDresser]
  simp only [e,f,Equiv.symm_apply_apply]
  have product : ((∏ t, z t ^ exponent i j t : Qbarˣ) : Qbar) =
      ∏ t, ((z t ^ exponent i j t : Qbarˣ) : Qbar) :=
    map_prod (Units.coeHom Qbar) _ _
  simp only [product,Units.val_zpow_eq_zpow_val]

set_option backward.isDefEq.respectTransparency false in
/-- Simultaneously avoid one for the specified nonconstant axes,
while keeping one projected physical entry nonzero. -/
theorem exists_dressedLiveProjection_activeLaurentSample
    (P : Matrix (Dom 0) (Dom 0) Qbar) (exponent : Fin l → Fin r → T → ℤ)
    (x : Dom 0) (y : Dom 1) (reference : (P * D.dressedCrossTable 1) x y ≠ 0)
    (coef : I → Qbar) (character : I → T → ℤ) (nonconstant : ∀ v, character v ≠ 0) :
    ∃ z : T → Qbarˣ, (P * D.dressedCrossTable (laurentDresser exponent z)) x y ≠ 0 ∧
      ∀ v, coef v * (∏ t, (z t : Qbar) ^ character v t) ≠ 1 := by
  let e := leftDomainEquiv l r
  let f := rightDomainEquiv l r
  obtain ⟨i,rfl⟩ := e.surjective x
  obtain ⟨j,rfl⟩ := f.surjective y
  let B := (D.dressedCrossTable 1).submatrix e f
  let top := P.submatrix e e
  have base : (top * B) i j ≠ 0 := by
    unfold top B
    rw [Matrix.submatrix_mul_equiv]
    exact reference
  obtain ⟨z,live,selected,avoid⟩ := exists_liveProjection_activeLaurentSample B top exponent
    i j base coef character nonconstant
  let point (t : T) : Qbarˣ := Units.mk0 (z t) (live t)
  have read : (D.dressedCrossTable (laurentDresser exponent point)).submatrix e f =
      Matrix.of (finiteLaurentRowTable B exponent z) :=
    D.numberedDressedExact_laurent exponent point
  rw [← read,show top = P.submatrix e e from rfl,Matrix.submatrix_mul_equiv] at selected
  exact ⟨point,selected,avoid⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData
