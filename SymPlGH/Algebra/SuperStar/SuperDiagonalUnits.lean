module

public import SymPlGH.Algebra.SuperStar.GradedStarMatrixUnits

/-!
# Diagonal units of the graded blocks of a finite `*`-superalgebra

Section 17
(the graded-simple blocks `M(p|t)` and `Q_n`), Section 17.

**Diagonal units** of the graded blocks (`SuperDiagonalUnits`) are, in each block, `B` even orthogonal self-adjoint
idempotents summing to the block unit whose corners are scalar on the even elements. In a chart of a graded-simple
algebra of square dimension the diagonal matrix units have scalar corners (`chartUnit_corner`), and so do their
rescalings and their images in the blocks (`scaledUnit_corner`, `blockUnit_corner`). So when every block has the
dimension `B²`, the diagonal matrix units of block charts are diagonal units (`exists_superDiagonalUnits_matrix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix SymPlGH.Algebra.Super
open scoped BigOperators

variable {A : FinSuperStarAlgebra}

/-- **Diagonal units of the graded blocks**: in each block `B` even, orthogonal, self-adjoint idempotents summing to
the block unit, whose corners are scalar on the even elements. -/
structure SuperDiagonalUnits (A : FinSuperStarAlgebra) (Z : A.EvenBlocks) (B : ℕ) where
  y : Fin Z.r → Fin B → Fin A.N → ℂ
  even : ∀ l p, A.γ *ᵥ y l p = y l p
  mul : ∀ l p l' p', A.mul (y l p) (y l' p') = if l = l' ∧ p = p' then y l p else 0
  star : ∀ l p, A.sstar (y l p) = y l p
  sum : ∀ l, ∑ p, y l p = Z.z l
  corner : ∀ l p x, A.γ *ᵥ x = x → ∃ ν : ℂ, A.mul (A.mul (y l p) x) (y l p) = ν • y l p

section Chart

variable {s : ℕ} {par : Fin s → ZMod 2}

/-- Sandwiching `X` between two copies of the diagonal matrix unit `E p p` gives the entry `X p p`
    times `E p p`. -/
theorem single_mul_mul_single_self (X : Matrix (Fin s) (Fin s) ℂ) (p : Fin s) :
    Matrix.single p p (1 : ℂ) * X * Matrix.single p p 1 = X p p • Matrix.single p p 1 := by
  rw [Matrix.single_mul_mul_single, one_mul, mul_one, Matrix.smul_single, smul_eq_mul, mul_one]

/-- **A diagonal matrix unit of a chart has a scalar corner.** -/
theorem chartUnit_corner (ch : MatrixChart A s par) (p : Fin s) (w : Fin A.N → ℂ) :
    ∃ ν : ℂ, A.mul (A.mul (chartUnit ch p p) w) (chartUnit ch p p) = ν • chartUnit ch p p := by
  have hw : w = ch.c *ᵥ matCoords (Matrix.of fun a b => (ch.cᴴ *ᵥ w) (a, b)) := by
    have e : matCoords (Matrix.of fun a b => (ch.cᴴ *ᵥ w) (a, b)) = ch.cᴴ *ᵥ w := by
      funext ab
      rfl
    rw [e, mulVec_mulVec, ch.coiso, one_mulVec]
  refine ⟨(ch.cᴴ *ᵥ w) (p, p), ?_⟩
  conv_lhs => rw [hw]
  rw [chartUnit, ch.mul, ch.mul, single_mul_mul_single_self]
  have e : matCoords ((Matrix.of fun a b => (ch.cᴴ *ᵥ w) (a, b)) p p • Matrix.single p p (1 : ℂ)) =
      (ch.cᴴ *ᵥ w) (p, p) • matCoords (Matrix.single p p (1 : ℂ)) := by
    funext ab
    rfl
  rw [e, mulVec_smul]

end Chart

section Scaled

variable {C : FinSuperStarAlgebra} {s : ℕ} {par : Fin s → ZMod 2} (c : ℝ) (hc : c ≠ 0)

/-- **A rescaled diagonal chart unit has a scalar corner.** -/
theorem scaledUnit_corner (ch : MatrixChart (C.rescale c hc) s par) (p : Fin s) (w : Fin C.N → ℂ) :
    ∃ ν : ℂ, C.mul (C.mul (scaledUnit c hc ch p p) w) (scaledUnit c hc ch p p) = ν • scaledUnit c hc ch p p := by
  obtain ⟨ν, hν⟩ := chartUnit_corner ch p w
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  let u' : Fin C.N → ℂ := fun i => chartUnit ch p p i
  have i1 : (C.rescale c hc).mul u' w = (c : ℂ)⁻¹ • C.mul u' w := rescale_mul c hc u' w
  have i2 : (C.rescale c hc).mul ((c : ℂ)⁻¹ • C.mul u' w) u' = (c : ℂ)⁻¹ • C.mul ((c : ℂ)⁻¹ • C.mul u' w) u' :=
    rescale_mul c hc _ u'
  have h2 : (c : ℂ)⁻¹ • C.mul ((c : ℂ)⁻¹ • C.mul u' w) u' = ν • u' :=
    i2.symm.trans ((congrArg (fun t => (C.rescale c hc).mul t u') i1).symm.trans hν)
  rw [smul_mul] at h2
  refine ⟨ν * c, ?_⟩
  change C.mul (C.mul ((c : ℂ)⁻¹ • u') w) ((c : ℂ)⁻¹ • u') = (ν * c) • ((c : ℂ)⁻¹ • u')
  rw [smul_mul, mul_smul, smul_mul, smul_smul]
  rw [smul_smul] at h2
  rw [h2, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  field_simp

end Scaled

namespace EvenBlocks

variable (Z : A.EvenBlocks)

/-- **A diagonal matrix unit of a block chart has a scalar corner** in `A`. -/
theorem blockUnit_corner (l : Fin Z.r) {s : ℕ} {par : Fin s → ZMod 2}
    (ch : MatrixChart (Z.blockCorner l).standardize s par) (p : Fin s) (x : Fin A.N → ℂ) :
    ∃ ν : ℂ, A.mul (A.mul (Z.blockUnit l ch p p) x) (Z.blockUnit l ch p p) = ν • Z.blockUnit l ch p p := by
  set a := scaledUnit (Z.blockCorner l).standardScale standardScale_ne_zero ch p p
  have hzV : ∀ v : Fin (Z.k l) → ℂ, A.mul (Z.V l *ᵥ v) (Z.z l) = Z.V l *ᵥ v := fun v => by
    rw [(Z.central l).2 (Z.V l *ᵥ v)]
    exact corner_zV (Z.central l) (Z.idem l) (Z.sa l) (Z.iso l) (Z.range l) v
  have hzx : A.mul (Z.z l) (A.mul (Z.z l) x) = A.mul (Z.z l) x := by rw [← mul_assoc', Z.idem]
  have hproj := corner_proj (Z.central l) (Z.idem l) (Z.sa l) (Z.iso l) (Z.range l) hzx
  obtain ⟨ν, hν⟩ := scaledUnit_corner (Z.blockCorner l).standardScale standardScale_ne_zero ch p
    ((Z.V l)ᴴ *ᵥ A.mul (Z.z l) x)
  refine ⟨ν, ?_⟩
  change A.mul (A.mul (Z.V l *ᵥ a) x) (Z.V l *ᵥ a) = ν • (Z.V l *ᵥ a)
  have e1 : A.mul (Z.V l *ᵥ a) x = A.mul (Z.V l *ᵥ a) (Z.V l *ᵥ ((Z.V l)ᴴ *ᵥ A.mul (Z.z l) x)) := by
    rw [hproj, ← mul_assoc', hzV]
  rw [e1, ← corner_mul (Z.central l) (Z.idem l) (Z.sa l) (Z.iso l) (Z.range l),
    ← corner_mul (Z.central l) (Z.idem l) (Z.sa l) (Z.iso l) (Z.range l), hν, mulVec_smul]

end EvenBlocks

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
