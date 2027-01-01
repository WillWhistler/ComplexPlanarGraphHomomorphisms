module

public import SymPlGH.Problem.Native.NativeNeutralReturnNumbering
public import SymPlGH.Problem.ChargedTrianglePowerSamples
public import SymPlGH.Problem.Marked.MarkedTypedCutRead
public import SymPlGH.Core.Finite.FinitePowerTableCalibration
public import SymPlGH.Core.DiagonalScalarConeConstantModulus

/-!
# Positive native returns with finite raw type

Parallel copies have the same ordered boundary. Finite rays on
that boundary force equal modulus for nonzero entries of the
return. In a nonnegative real table this gives equal entries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeNeutralReturn

open SymPlGH
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

/-- A positive actual boundary value calibrates every nonzero
nonnegative entry of an actual return. Its parallel powers stay
in the original palette at that same boundary. -/
theorem nonnegative_table_eq_zero_or_of_finite_parallelPowers
    (g : NativeNeutralReturn P R side)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => !side)).Finite)
    (D : Matrix (Colours r l side) (Colours r l side) ℝ)
    (represents : ∀ x y, P.field.complexEmbedding (g.table x y) = (D x y : ℂ))
    (nonnegative : ∀ x y, 0 ≤ D x y)
    (x y u v : Colours r l side) (live : 0 < D u v) :
    D x y = 0 ∨ D x y = D u v := by
  let read : ((Fin 2 → Fin l ⊕ Fin r) → P.field.K) →ₗ[P.field.K]
      ((Colours r l side × Colours r l side) → P.field.K) :=
    { toFun := fun f pair => f ![(colour side pair.1).swap,(colour side pair.2).swap]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let powers (n : ℕ) := read (g.parallelPowerSucc n).asOrderedBoundary.tensor
  have finitePowers : (projectiveRay P.field.K '' Set.range powers).Finite :=
    ResidueBoundaryGadget.finite_linearRead_rays
      (fun n => (g.parallelPowerSucc n).asOrderedBoundary) read finite
  let value (pair : Colours r l side × Colours r l side) := g.table pair.1 pair.2
  by_cases zero : D x y = 0
  · exact Or.inl zero
  right
  have nz (a b : Colours r l side) (h : D a b ≠ 0) :
      P.field.complexEmbedding (g.table a b) ≠ 0 := by
    rw [represents]
    exact Complex.ofReal_ne_zero.mpr h
  have torsion := finite_power_tables_nonzero_entry_ratio_has_finite_order
    (Set.range powers) finitePowers value id 1 Nat.one_pos powers
    (fun n => ⟨n,rfl⟩)
    (fun n p => by
      rw [Nat.mul_one]
      change (g.parallelPowerSucc n).asOrderedBoundary.tensor
        ![(colour side p.1).swap,(colour side p.2).swap] = g.table p.1 p.2 ^ (n+1)
      rw [asOrderedBoundary_tensor, table_parallelPowerSucc])
    (a := (x,y)) (b := (u,v))
    ((map_ne_zero P.field.complexEmbedding).mp (nz x y zero))
    ((map_ne_zero P.field.complexEmbedding).mp (nz u v live.ne'))
  have equal := embedded_norm_eq_of_ratio_finiteOrder P.field.complexEmbedding
    (g.table x y) (g.table u v) (nz u v live.ne') (isOfFinOrder_iff_pow_eq_one.mpr torsion)
  simpa only [represents, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (nonnegative x y), abs_of_nonneg live.le] using equal

end SymPlGH.TwoSorted.NativeNeutralReturn
