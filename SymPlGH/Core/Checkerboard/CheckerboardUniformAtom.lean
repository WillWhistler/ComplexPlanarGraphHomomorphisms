module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCodeSpatial
public import SymPlGH.Core.KrausChannelFixedPoints

/-!
# The atom fixing the uniform anchor

The rank-one anchor commutes with every projection in the
initial atom channel. Orthogonality and the identity resolution
give a unique atom acting as the identity on its vector.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix ChannelProjection
open scoped Matrix Classical

variable {C G : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  [Fintype G] [DecidableEq G]

/-- The uniform vector occupies one atom of an orthogonal
expectation with the uniform rank-one anchor. -/
theorem exists_checkerboardUniformAtom (P : G → Matrix C C ℂ)
    (selfAdjoint : ∀ g, (P g).IsHermitian)
    (orthogonal : ∀ g h, P g * P h = if g = h then P g else 0)
    (total : ∑ g, P g = 1)
    (fixed : normalizedGramChannel (checkerboardCodeAtomFactor P) 1 *ᵥ
      (1 : C × C → ℂ) = 1) :
    ∃ g₀, ∀ g, P g *ᵥ (1 : C → ℂ) = if g = g₀ then 1 else 0 := by
  let eta : C → ℂ := 1
  let R := Matrix.vecMulVec eta (star eta)
  let U := checkerboardCodeAtomFactor P
  have idem (g : G) : P g * P g = P g := (orthogonal g g).trans (ite_eq_left rfl)
  have herm (g : G) : (P g)ᴴ = P g := selfAdjoint g
  have covariance : ∑ g, adjacentKraus U g * (adjacentKraus U g)ᴴ =
      ((1 : ℕ) : ℂ) • (1 : Matrix C C ℂ) := by
    change (∑ g, P g * (P g)ᴴ) = _
    simp only [herm, idem, total, Nat.cast_one, one_smul]
  have traceCovariance : ∑ g, (adjacentKraus U g)ᴴ * adjacentKraus U g =
      ((1 : ℕ) : ℂ) • (1 : Matrix C C ℂ) := by
    change (∑ g, (P g)ᴴ * P g) = _
    simp only [herm, idem, total, Nat.cast_one, one_smul]
  have anchor : entries R = 1 := by
    funext ⟨a,b⟩
    simp [entries, R, eta]
  have anchorFixed : normalizedGramChannel U 1 *ᵥ entries R = entries R := by
    rwa [anchor]
  have commutes : ∀ g, Commute R (adjacentKraus U g) ∧ Commute R (adjacentKraus U g)ᴴ :=
    (normalizedGramChannel_fixed_iff_commutes_of_identities U Nat.one_pos
      (normalizedGramChannel_identity U Nat.one_pos covariance)
      (normalizedGramChannel_adjoint_identity U Nat.one_pos traceCovariance) R).mp anchorFixed
  let k : C := Classical.choice ‹Nonempty C›
  let amplitude (g : G) := (P g *ᵥ eta) k
  have line (g : G) : P g *ᵥ eta = amplitude g • eta := by
    have relation := ((commutes g).1.eq).symm
    change P g * Matrix.vecMulVec eta (star eta) = Matrix.vecMulVec eta (star eta) * P g at relation
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul] at relation
    have entry (a : C) : (P g *ᵥ eta) a = ((star eta) ᵥ* P g) k := by
      have read := congrArg (fun A : Matrix C C ℂ => A a k) relation
      simpa only [Matrix.vecMulVec_apply, Pi.star_apply, eta, Pi.one_apply, star_one, mul_one, one_mul]
        using read
    funext a
    change (P g *ᵥ eta) a = amplitude g * eta a
    rw [show eta a = 1 from rfl, mul_one]
    exact (entry a).trans (entry k).symm
  have someAtom : ∃ g, amplitude g ≠ 0 := by
    by_contra! allZero
    have sum := congrArg (fun A : Matrix C C ℂ => A *ᵥ eta) total
    rw [Matrix.sum_mulVec, Matrix.one_mulVec] at sum
    simp only [line, allZero, zero_smul, Finset.sum_const_zero] at sum
    exact zero_ne_one (congrFun sum k)
  obtain ⟨g₀, nonzero⟩ := someAtom
  have square : amplitude g₀ * amplitude g₀ = amplitude g₀ := by
    have equation : P g₀ *ᵥ (P g₀ *ᵥ eta) = P g₀ *ᵥ eta := by
      rw [Matrix.mulVec_mulVec, idem]
    calc
      _ = (P g₀ *ᵥ (P g₀ *ᵥ eta)) k := by
        rw [line g₀, Matrix.mulVec_smul]
        rfl
      _ = _ := congrFun equation k
  have one : amplitude g₀ = 1 := mul_left_cancel₀ nonzero (square.trans (mul_one _).symm)
  have unit : P g₀ *ᵥ eta = eta := by rw [line g₀, one, one_smul]
  refine ⟨g₀, fun g => ?_⟩
  by_cases equal : g = g₀
  · subst g
    exact unit.trans (ite_eq_left rfl).symm
  · rw [ite_eq_right equal]
    have zero := congrArg (fun A : Matrix C C ℂ => A *ᵥ eta)
      ((orthogonal g g₀).trans (ite_eq_right equal))
    rw [← Matrix.mulVec_mulVec, unit, Matrix.zero_mulVec] at zero
    exact zero

end SymPlGH.CopyPartition
