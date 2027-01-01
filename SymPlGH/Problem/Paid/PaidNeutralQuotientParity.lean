module

public import SymPlGH.Problem.Paid.PaidNeutralPumpOddHardness
public import SymPlGH.Problem.Native.NativeSchurPayment
public import SymPlGH.Problem.UniformNeutralQuotient

/-!
# Parity of a paid full-diagonal quotient return

The physical caps of a literal class pullback count one common
fibre at each summed vertex. Dividing by this positive count gives
the corresponding class-level uniformity. The class palette query
then applies the nonnegative planar classification to the quotient.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.PrescribedDomains PlanarHom.HomogeneousSourceOrientation
open scoped BigOperators Classical Matrix

variable {F : ExactFieldPresentation} {l r c d n : ℕ}
variable (D : TwinPhaseCompletionData F l r c d)
variable [Nonempty (crossDomains l r 0)] [Nonempty (crossDomains l r 1)]
variable {tag : Fin 2}
variable {A : Matrix (Fin (l+r)) (Fin (l+r)) F.K}

local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- The three paid physical readouts give uniform positive
readouts on the underlying class matrix. -/
theorem paidNeutralClassReturn_positive_readouts_constant
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (nonhard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (paid : D.PaidNativeSchurBinary tag tag A)
    (projection : Dom tag → Fin n) (onto : Function.Surjective projection)
    (twin : ∀ x y, D.NativeTwins tag x y → projection x = projection y)
    (width : ℕ) (positive : 0 < width)
    (fibres : ∀ a, Nat.card {i : Dom tag // projection i = a} = width)
    (S : Matrix (Fin n) (Fin n) ℝ)
    (read : ∀ i j : Dom tag, F.complexEmbedding (A i.val j.val) =
      (S (projection i) (projection j) : ℂ))
    (nonnegative : ∀ i j, 0 ≤ S i j) :
    (∀ i j, 0 < (∑ x, S i x) → 0 < (∑ x, S j x) → (∑ x, S i x) = ∑ x, S j x) ∧
    (∀ i j, 0 < S i i → 0 < S j j → S i i = S j j) ∧
    (∀ i j, 0 < (S * S) i i → 0 < (S * S) j j → (S * S) i i = (S * S) j j) := by
  let G := S.submatrix projection projection
  have paidRead (x y : Dom tag) :
      F.complexEmbedding (paid.tables paid.selected x.val y.val) = (G x y : ℂ) := by
    rw [paid.selectedTable]
    exact read x y
  have neutral (x x' y y' : Dom tag) (hx : D.NativeTwins tag x x') (hy : D.NativeTwins tag y y') :
      G x y = G x' y' := by
    simp only [G, Matrix.submatrix_apply, twin x x' hx, twin y y' hy]
  obtain ⟨row, diagonal, square⟩ := D.paidNeutralReturn_positive_readouts_constant reduced zeroFree nonhard
    paid.tables (fun i : Fin 0 => Fin.elim0 i) paid.policy emptyPolicies
    paid.original paid.originalTable paid.originalPolicy paid.access paid.selected tag paid.placed
    G paidRead (fun _ _ => nonnegative _ _) neutral
  let repr := Function.surjInv onto
  have reprRead (i : Fin n) : projection (repr i) = i := Function.surjInv_eq onto i
  have widthPos : 0 < (width : ℝ) := by exact_mod_cast positive
  have rowRead (i : Fin n) : (∑ x : Dom tag, G (repr i) x) = (width : ℝ) * ∑ j, S i j := by
    change (∑ x : Dom tag, S (projection (repr i)) (projection x)) = _
    rw [reprRead]
    exact sum_uniformTwinFibres projection width fibres (fun j => S i j)
  have diagRead (i : Fin n) : G (repr i) (repr i) = S i i := by
    simp only [G, Matrix.submatrix_apply, reprRead]
  have squareRead (i : Fin n) : (G * G) (repr i) (repr i) = (width : ℝ) * (S * S) i i := by
    change ((S.submatrix projection projection) * (S.submatrix projection projection)) (repr i) (repr i) = _
    rw [mul_uniformTwinPullback_apply projection width fibres, reprRead]
  constructor
  · intro i j hi hj
    have eq := row (repr i) (repr j)
    rw [rowRead, rowRead] at eq
    exact mul_left_cancel₀ widthPos.ne' (eq (mul_pos widthPos hi) (mul_pos widthPos hj))
  constructor
  · intro i j hi hj
    have eq := diagonal (repr i) (repr j)
    rw [diagRead, diagRead] at eq
    exact eq hi hj
  · intro i j hi hj
    have eq := square (repr i) (repr j)
    rw [squareRead, squareRead] at eq
    exact mul_left_cancel₀ widthPos.ne' (eq (mul_pos widthPos hi) (mul_pos widthPos hj))

end SymPlGH.TwoSorted.TwinPhaseCompletionData
