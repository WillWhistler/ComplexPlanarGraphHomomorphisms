module

public import SymPlGH.Paper.Section15PiecesPartialTraces1572
public import SymPlGH.Paper.Section15PiecesPassages1572

/-!
# Blocks of a piece projection after passage through the doubled wire

After conjugation by the passage, each block of the piece commutes with
every right multiplication. Its value at the unit gives the coefficients
of its expansion in left multiplications by the coordinate vectors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

private theorem chartTurn_comm {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (c : Matrix Y X ℂ) (G : Matrix X X ℂ) (R : Matrix Y Y ℂ) (hc : c * cᴴ = 1)
    (hg : G * (cᴴ * R * c) = (cᴴ * R * c) * G) :
    c * G * cᴴ * R = R * (c * G * cᴴ) := by
  have h := congrArg (fun T => c * T * cᴴ) hg
  simp only [Matrix.mul_assoc] at h ⊢
  rw [hc, Matrix.mul_one, ← Matrix.mul_assoc c cᴴ, hc, Matrix.one_mul] at h
  exact h

/-- A matrix commuting with right multiplication on the second factor expands in left multiplications. -/
theorem chart_turn_blocks_of_comm {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    (A : RegAlgebra Λ ℂ) (K : Matrix (Y × Λ) (Y × Λ) ℂ)
    (hK : ∀ z, K * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A z) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A z) * K) :
    ∃ B : Λ → Matrix Y Y ℂ, K = ∑ i, B i ⊗ₖ leftMulR A (Pi.single i 1) := by
  let T (u v : Y) : Matrix Λ Λ ℂ := Matrix.of fun a b => K (u, a) (v, b)
  have hT (u v : Y) (z : Λ → ℂ) : T u v * rightMulR A z = rightMulR A z * T u v := by
    ext a b
    have h := congrFun (congrFun (hK z) (u, a)) (v, b)
    simpa only [T, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero] using h
  refine ⟨fun i => Matrix.of fun u v => (T u v *ᵥ A.unit) i, ?_⟩
  ext ⟨u, a⟩ ⟨v, b⟩
  refine (congrFun (congrFun (eq_leftMulR_of_comm_rightMulR (hT u v)) a) b).trans ?_
  simp only [leftMulR, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
  {k : ℕ} (R : Cs.FrameResolution k)

local notation "DW" => strType q [false, true]
set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

/-- The turned projection of a piece is a sum of doubled-wire blocks tensored with left multiplications. -/
theorem chart_turn_blocks (x : Cs.X pieceSort) :
    ∃ B : Fin k → Matrix DW DW ℂ,
      cP * pieceProj M xfer roots conj keep positive d lxfer hpc R x * (cP)ᴴ =
        ∑ i, B i ⊗ₖ leftMulR (frobRegAlg R) (Pi.single i 1) := by
  refine chart_turn_blocks_of_comm (frobRegAlg R) _ fun z => ?_
  apply chartTurn_comm _ _ _ (R.carrierPass_unitary _).2
  rw [← numRight_eq_doubledPassConj]
  exact pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x z

end SymPlGH.Paper.Section15Steps

