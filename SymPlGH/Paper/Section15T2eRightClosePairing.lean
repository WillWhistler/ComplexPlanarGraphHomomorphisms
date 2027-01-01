module

public import SymPlGH.Paper.Section15PiecesChartClosePairing
public import SymPlGH.Paper.Section15Lemma1575PrintedT2eDefs

/-!
# The closure of a string from the right is adjoint to placing an operator before the suffix

Lemma 15.75 (T2e), *the rest of a string*: for `T = T₁ T′`, the operator `X ⊗ 1` on `𝒩 ⊗ T` (`X` on `𝒩 ⊗ T₁`, the
identity on the letters of `T′`; `oneTensorRight`) and the closure of the letters of `T′` from the right
(`closeRightStr`, the partial trace over their coordinates) are adjoint for the trace pairing
(`trace_oneTensorRight_closeRight`); at a chart of the string, the cut and the pieces on the test operator are absorbed
(`chart_string_closeRight_cut_trace`, `chart_close_pairing_right`).
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

/-- The trace pairing of `X ⊗ 1` with an operator on a product is the pairing of `X` with its partial trace. -/
theorem trace_kron_one_adjoint {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (X : Matrix A A ℂ) (Y : Matrix (A × D) (A × D) ℂ) :
    Matrix.trace ((X ⊗ₖ (1 : Matrix D D ℂ))ᴴ * Y) =
      Matrix.trace (Xᴴ * Matrix.of fun a b => ∑ t, Y (a, t) (b, t)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type, apply_ite star, star_zero,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Reindexing one factor of a trace pairing. -/
theorem trace_reindex_adjoint {A B : Type} [Fintype A] [Fintype B]
    (σ : A ≃ B) (X : Matrix B B ℂ) (Y : Matrix A A ℂ) :
    Matrix.trace ((X.submatrix σ σ)ᴴ * Y) = Matrix.trace (Xᴴ * Y.submatrix σ.symm σ.symm) := by
  have ht (T : Matrix A A ℂ) : Matrix.trace T = Matrix.trace (T.submatrix σ.symm σ.symm) :=
    (Equiv.sum_comp σ.symm (fun a => T a a)).symm
  rw [ht, ← Matrix.submatrix_mul_equiv _ _ _ σ.symm _, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_submatrix]
  simp

/-- **The operator `X ⊗ 1` on `𝒩 ⊗ T₁ T′`**: `X` on `𝒩 ⊗ T₁`, the identity on the letters of `T′`. -/
def oneTensorRight {q k : ℕ} {ι : Type} (xs ys : List ι)
    (X : Matrix (Fin k × strType q (doubledWord xs.length)) (Fin k × strType q (doubledWord xs.length)) ℂ) :
    Matrix (Fin k × strType q (doubledWord (xs ++ ys).length)) (Fin k × strType q (doubledWord (xs ++ ys).length)) ℂ :=
  (X ⊗ₖ (1 : Matrix (strType q (doubledWord ys.length)) (strType q (doubledWord ys.length)) ℂ)).submatrix
    (stringSplitRight xs ys) (stringSplitRight xs ys)

/-- **The closure from the right is adjoint to `X ↦ X ⊗ 1`** for the trace pairing. -/
theorem trace_oneTensorRight_closeRight {q k : ℕ} {ι : Type} (xs ys : List ι)
    (X : Matrix (Fin k × strType q (doubledWord xs.length)) (Fin k × strType q (doubledWord xs.length)) ℂ)
    (Y : Matrix (Fin k × strType q (doubledWord (xs ++ ys).length))
      (Fin k × strType q (doubledWord (xs ++ ys).length)) ℂ) :
    Matrix.trace ((oneTensorRight xs ys X)ᴴ * Y) = Matrix.trace (Xᴴ * closeRightStr xs ys Y) := by
  set σ := stringSplitRight (q := q) (k := k) xs ys
  have e1 := trace_reindex_adjoint σ
    (X ⊗ₖ (1 : Matrix (strType q (doubledWord ys.length)) (strType q (doubledWord ys.length)) ℂ)) Y
  unfold oneTensorRight
  rw [e1, trace_kron_one_adjoint]
  rfl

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Hs" => fun (xs : List (Cs.X pieceSort)) => Fin k × strType q (doubledWord xs.length)
local notation "Ot" => oneTensorStr M xfer roots conj keep positive d lxfer hpc R
local notation "Cl" => closeLeftStr M xfer roots conj keep positive d lxfer hpc R
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R
local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
local notation "LL" => liftL M xfer roots conj keep positive d hpc k
local notation "LA" => leftMulR (frobRegAlg R)
local notation "MV" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R
local notation "IdW" => fun n => (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)


private theorem cut_trace_absorb {H : Type} [Fintype H] (E P X Y : Matrix H H ℂ)
    (he : E * E = E) (ha : Eᴴ = E) (hp : P * P = P) (hb : Pᴴ = P) (hc : P * E = E * P) :
    Matrix.trace ((E * P * X * P)ᴴ * (E * P * Y * P)) =
      Matrix.trace (Xᴴ * (E * P * Y * P)) := by
  have hleft : (E * P)ᴴ * (E * P * Y * P) = E * P * Y * P := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.conjTranspose_mul, ha, hb,
      ← Matrix.mul_assoc, Matrix.mul_assoc P E E, he, hc, Matrix.mul_assoc E P P, hp]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc Pᴴ,
    Matrix.mul_assoc Xᴴ, hleft, Matrix.trace_mul_comm Pᴴ, hb, Matrix.mul_assoc Xᴴ,
    Matrix.mul_assoc (E * P * Y), hp]

/-- **Pairing a chart with an operator placed before the suffix absorbs the cut and the pieces.** -/
theorem chart_string_closeRight_cut_trace {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (xs ys : List (Cs.X pieceSort)) (X : Matrix ((Hs) xs) ((Hs) xs) ℂ)
    (v : LL (zw (xs ++ ys).length) → ℂ) :
    Matrix.trace ((((LA e ⊗ₖ (IdW) (xs ++ ys).length) * Ps (xs ++ ys) * oneTensorRight (q := q) xs ys X *
      Ps (xs ++ ys))ᴴ) * Ch e (xs ++ ys) v) =
    Matrix.trace (Xᴴ * closeRightStr (q := q) xs ys (Ch e (xs ++ ys) v)) := by
  rw [← trace_oneTensorRight_closeRight]
  unfold pieceStringChart
  exact cut_trace_absorb _ _ _ _
    (chart_string_cut_idem M xfer roots conj keep positive d lxfer hpc R hc (xs ++ ys))
    (chart_string_cut_herm M xfer roots conj keep positive d lxfer hpc R hc (xs ++ ys))
    (chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R (xs ++ ys))
    (chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R (xs ++ ys))
    (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R (xs ++ ys) e)

/-- **The closure pairing from the right**: if the chart of `u` on `T₁ T′` is the cut of `X ⊗ 1` and `Y` is the
closure of the chart of `v` from the right, then `tr(Ch(u)^* Ch(v)) = tr(X^* Y)`. -/
theorem chart_close_pairing_right {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (xs ys : List (Cs.X pieceSort))
    {u v : LL (zw (xs ++ ys).length) → ℂ} {X Y : Matrix ((Hs) xs) ((Hs) xs) ℂ}
    (hins : Ch e (xs ++ ys) u =
      (LA e ⊗ₖ (IdW) (xs ++ ys).length) * Ps (xs ++ ys) * oneTensorRight (q := q) xs ys X * Ps (xs ++ ys))
    (hclose : Y = closeRightStr (q := q) xs ys (Ch e (xs ++ ys) v)) :
    Matrix.trace ((Ch e (xs ++ ys) u)ᴴ * Ch e (xs ++ ys) v) = Matrix.trace (Xᴴ * Y) := by
  rw [hins, hclose]
  exact chart_string_closeRight_cut_trace M xfer roots conj keep positive d lxfer hpc R hc xs ys X v

end SymPlGH.Paper.Section15Steps
