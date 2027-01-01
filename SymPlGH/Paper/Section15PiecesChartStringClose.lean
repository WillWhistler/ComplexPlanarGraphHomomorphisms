module

public import SymPlGH.Paper.Section15Lemma1575AssemblyDefsE
public import SymPlGH.Paper.Section15PiecesChartStringHerm

/-!
# Lemma 15.75 · Placing an operator after a string and closing the string

The trace pairing moves a change of coordinates to the other argument
by the inverse equivalence. It moves placement after one doubled wire
to closure at that wire. Iteration gives the identity on every string.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

private theorem chart_close_trace_reindex {A B : Type} [Fintype A] [Fintype B]
    (σ : A ≃ B) (X : Matrix B B ℂ) (Y : Matrix A A ℂ) :
    Matrix.trace ((X.submatrix σ σ)ᴴ * Y) = Matrix.trace (Xᴴ * Y.submatrix σ.symm σ.symm) := by
  have ht (T : Matrix A A ℂ) : Matrix.trace T = Matrix.trace (T.submatrix σ.symm σ.symm) :=
    (Equiv.sum_comp σ.symm (fun a => T a a)).symm
  rw [ht, ← Matrix.submatrix_mul_equiv _ _ _ σ.symm _, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_submatrix]
  simp

/-- In split coordinates the adjoint of placing the identity on the first factor is partial trace. -/
theorem chart_trace_ptrLeftOf {S S₁ S₂ : Type} [Fintype S] [Fintype S₁] [DecidableEq S₁] [Fintype S₂]
    (σ : S ≃ S₁ × S₂) (X : Matrix S₂ S₂ ℂ) (Y : Matrix S S ℂ) :
    Matrix.trace ((((1 : Matrix S₁ S₁ ℂ) ⊗ₖ X).submatrix σ σ)ᴴ * Y) =
      Matrix.trace (Xᴴ * ptrLeftOf σ Y) := by
  rw [chart_close_trace_reindex, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have hdiag (a : S₁) (i : S₂) :
      (((1 : Matrix S₁ S₁ ℂ) ⊗ₖ Xᴴ) * Y.submatrix σ.symm σ.symm) (a,i) (a,i) =
        ∑ j, Xᴴ i j * Y (σ.symm (a,j)) (σ.symm (a,i)) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp [Matrix.kroneckerMap_apply]
    · intro b _ hb
      simp [Matrix.kroneckerMap_apply, Ne.symm hb]
    · simp
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, hdiag]
  simp only [Matrix.mul_apply, ptrLeftOf, Matrix.of_apply, Finset.mul_sum]
  exact (actPass_sum3_rot (fun i j a => Xᴴ i j * Y (σ.symm (a,j)) (σ.symm (a,i)))).symm

/-- Carrying the numbering past the first wire and tracing that wire closes the placement of a test matrix. -/
theorem chart_trace_closeLeftBeside {N S T : Type} [Fintype N] [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] (c : Matrix (S × N) (N × S) ℂ)
    (X : Matrix (N × T) (N × T) ℂ) (Y : Matrix ((N × S) × T) ((N × S) × T) ℂ) :
    Matrix.trace (((cᴴ ⊗ₖ (1 : Matrix T T ℂ)) *
      ((1 : Matrix S S ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc S N T) (Equiv.prodAssoc S N T) *
      (c ⊗ₖ (1 : Matrix T T ℂ)))ᴴ * Y) = Matrix.trace (Xᴴ * closeLeftBeside c Y) := by
  let I := (1 : Matrix T T ℂ)
  have h := chart_trace_ptrLeftOf (Equiv.prodAssoc S N T) X ((c ⊗ₖ I) * Y * (cᴴ ⊗ₖ I))
  refine Eq.trans ?_ h
  dsimp only [I]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (cᴴ ⊗ₖ (1 : Matrix T T ℂ))]
  simp only [Matrix.mul_assoc]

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

/-- Closure of a prefix is adjoint to placing a test operator after that prefix. -/
theorem chart_string_close_trace (T' xs : List (Cs.X pieceSort))
    (X : Matrix ((Hs) T') ((Hs) T') ℂ)
    (Y : Matrix ((Hs) (xs ++ T')) ((Hs) (xs ++ T')) ℂ) :
    Matrix.trace ((Ot T' xs X)ᴴ * Y) = Matrix.trace (Xᴴ * Cl T' xs Y) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    let σ := doubledSplit (q := q) (k := k) (xs ++ T').length
    let c := R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
    let X' := Ot T' xs X
    exact (chart_close_trace_reindex σ
      (afterDoubled M xfer roots conj keep positive d lxfer hpc R X') Y).trans
      ((chart_trace_closeLeftBeside c X' (Y.submatrix σ.symm σ.symm)).trans (ih _))

private theorem chart_close_cut_trace {H : Type} [Fintype H] (E P X Y : Matrix H H ℂ)
    (he : E * E = E) (ha : Eᴴ = E) (hp : P * P = P) (hb : Pᴴ = P) (hc : P * E = E * P) :
    Matrix.trace ((E * P * X * P)ᴴ * (E * P * Y * P)) =
      Matrix.trace (Xᴴ * (E * P * Y * P)) := by
  have hleft : (E * P)ᴴ * (E * P * Y * P) = E * P * Y * P := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.conjTranspose_mul, ha, hb,
      ← Matrix.mul_assoc, Matrix.mul_assoc P E E, he, hc, Matrix.mul_assoc E P P, hp]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc Pᴴ,
    Matrix.mul_assoc Xᴴ, hleft, Matrix.trace_mul_comm Pᴴ, hb, Matrix.mul_assoc Xᴴ,
    Matrix.mul_assoc (E * P * Y), hp]

/-- Pairing with a physical chart output absorbs the outside cuts on the test operator. -/
theorem chart_string_close_cut_trace {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (T' xs : List (Cs.X pieceSort)) (X : Matrix ((Hs) T') ((Hs) T') ℂ)
    (v : LL (zw (xs ++ T').length) → ℂ) :
    Matrix.trace ((((leftMulR (frobRegAlg R) e ⊗ₖ
        (1 : Matrix (strType q (doubledWord (xs ++ T').length)) (strType q (doubledWord (xs ++ T').length)) ℂ)) *
      Ps (xs ++ T') * Ot T' xs X * Ps (xs ++ T'))ᴴ) * Ch e (xs ++ T') v) =
    Matrix.trace (Xᴴ * Cl T' xs (Ch e (xs ++ T') v)) := by
  rw [← chart_string_close_trace]
  unfold pieceStringChart
  exact chart_close_cut_trace _ _ _ _
    (chart_string_cut_idem M xfer roots conj keep positive d lxfer hpc R hc (xs ++ T'))
    (chart_string_cut_herm M xfer roots conj keep positive d lxfer hpc R hc (xs ++ T'))
    (chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R (xs ++ T'))
    (chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R (xs ++ T'))
    (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R (xs ++ T') e)

end SymPlGH.Paper.Section15Steps
