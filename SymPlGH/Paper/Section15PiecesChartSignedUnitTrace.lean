module

public import SymPlGH.Paper.Section15PiecesChartSignedReading

/-!
# The adjoint of the unit is the trace

In a chart of an algebra as `End(ℂ^{p|q})`, the inner product with the unit is the trace of the matrix:
`⟨u, y⟩ = tr Φ⁻¹(y)`. In the signed reading of Lemma 15.72(ii) the unit is, up to a nonzero factor, the reading of the
unit of `𝖠₀` compressed to the signed image; so the adjoint of the reading of the unit, paired with a vector `J y` of
the signed image, is the trace of the matrix of `y`, up to the conjugate of that factor.

* `PQChart.star_unit_dotProduct`: **`⟨u, y⟩ = tr Φ⁻¹(y)`**;
* `cutPieceSignedReading_unit_trace`: **the adjoint of the unit of `𝖠` is the trace of `End(S)`**, in the signed
  coordinates at `e`.

Paper: Lemma 15.72(ii); Lemma 15.75 (T2e), the base case of a letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Algebra.SuperStar


/-- **The inner product with the unit is the trace of the matrix**: `⟨u, y⟩ = tr Φ⁻¹(y)`. -/
theorem PQChart.star_unit_dotProduct {A : FinSuperStarAlgebra} {p q : ℕ} (Φ : PQChart A p q) (y : Fin A.N → ℂ) :
    star A.u ⬝ᵥ y = (Φ.Φ.symm y).trace := by
  have h := Φ.inner_eq 1 (Φ.Φ.symm y)
  rw [Φ.one, LinearEquiv.apply_symm_apply, Matrix.conjTranspose_one, Matrix.one_mul] at h
  exact h

/-- The pairing with a vector of the signed image through `J`. -/
theorem star_conjTranspose_mulVec_dotProduct {m n : Type} [Fintype m] [Fintype n] (J : Matrix m n ℂ) (v : m → ℂ)
    (y : n → ℂ) : star (Jᴴ *ᵥ v) ⬝ᵥ y = star v ⬝ᵥ (J *ᵥ y) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

section Reading

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Algebra.SuperStar
open scoped Matrix Kronecker ComplexOrder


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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) {e : Fin k → ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e

set_option quotPrecheck false in
set_option hygiene false in
local notation "sZ" => chartSingleLift M xfer roots conj keep positive d hpc k (Z₀)

/-- **The adjoint of the unit of `𝖠` is the trace of `End(S)`** in the signed coordinates at `e` (Lemma 15.72(ii);
the base case of a letter in Lemma 15.75 (T2e)): for the signed reading of the algebra of a cut piece, the adjoint of
the reading `ω(u)` of the unit of `𝖠₀`, paired with a vector `J y` of the signed image, is the trace of the matrix of
`y`, up to the conjugate of the nonzero factor of the unit. -/
theorem cutPieceSignedReading_unit_trace {K : CutSignedCoords (Kc)} {x : Cs.X pieceSort} {i j : Cs.X centreSortJ}
    {r : ℕ} (h : CutPieceSignedReading M xfer roots conj keep positive d lxfer hpc hper R K x e i j r) :
    ∃ p q : ℕ, p + q = r ∧ ∃ (Sg : FinSuperStarAlgebra) (Φ : PQChart Sg p q) (J : Matrix (K.S [Z₀]) (Fin Sg.N) ℂ),
      Jᴴ * J = 1 ∧
      J * Jᴴ = K.ω [Z₀] [Z₀] ((chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j).submatrix sZ sZ) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ y : Fin Sg.N → ℂ,
        star c * (star (fun s => ∑ t, K.ω [] [Z₀]
          (wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
            ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairUnitCol M xfer roots conj keep positive d hpc)) s t) ⬝ᵥ
          (J *ᵥ y)) = (Φ.Φ.symm y).trace := by
  obtain ⟨p, q, hpq, Sg, Φ, J, h1, h2, -, -, c, hc, hu, -⟩ := h
  refine ⟨p, q, hpq, Sg, Φ, J, h1, h2, c, hc, fun y => ?_⟩
  have hU := Φ.star_unit_dotProduct y
  rw [hu, star_smul, smul_dotProduct, star_conjTranspose_mulVec_dotProduct, smul_eq_mul] at hU
  exact hU

end Reading

end SymPlGH.Paper.Section15Steps
