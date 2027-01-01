module

public import SymPlGH.Paper.Section15PiecesChartSignedReading
public import SymPlGH.Algebra.SuperStar.Rescale

/-!
# The signed reading of a cut piece from a graded-simple algebra on its signed image (Lemma 15.72(ii))

At the family of Lemma 15.67(a) with one numbering adjoined, at a cut `e` with signed coordinates `K`: a graded-simple
finite `*`-superalgebra `A` of dimension `r²` on the signed image `J` of the domain of the chart, whose product and unit
are, up to nonzero factors, the readings of the product and the unit of `𝖠₀` compressed by `J`, gives the signed
reading of the algebra of the cut piece as `End(ℂ^{p|q})`, `p + q = r`: the algebra `A` with its standard trace is
charted as the matrices of `ℂ^{p|q}`, the rescaling being absorbed by the factors of the readings.

* `SignedTraceReading`: the unit and the closures of the cut piece read through every chart of the algebra with its
  standard trace;
* `cutPieceSignedReading_of_alg`: **the signed reading from the algebra on the signed image**.

Paper: Lemma 15.72(ii) (the algebra of a cut piece is `End(S)`, `S = ℂ^{p|q}`, in the signed coordinates at `e`; a
graded-simple algebra of dimension `r²` is a full graded matrix algebra).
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Algebra.SuperStar
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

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

/-- **The unit and the closure of the cut piece read through a chart** (Lemma 15.72(ii), the last clauses of
`CutPieceSignedReading`): for every chart `Φ` of `A` with its standard trace as `End(ℂ^{p|q})`, there is `c ≠ 0` with
the unit of `A` equal to `c J^* ω(u)`, the closure from the right of the chart of a point, when it is `c′ L_e`, with
`c′ = c tr Φ⁻¹(σ a)`, and a closure map `κ` of the lifts read through `J` as `c tr Φ⁻¹`. -/
def SignedTraceReading (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (i j : Cs.X centreSortJ)
    (A : FinSuperStarAlgebra) (J : Matrix (K.S [Z₀]) (Fin A.N) ℂ) : Prop :=
  ∀ (p q : ℕ) (Φ : PQChart A.standardize p q),
    ∃ c : ℂ, c ≠ 0 ∧ A.standardize.u = c • (Jᴴ *ᵥ fun s => ∑ t, K.ω [] [Z₀]
      (wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairUnitCol M xfer roots conj keep positive d hpc)) s t) ∧
    (∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a → ∀ c' : ℂ,
      SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = c' • leftMulR (frobRegAlg R) e →
      c' = c * (Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)).trace) ∧
    (∃ κ : Matrix (liftL M xfer roots conj keep positive d hpc k []) (liftL M xfer roots conj keep positive d hpc k [Z₀]) ℂ,
      wordLeft M xfer roots conj keep positive d lxfer hpc R [] e * κ ∈ (Kc).maps [Z₀] [] ∧
      (∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
        IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a →
        ∀ (n n' : Fin k) (u u' : wordL M xfer roots conj keep positive d hpc []),
          (κ * chartCoeffCol M xfer roots conj keep positive d lxfer hpc R a) (n, u) (n', u') =
            SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
              (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) n n') ∧
      ∀ y : Fin A.N → ℂ, ∑ t, ((K.ω [Z₀] [] (wordLeft M xfer roots conj keep positive d lxfer hpc R [] e * κ) * J) *ᵥ y) t =
        c * (Φ.Φ.symm y).trace)

/-- **The signed reading of the algebra of a cut piece from a graded-simple algebra on its signed image**
(Lemma 15.72(ii)): for a graded-simple `A` of dimension `r² > 0`, an isometry `J` onto the range of the reading of the
projection of the domain `𝖠`, carrying the parity of `A` to that of `𝖠₀`, with the product of `A` read, up to a nonzero
factor, as `J^* ω(μ)(J ⊗ J)`, and the unit and the closures read through every chart of `A` with its standard trace
(`SignedTraceReading`), the algebra of the cut piece is `End(ℂ^{p|q})`, `p + q = r`, in `K`. -/
theorem cutPieceSignedReading_of_alg (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (i j : Cs.X centreSortJ)
    {r : ℕ} (hr : 0 < r) (A : FinSuperStarAlgebra) (hA : A.GradedSimple) (hN : A.N = r ^ 2)
    (J : Matrix (K.S [Z₀]) (Fin A.N) ℂ) (h1 : Jᴴ * J = 1)
    (h2 : J * Jᴴ = K.ω [Z₀] [Z₀] ((chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j).submatrix sZ sZ))
    (h3 : SymPlGH.Paper.Section15Steps.parityOpS (K.par [Z₀]) * J = J * A.γ)
    (hmul : ∃ c : ℂ, c ≠ 0 ∧ ∀ y y' : Fin A.N → ℂ, A.mul y y' = c • (Jᴴ *ᵥ (K.ω [Z₀, Z₀] [Z₀]
      (wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc)) *ᵥ
      fun s => (J *ᵥ y) (K.split [Z₀] [Z₀] s).1 * (J *ᵥ y') (K.split [Z₀] [Z₀] s).2)))
    (hfin : SignedTraceReading M xfer roots conj keep positive d lxfer hpc hper R K x i j A J) :
    CutPieceSignedReading M xfer roots conj keep positive d lxfer hpc hper R K x e i j r := by
  obtain ⟨p, q, hpq, ⟨Φ⟩⟩ := exists_pqChart (FinSuperStarAlgebra.gradedSimple_rescale _ _ hA)
    FinSuperStarAlgebra.standard_standardize hr hN
  have hs : ((A.standardScale : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr FinSuperStarAlgebra.standardScale_ne_zero
  refine ⟨p, q, hpq, A.standardize, Φ, J, h1, h2, h3, ?_, hfin p q Φ⟩
  obtain ⟨c, hc, h⟩ := hmul
  refine ⟨((A.standardScale : ℝ) : ℂ)⁻¹ * c, mul_ne_zero (inv_ne_zero hs) hc, fun y y' => ?_⟩
  rw [FinSuperStarAlgebra.standardize_mul, h y y', smul_smul]

end SymPlGH.Paper.Section15Steps
