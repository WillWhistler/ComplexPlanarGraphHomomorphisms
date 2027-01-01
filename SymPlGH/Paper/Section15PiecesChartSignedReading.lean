module

public import SymPlGH.Paper.Section15PiecesChartSignedPQ
public import SymPlGH.Paper.Section15PiecesT3_1572GapDefs
public import SymPlGH.Paper.Section15PiecesChartSingleMap
public import SymPlGH.Paper.Section15PiecesChartDomain1572
public import SymPlGH.Paper.Section15PiecesChart1572
public import SymPlGH.Paper.Section15PiecesChartSignedUnit
public import SymPlGH.Paper.Section15PiecesChartProductLift
public import SymPlGH.Paper.Section15PiecesChartUnitLaws

/-!
# The signed reading at a cut of the algebra of a cut piece (Lemma 15.72(ii))

At the family of Lemma 15.67(a) with one numbering `𝒩` adjoined, at a cut `e` with signed coordinates `K` of the
calculus of the lifts (`cutLiftCalc R e`, Theorem 13.32), for a piece `G` and numbered summands `i`, `j`:

* `signedCol K a`: **the signed reading of a coefficient** `a` of `𝒩 ⊗ 𝖠₀^♮`: the matrix in `K` of its column
  `n ↦ n a`, a map from `𝒩` into the lift of `𝖠₀`, read on the one-point space of the unit;
* `IsCalcPoint e a`: the column of `a` is a map of the calculus at `e` (a map of the lifts from the unit, cut by `e`);
* `zeroPairMulWord`, `zeroPairUnitCol`: the product and the unit of `𝖠₀` on the words;
* `CutPieceSignedReading K x e i j r`: **the algebra of the cut piece in the signed coordinates at `e` is
  `End(ℂ^{p|q})`, `p + q = r`**: the signed image `J` of the domain `𝖠` (an isometry onto the range of the reading of
  its projection), the parity of `𝖠` read there, and a chart `Φ` of the algebra `Sg` on the signed image as the
  matrices of `ℂ^{p|q}`, whose product and unit are, up to nonzero factors, the readings of the product and the unit
  of `𝖠₀` compressed to the signed image; with `c` the constant of the unit, `Ξ = c Φ⁻¹ J^*` is the unital
  isomorphism with the matrices; the closure from the right of the chart of a point (a map of the lifts from the
  unit), when it is a multiple of `L_e`, is the trace of its matrix under `Ξ`; and the closure, a map `κ` of the lifts
  from `𝖠₀` to the unit agreeing with the closure on the points, is read through `J` as the trace under `Ξ`.

Paper: Lemma 15.72(ii) (the algebra of a cut piece is `End(S)` in the signed coordinates at `e`; the closures are
traces); Lemma 15.71 (Step 8, the calculation of the summands); Theorem 13.32.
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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) {e : Fin k → ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e

set_option quotPrecheck false in
set_option hygiene false in
local notation "sZ" => chartSingleLift M xfer roots conj keep positive d hpc k (Z₀)

/-- **The product of `𝖠₀ = 𝔄 ⊗ 𝔄` on the words** `[𝖠₀, 𝖠₀] → [𝖠₀]`: the bundled product `m^♮ U^*` of the
unscaled product of the pairs of loops. -/
def zeroPairMulWord : Matrix (wordL M xfer roots conj keep positive d hpc [Z₀])
    (wordL M xfer roots conj keep positive d hpc [Z₀, Z₀]) ℂ :=
  prodWord M xfer roots conj keep positive d hpc (Z₀)
    (chartProductLift_exists M xfer roots conj keep positive d hpc).choose
    (chartProductLift_exists M xfer roots conj keep positive d hpc).choose_spec.choose

/-- **The unit of `𝖠₀` on the words** `[] → [𝖠₀]`: the column of the lifted unscaled unit of the pairs of loops. -/
def zeroPairUnitCol : Matrix (wordL M xfer roots conj keep positive d hpc [Z₀])
    (wordL M xfer roots conj keep positive d hpc []) ℂ :=
  singleCol M xfer roots conj keep positive d hpc (Z₀)
    (bundleUnitVecL M xfer roots conj keep positive d hpc (Z₀)
      (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose)

/-- **The column of a coefficient** `a` of `𝒩 ⊗ 𝖠₀^♮`: the map `n ↦ n a` from `𝒩` into the lift of the one-letter
word of `𝖠₀`. -/
def chartCoeffCol (a : Fin k × (Z₀).L → ℂ) :=
  vecCol M xfer roots conj keep positive d lxfer hpc R [Z₀] fun p => a (sZ p)

/-- **A point of the calculus at the cut**: the column of the coefficient is a map of the calculus of the lifts at
`e`, from the unit into the lift of `𝖠₀`. -/
def IsCalcPoint (e : Fin k → ℂ) (a : Fin k × (Z₀).L → ℂ) : Prop :=
  chartCoeffCol M xfer roots conj keep positive d lxfer hpc R a ∈ (Kc).maps [] [Z₀]

/-- **The signed reading of a coefficient** at the cut: the matrix, in the signed coordinates `K`, of its column,
read on the one-point space of the unit. -/
def signedCol (K : CutSignedCoords (Kc)) (a : Fin k × (Z₀).L → ℂ) : K.S [Z₀] → ℂ :=
  fun s => ∑ t, K.ω [] [Z₀] (chartCoeffCol M xfer roots conj keep positive d lxfer hpc R a) s t

/-- **Lemma 15.72(ii), the signed reading at `e`**: the algebra of the cut piece `eG` is `End(ℂ^{p|q})` with
`p + q = r` in the signed coordinates `K` at `e`. There are an isometry `J` onto the range of the reading of the
projection of the domain `𝖠` (the signed image of `𝖠`), carrying the parity of `𝖠` to the parity `Sg.γ` of an
algebra `Sg` on the signed image, and a chart `Φ` of `Sg` as the matrices of `ℂ^{p|q}`, such that: the product
of `Sg` is, up to a nonzero factor, the reading `J^* ω(μ)(J ⊗ J)` of the product of `𝖠₀` at `e`; the unit of `Sg`
is `c J^* ω(u)` for a nonzero constant `c`, so that `Ξ = c Φ⁻¹ J^*` is the unital isomorphism of the signed image
with `End(ℂ^{p|q})`, isometric for the inner product in which `u^* u = resdim e`; and, with `σ a = J^* ω(a)` the
signed reading of a coefficient, the closure from the right of the chart of a point, when it is a multiple
`c' L_e`, has `c' = tr Ξ(ω a) = c tr Φ⁻¹(σ a)`; and the closure by the cups of the piece is a map `κ` of the lifts
from `𝖠₀` to the unit, cut by `e` a map of the calculus, equal on the points to the closure of their charts, whose
reading through `J` is the trace: `ω(L_e κ) J y = c tr Φ⁻¹(y) = tr Ξ(J y)`, an identity of linear forms on
`End(ℂ^{p|q})`. -/
def CutPieceSignedReading (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (e : Fin k → ℂ)
    (i j : Cs.X centreSortJ) (r : ℕ) : Prop :=
  ∃ p q : ℕ, p + q = r ∧ ∃ (Sg : FinSuperStarAlgebra) (Φ : PQChart Sg p q) (J : Matrix (K.S [Z₀]) (Fin Sg.N) ℂ),
    Jᴴ * J = 1 ∧
    J * Jᴴ = K.ω [Z₀] [Z₀] ((chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j).submatrix sZ sZ) ∧
    SymPlGH.Paper.Section15Steps.parityOpS (K.par [Z₀]) * J = J * Sg.γ ∧
    (∃ c : ℂ, c ≠ 0 ∧ ∀ y y' : Fin Sg.N → ℂ, Sg.mul y y' = c • (Jᴴ *ᵥ (K.ω [Z₀, Z₀] [Z₀]
      (wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc)) *ᵥ
      fun s => (J *ᵥ y) (K.split [Z₀] [Z₀] s).1 * (J *ᵥ y') (K.split [Z₀] [Z₀] s).2))) ∧
    (∃ c : ℂ, c ≠ 0 ∧ Sg.u = c • (Jᴴ *ᵥ fun s => ∑ t, K.ω [] [Z₀]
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
      ∀ y : Fin Sg.N → ℂ, ∑ t, ((K.ω [Z₀] [] (wordLeft M xfer roots conj keep positive d lxfer hpc R [] e * κ) * J) *ᵥ y) t =
        c * (Φ.Φ.symm y).trace))

end SymPlGH.Paper.Section15Steps
