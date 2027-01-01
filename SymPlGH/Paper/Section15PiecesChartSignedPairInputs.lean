module

public import SymPlGH.Paper.Section15PiecesChartPairSigned
public import SymPlGH.Paper.Section15PiecesChartSignedFibreJ

/-!
# The inputs of the signed reading of a cut piece on the graded product of two summand fibres (Lemma 15.72(ii))

At the family of Lemma 15.67(a) with one numbering adjoined, at a cut `e` with signed coordinates `K`:

* `CutSignedPairInputs`: the core inputs `CutSignedPairCore` (the fibre algebra `F` of `𝔄` at `e`, the two numbered
  summands `p_i`, `p_j` with their maps `P_i`, `P_j`, the identification `Û` from `𝖠₀` to `𝔄 ⊗ 𝔄` with
  `Û^* (P_i ⊗ P_j) Û` the projection of the domain, the summands of the dimension `r`, the leg exchange `Σ` and the
  reading of the product on `Sg = B_j ⊗ B_i^{sop}`), with the unit and the closures read through every chart of `Sg`
  (`SignedTraceReading`) through `J Σ`, `J = W^* (V_i ⊗ V_j)`;
* `CutSignedPairCore.TraceReading`: that reading at the core inputs;
* `cutPieceSignedReading_of_pairInputs`: **the signed reading on the graded product of the two summand fibres**.

Paper: Lemma 15.72(ii); Lemma 15.71 (Step 8).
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "LF" => liftFrame M xfer roots conj keep positive d lxfer hpc R


/-- **The inputs of the signed reading on the graded product of two summand fibres** (Lemma 15.72, Step 8 and (ii)),
in signed coordinates `K` at `e`: the fibre algebra `F` of `𝔄` (`SignedFrobData` on `[𝔄]`), two even central
self-adjoint idempotents `p_i`, `p_j` of `F` read from maps `P_i`, `P_j` of the calculus, a map `Û` of the calculus
from `[𝖠₀]` to `[𝔄, 𝔄]` whose balance fixes `P_i ⊗ P_j` and with `Û^* (P_i ⊗ P_j) Û` read as the projection of the
domain of the chart, all summands of `F` of the dimension `r` and `τ p_i = τ p_j = r`, an even unitary `Σ` from the
coordinates of `Sg = B_j ⊗ B_i^{sop}` to those of `B_i ⊗ B_j^{sop}`, and, on `Sg` through `J Σ` with
`J = W^* (V_i ⊗ V_j)`, the reading of the product of `𝖠₀` (`CutSignedPairCore`), with the unit and the closures read
through every chart of `Sg` with its standard trace. -/
structure CutSignedPairInputs (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (i j : Cs.X centreSortJ) (r : ℕ)
    extends CutSignedPairCore M xfer roots conj keep positive d lxfer hpc hper R K i j r where
  htr : SignedTraceReading M xfer roots conj keep positive d lxfer hpc hper R K x i j
    (gTensorAlg (summandAlg F.fibreAlgebra pj hpj hppj hpsj) (summandAlg F.fibreAlgebra pi hpi hppi hpsi))
    (F.signedImageJ hpi hppi hpsi hpj hppj hpsj Uh * Sw)

/-- **The unit and the closures of the cut piece read through every chart, at the core inputs**: `SignedTraceReading`
on `Sg = B_j ⊗ B_i^{sop}` through `J Σ`. -/
abbrev CutSignedPairCore.TraceReading {K : CutSignedCoords (Kc)} {i j : Cs.X centreSortJ} {r : ℕ}
    (Ic : CutSignedPairCore M xfer roots conj keep positive d lxfer hpc hper R K i j r) (x : Cs.X pieceSort) : Prop :=
  SignedTraceReading M xfer roots conj keep positive d lxfer hpc hper R K x i j
    (gTensorAlg (summandAlg Ic.F.fibreAlgebra Ic.pj Ic.hpj Ic.hppj Ic.hpsj) (summandAlg Ic.F.fibreAlgebra Ic.pi Ic.hpi Ic.hppi Ic.hpsi))
    (Ic.F.signedImageJ Ic.hpi Ic.hppi Ic.hpsi Ic.hpj Ic.hppj Ic.hpsj Ic.Uh * Ic.Sw)

/-- **The signed reading of the algebra of a cut piece on the graded product of the two summand fibres**
(Lemma 15.72(ii)): from `CutSignedPairInputs`, with `Sg = B_j ⊗ B_i^{sop}` (graded-simple of dimension `r²`, the two
summand fibres being graded-simple of dimension `r`) and `J Σ`, `J = W^* (V_i ⊗ V_j)` (an isometry onto the reading of
the projection of the domain, carrying the parity of `Sg` to that of `𝖠₀`). -/
theorem cutPieceSignedReading_of_pairInputs (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort)
    (i j : Cs.X centreSortJ) {r : ℕ} (hr : 0 < r) (I : CutSignedPairInputs M xfer roots conj keep positive d lxfer hpc hper R K x i j r) :
    CutPieceSignedReading M xfer roots conj keep positive d lxfer hpc hper R K x e i j r := by
  obtain ⟨hBi, hNi⟩ := summandAlg_gradedSimple I.F.fibreAlgebra_special hr I.hd I.hpi I.hppi I.hpsi I.hτi
  obtain ⟨hBj, hNj⟩ := summandAlg_gradedSimple I.F.fibreAlgebra_special hr I.hd I.hpj I.hppj I.hpsj I.hτj
  have hJ1 := I.F.signedImageJ_iso I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.Uh I.hPi I.hPj I.hri I.hrj I.hU I.hUH I.hbal
  have hJ2 := I.F.signedImageJ_range I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.Uh I.hPi I.hPj I.hri I.hrj
  have hJ3 := I.F.signedImageJ_parity I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.Uh I.hU
  refine cutPieceSignedReading_of_alg M xfer roots conj keep positive d lxfer hpc hper R K x i j hr
    _ (gTensorAlg_gradedSimple hBj hBi) (by rw [gTensorAlg_N, hNi, hNj, sq])
    (I.F.signedImageJ I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.Uh * I.Sw) ?_ ?_ ?_ I.hmul I.htr
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ I.Sw, hJ1, Matrix.one_mul, I.hSw]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc I.Sw, I.hSwH, Matrix.one_mul, hJ2]
    exact I.hrange
  · rw [← Matrix.mul_assoc, hJ3, Matrix.mul_assoc, I.hSwγ, Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps
