module

public import SymPlGH.Paper.Section15Lemma1575AssemblyChain
public import SymPlGH.Paper.Section15Lemma1575AssemblyDefsE
public import SymPlGH.Paper.Section15Lemma1575ReadingSetting
public import SymPlGH.Paper.Section15PiecesT2_1572DualLetter
public import SymPlGH.Paper.Section15PiecesChartDualT2e
public import SymPlGH.Paper.Section15Lemma1575DualRunsSetting

/-!
# Lemma 15.75 (T2) at the family of Lemma 15.67(a): the clauses stated by name

* `t2b_of_setting`: the clause (T2b) in the setting of (T2), from the reading of the calculi and the transport letter by
  letter;
* `transportReading_of_setting`: the inverse of the transport is a reading of the calculi ((T2e));
* `t2eCoords_of_setting`: (T2e) in the signed coordinates.

Paper: Lemma 15.75 (T2).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps.Lemma1575Stubs

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Paper.Section15Steps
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
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **(T2b)** in the setting of (T2). -/
theorem t2b_of_setting (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f) :
    T2b M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f := by
  obtain ⟨τ, hτ, -⟩ := transportReading_of_setting_proof M xfer roots conj keep positive d lxfer hpc hper R O L h
  exact ⟨⟨τ.τ, hτ⟩, letterByLetter_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h⟩

/-- **The inverse of the transport is a reading of the calculi** ((T2e), the carried coordinates) in the setting of
(T2): a reading of the calculus at `ẽ` in that at `e` (linear, injective, respecting composition, identities,
adjoints, products, the passages and the traces) inverse to the transport, on the maps of the lifts and on the
words. -/
theorem transportReading_of_setting (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f) :
    ∃ τ : CalcReading (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e)
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f),
      InvTransport M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f τ.τ ∧
      InvTransportW M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f τ.τ :=
  transportReading_of_setting_proof M xfer roots conj keep positive d lxfer hpc hper R O L h

/-- **(T2e) in the signed coordinates** in the setting of (T2): the readings of the algebras of the strings from `k₀`
in the coordinates at `e`, `ω_e(1 ⊗ X) = 1 ⊗ ω(X)` and the closure of the letters of `T₁` as the partial trace, given
the facts of Lemma 15.72 on the pieces: an active pair of numbered summands at every nonzero cut of a piece below its
left end projection, with its domain projection and the Gram of the chart a nonzero multiple of it; the closures
`r L_(sp′)` and `r L_(sp)` of every piece, `r > 0`; and, at every such cut and every pair of numbered summands on which
the chart does not vanish, the reading of the algebra of the cut piece as `End(ℂ^{p|q})`, `p + q = r`, in every signed
coordinates (Lemma 15.72(ii)). -/
theorem t2eCoords_of_setting (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f)
    (hletter : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O)
    {r : ℕ} (hr : 0 < r)
    (hR : ∀ x, SymPlGH.Evaluation.Odd.Codes.ptrR (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      (r : ℂ) • leftMulR (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x)))
    (hL : ∀ x, SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
        pieceProj M xfer roots conj keep positive d lxfer hpc R x *
        (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) =
      (r : ℂ) • leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x)))
    (hread : ∀ (x : Cs.X pieceSort) (b : Fin k → ℂ),
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
        (leftEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) b →
      leftCut M xfer roots conj keep positive d lxfer hpc R b (pieceProj M xfer roots conj keep positive d lxfer hpc R x) ≠ 0 →
      ∀ i j, (∃ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R b i j,
          pieceChartN M xfer roots conj keep positive d lxfer hpc R b
            (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a ≠ 0) →
        ∀ ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R b),
          CutPieceSignedReading M xfer roots conj keep positive d lxfer hpc hper R ω x b i j r) :
    T2eCoords M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) k₀
      (CutAlgebra.stringEnd k₀ (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc R p.1, p.2))) e f := by
  obtain ⟨Sw, H⟩ := chart_dual_runs_setting M xfer roots conj keep positive d lxfer hpc hper R O hread
  exact chart_dual_t2e_of_runs M xfer roots conj keep positive d lxfer hpc hper R O hr hR hL hletter Sw H L h
    (fun ω => ω.split_assoc) (fun ω n j => ω.split_unitL [] _ rfl j)

end SymPlGH.Paper.Section15Steps.Lemma1575Stubs
