module

public import SymPlGH.Paper.Section15PiecesChartSignedClosureGram
public import SymPlGH.Paper.Section15PiecesChartStepNatural
public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsWord
public import SymPlGH.Paper.Section15PiecesChartBlockAction

/-!
# A lift passes the chart of a point on a cut piece

The point is a map from the empty word to a one-letter word. Beside the doubled
wire it is followed by the ordinary action on the wire. Each factor of this
composite, and each of its cuts by the piece and by the numbering, is passed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15Steps.StrandPass
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {k : ℕ} {Z H Y T : Type} [Fintype Z] [DecidableEq Z] [Fintype H] [DecidableEq H]
  [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T]
  {c : Matrix (Z × Fin k) (Fin k × Z) ℂ}

/-- Read a crossing relation for a map in the opposite direction. -/
private theorem point_pass_of_cross {p : Matrix (Z × H) (H × Z) ℂ} {r : Matrix (Z × T) (T × Z) ℂ}
    (hp : pᴴ * p = 1 ∧ p * pᴴ = 1) (hr : rᴴ * r = 1 ∧ r * rᴴ = 1)
    {g : Matrix (Fin k × H) (Fin k × T) ℂ}
    (h : liftStrandPass (k := k) p * (g ⊗ₖ (1 : Matrix Z Z ℂ)) =
      passOver c g * liftStrandPass (k := k) r) :
    LiftPasses c pᴴ rᴴ g := by
  have u := liftStrandPass_unitary (k := k) _ hp.1 hp.2
  have v := liftStrandPass_unitary (k := k) _ hr.1 hr.2
  unfold LiftPasses
  rw [liftStrandPass_conjTranspose', liftStrandPass_conjTranspose']
  set L := liftStrandPass (k := k) p
  set K := liftStrandPass (k := k) r
  calc Lᴴ * passOver c g = Lᴴ * (passOver c g * K) * Kᴴ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, v.2, Matrix.mul_one]
    _ = (g ⊗ₖ (1 : Matrix Z Z ℂ)) * Kᴴ := by
        rw [← h, ← Matrix.mul_assoc, u.1, Matrix.one_mul]

/-- Act on a wire after placing the passed column beside it. -/
private theorem point_pass_act {K : Matrix (H × Z) (Z × H) ℂ} {V : Matrix (Y × Z) (Z × Y) ℂ}
    (hc : cᴴ * c = 1 ∧ c * cᴴ = 1) (g : Matrix (Fin k × H) (Fin k) ℂ)
    (hg : LiftPasses c K (coordinateCodeExchange (X := Unit)) (g.submatrix id (fun p : Fin k × Unit => p.1)))
    (B : Matrix Y (H × Y) ℂ)
    (hn : SymPlGH.Even.Record.PassReaderNatural V K (Codes.placeSlice B)) :
    LiftPasses c V V (chartActBeside (Fin k) B * (g ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  have hv : (successiveCarrierPassage (coordinateCodeExchange (X := Unit)) V).submatrix
      (Prod.map (Equiv.punitProd Y).symm id) (Prod.map id (Equiv.punitProd Y).symm) = V := by
    ext ⟨y,z⟩ ⟨z',y'⟩
    change successiveCarrierPassage (coordinateCodeExchange (X := Unit)) V (((),y),z) (z',(),y') = _
    simp [successiveCarrierPassage_apply, coordinateCodeExchange, Matrix.one_apply]
  have hcol := (hg.head V).reindex (Equiv.refl _) (Equiv.punitProd Y).symm
  rw [hv] at hcol
  have ha : LiftPasses c V (successiveCarrierPassage K V) ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ B) :=
    LiftPasses.oneKron hc.1 ((matrixCarrierNaturality_iff_block _ _ B).mpr (chart_block_action_raw K V B hn))
  have hs := LiftPasses.mul hc.2 ha hcol
  let T := (g ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc (Fin k) H Y).symm id
  have hT : g ⊗ₖ (1 : Matrix Y Y ℂ) = T.submatrix (Equiv.prodAssoc (Fin k) H Y) id := rfl
  rw [chartActBeside, hT, Matrix.submatrix_mul_equiv]
  exact hs

end Generic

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
local notation "ZA" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "wZ" => wordZCross M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρD" Z:max => bundlePassB M xfer roots conj keep positive d Z [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "cZ" Z:max => R.carrierPass (bc Z)

private theorem point_nil_cross (Z : Obj) :
    (wZ [] Z)ᴴ = coordinateCodeExchange (X := Unit) (D := Z.L) := by
  ext ⟨⟨⟩, z⟩ ⟨z', ⟨⟩⟩
  simp [Matrix.conjTranspose_apply, wordZCross, reindexZ, singleWordEquiv, wordCross, coordinateCodeExchange,
    Matrix.one_apply, eq_comm]

include lxfer in
private theorem point_single_cross (B Z : Obj) :
    ((wZ [B] Z)ᴴ).submatrix (Prod.map (singleWordEquiv M xfer roots conj keep positive d hpc B) id)
        (Prod.map id (singleWordEquiv M xfer roots conj keep positive d hpc B)) =
      bundleCross M xfer roots conj keep positive d Z B := by
  rw [Corner.bundleCross_eq_conjTranspose M xfer roots conj keep positive d Z B lxfer, wordZCross_cons]
  have h := point_nil_cross M xfer roots conj keep positive d hpc Z
  have hnil := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_conjTranspose, literal_adjoint] at hnil
  rw [hnil]
  ext ⟨b, z⟩ ⟨z', b'⟩
  change star (prodPass (bundleCross M xfer roots conj keep positive d B Z)
    (coordinateCodeExchange (X := Z.L) (D := Unit)) (z', b', ()) ((b, ()), z)) = _
  simp [prodPass_apply, coordinateCodeExchange, Matrix.one_apply, Matrix.conjTranspose_apply]

/-- The column of a point is passed by the lift on the underlying one-letter coordinates. -/
private theorem point_column_pass (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (a : Fin k × (ZA).L → ℂ) (hpt : IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a) (Z : Obj) :
    LiftPasses (cZ Z) (bundleCross M xfer roots conj keep positive d Z (ZA))
      (coordinateCodeExchange (X := Unit))
      ((coeffColumn (frobRegAlg R) a).submatrix id (fun p : Fin k × Unit => p.1)) := by
  let g := chartCoeffCol M xfer roots conj keep positive d lxfer hpc R a
  have h := chart_cutLiftCalc_pass M xfer roots conj keep positive d lxfer hpc hper R O hC [] [ZA] Z g hpt
  have hw := (wordPassed_iff_datumPassed M xfer roots conj keep positive d lxfer hpc R Z
    (U := []) (U' := [ZA]) g).mp h
  rw [carriedPast_eq_passOver] at hw
  have hu := point_pass_of_cross (wordZCross_unitary M xfer roots conj keep positive d lxfer hpc [ZA] Z)
    (wordZCross_unitary M xfer roots conj keep positive d lxfer hpc [] Z) hw
  rw [point_nil_cross] at hu
  have h' := hu.reindex (singleWordEquiv M xfer roots conj keep positive d hpc (ZA)) (Equiv.refl Unit)
  rw [point_single_cross M xfer roots conj keep positive d lxfer hpc] at h'
  dsimp only [g] at h'
  rw [chartCoeffCol_eq_coeffColumn] at h'
  exact h'

/-- A lift passes the chart on the cut piece of every point of the calculus. -/
theorem pieceChartN_calcPoint_liftPasses (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (x : Cs.X pieceSort) (a : Fin k × (ZA).L → ℂ)
    (hpt : IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a) (Z : Obj) :
    LiftPasses (cZ Z) (ρD Z) (ρD Z)
      (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) := by
  have hu := R.carrierPass_unitary (bc Z)
  have hcut : LiftPasses (cZ Z) (ρD Z) (ρD Z)
      (leftCut M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) :=
    LiftPasses.mul hu.2
      (cut_arcPassLift M xfer roots conj keep positive d lxfer hpc R O hC [()] Z)
      (pieceProj_arcPassLift M xfer roots conj keep positive d lxfer hpc R () x Z)
  have hcol := point_column_pass M xfer roots conj keep positive d lxfer hpc hper R O hC a hpt Z
  have hact := point_pass_act hu _ hcol _ (chartAction_natural M xfer roots conj keep positive d hpc lxfer Z)
  rw [pieceChartN_eq_liftChart, liftChart_calcPoint_eq_act M xfer roots conj keep positive d lxfer hpc hper R a hpt]
  exact LiftPasses.mul hu.2 (LiftPasses.mul hu.2 hcut hact) hcut

end SymPlGH.Paper.Section15Steps
