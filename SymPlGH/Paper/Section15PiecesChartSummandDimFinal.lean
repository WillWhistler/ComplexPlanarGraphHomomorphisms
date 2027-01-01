module

public import SymPlGH.Paper.Section15PiecesChartSummandDimSepWord
public import SymPlGH.Paper.Section15PiecesChartSummandDimCentre
public import SymPlGH.Paper.Section15PiecesChartSignedFibreSep
public import SymPlGH.Paper.Section15PiecesChartSignedFibreAlg
public import SymPlGH.Paper.Section15PiecesCentreSeparabilityBundle
public import SymPlGH.Paper.Section15PiecesCentreSeparabilityLift
public import SymPlGH.Paper.Section15PiecesLiftCrossWords

/-!
# Every summand of the fibre algebra at a cut has the residual dimension (Lemma 15.72, Step 8)

For the special dagger Frobenius algebra of the calculus of the lifts at a cut `e` formed from the product and the
unit of `𝔄̲` on the words (`SignedFrobData` with `μ = L_e (1 ⊗ m̲)`, `η = L_e (1 ⊗ u̲)` and the identities of the
words as associator and unitor), the separability diagram of the calculus is the cut of the bundled separability
diagram, whose column is `d⁻¹ · 1` by the column of `𝔄` (Lemma 15.63, *Equal dimensions*, at a fine cut). Read in the
signed coordinates, the column of the fibre algebra is `d⁻¹ · 1`, and every summand has the dimension `d`.

* `signedFibre_sepDiagram_eq`: the separability diagram of the calculus is `L_e (1 ⊗ D̲ ⊗ 1)`;
* `signedFibre_blocks_k`: **every summand of the fibre algebra has the dimension `d`**;
* `signedFibreData_sepMems`, `signedFibreAlg_blocks_k`: the same at the fibre algebra `signedFibreAlg` of `𝔄̲` at `e`;
* `signedFibreAlg_summand_gradedSimple`: its summand fibre at an even central idempotent of trace `d` is graded-simple
  of dimension `d`.

Paper: Lemma 15.72 (Step 8, *the calculus of the lifts*: the cut bundle is a sum of graded-simple summands, all of the
dimension `d`); Lemma 15.63 (Step 3); Theorem 13.32(a)(i).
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
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) {e : Fin k → ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "mB" => (zeroAlgCode M xfer roots conj keep positive d hpc).m

/-- **The separability diagram of the calculus at the cut is the cut of the bundled diagram** (Lemma 15.72, Step 8):
for the algebra of `μ = L_e (1 ⊗ m̲)`, `η = L_e (1 ⊗ u̲)` with the identities of the words as associator and unitor,
`D = L_e (1 ⊗ sepDiagramMat m̲ c̲ (m̲^* u̲) ⊗ 1)`. -/
theorem signedFibre_sepDiagram_eq (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
    (hc : RegAlgCentral (frobRegAlg R) e)
    (hC : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e = wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
    {ω : CutSignedCoords (CL e)} (Dd : SignedFrobData ω [BA] [])
    (hμ : Dd.μ = cutOneKron M xfer roots conj keep positive d lxfer hpc R e (zeroMulWord M xfer roots conj keep positive d hpc))
    (hη : Dd.η = cutOneKron M xfer roots conj keep positive d lxfer hpc R e (zeroUnitCol M xfer roots conj keep positive d hpc))
    (hα : Dd.α = cutAssocIdm M xfer roots conj keep positive d lxfer hpc R e (BA))
    (hlu : Dd.lu = cutUnitorIdm M xfer roots conj keep positive d lxfer hpc R e (BA)) :
    Dd.sepDiagram = cutOneKron M xfer roots conj keep positive d lxfer hpc R e
      (sepDiagramMat mB (bundleCross M xfer roots conj keep positive d (BA) (BA))
          (mBᴴ * (zeroAlgCode M xfer roots conj keep positive d hpc).η) ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)) := by
  rw [← sepWord_zeroAlg]
  unfold SignedFrobData.sepDiagram SignedFrobData.sepMid SignedFrobData.sepCup
  rw [hμ, hη, hα, hlu]
  exact cutSepDiagram_eq M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC (BA) _ _

/-- **Every summand of the fibre algebra at the cut has the dimension `d`** (Lemma 15.72, Step 8): for the algebra of
`μ = L_e (1 ⊗ m̲)`, `η = L_e (1 ⊗ u̲)` with the identities of the words as associator and unitor, `c = s = 1`, the
memberships of the separability diagram, every summand of the fibre algebra has the dimension `d` of the vacuum of a fine cut. -/
theorem signedFibre_blocks_k (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
    (hc : RegAlgCentral (frobRegAlg R) e)
    (hC : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e = wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
    {ω : CutSignedCoords (CL e)} (Dd : SignedFrobData ω [BA] [])
    (hμ : Dd.μ = cutOneKron M xfer roots conj keep positive d lxfer hpc R e (zeroMulWord M xfer roots conj keep positive d hpc))
    (hη : Dd.η = cutOneKron M xfer roots conj keep positive d lxfer hpc R e (zeroUnitCol M xfer roots conj keep positive d hpc))
    (hα : Dd.α = cutAssocIdm M xfer roots conj keep positive d lxfer hpc R e (BA))
    (hlu : Dd.lu = cutUnitorIdm M xfer roots conj keep positive d lxfer hpc R e (BA))
    (hc1 : Dd.c = 1) (hs1 : Dd.s = 1) (hS : Dd.SepMems) (cF : FineCut d) {g : ℕ} (hg0 : 0 < g) (hg : (cF.vacuum.V.dB : ℂ) = g) :
    ∀ (Z : Dd.fibreAlgebra.EvenBlocks) l, Z.k l = g := by
  have hreal := zeroAlgSepD₀_realisable M xfer roots conj keep positive d hpc
  have hD := zeroAlgSepL_eq_sepDiagramMat M xfer roots conj keep positive d lxfer hpc hreal
  have hsep := Dd.sep_eq_sepDiagram hS
  have hdiag := signedFibre_sepDiagram_eq M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC Dd hμ hη hα hlu
  have hZm : Dd.sepDiagram ∈ (CL e).maps [BA] [BA] := by
    have h1 := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he Dd.mlu hS.c3
    unfold SignedFrobData.sepDiagram
    exact h1
  have hP := cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC Dd.mI hZm
  have hPμ := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he Dd.mμH hP
  have hrel : Dd.μ * (liftFrame M xfer roots conj keep positive d lxfer hpc R).prodMap ((CL e).idm [BA]) Dd.sepDiagram *
      Dd.μᴴ = ((cF.vacuum.V.dB : ℂ))⁻¹ • (CL e).idm [BA] := by
    rw [hdiag, ← hD, hμ]
    exact zeroMul_cut_centre_column M xfer roots conj keep positive d lxfer hpc R he hs hc hC hreal cF
  have hr : (Dd.c * Dd.c * star Dd.c * Dd.c⁻¹) * ((cF.vacuum.V.dB : ℂ))⁻¹ = Dd.s * ((g : ℂ))⁻¹ := by
    rw [hc1, hs1, hg]; simp
  exact presented_blocks_k ω Dd.μ Dd.sepDiagram Dd.fibreAlgebra_special Dd.fibreAlgebraE Dd.c _ _ Dd.s hg0
    Dd.fibreAlgebra_m hsep Dd.mμ Dd.mμH Dd.mI hZm hP hPμ Dd.special hrel hr

/-- **The pieces of the separability diagram of `𝔄̲` at the cut are maps of the calculus.** -/
theorem signedFibreData_sepMems (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
    (hc : RegAlgCentral (frobRegAlg R) e)
    (hC : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e = wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
    (ω : CutSignedCoords (CL e)) :
    (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).SepMems := by
  set Dd := signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω
  have hcross : (CL e).cross [BA] [BA] ∈ (CL e).maps ([BA] ++ [BA]) ([BA] ++ [BA]) :=
    Submodule.subset_span ⟨_, isWordLiftMap_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R [BA] [BA],
      rfl⟩
  have hμc := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he hcross Dd.mμ
  have hcup := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he Dd.mη Dd.mμH
  have hmid := cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC Dd.mI hμc
  have hcupI := cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC hcup Dd.mI
  have h1 := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he hmid Dd.mμ
  have h2 := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he Dd.mα h1
  have h3 := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he hcupI h2
  exact ⟨hcross, hμc, hcup, hmid, hcupI, h1, h2, h3⟩

/-- **Every summand of the fibre algebra of `𝔄` at the cut has the residual dimension** (Lemma 15.72, Step 8: in the
coordinates at `e` the bundle of `𝔄` with the numbering adjoined, cut by `e`, is a sum of graded-simple summands of
dimension `d`): for the fibre algebra `signedFibreAlg` of `𝔄̲` at `e` and the dimension `d` of the vacuum of a fine cut,
every summand of the fibre algebra has the dimension `d`. -/
theorem signedFibreAlg_blocks_k (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
    (hc : RegAlgCentral (frobRegAlg R) e)
    (hC : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e = wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
    (ω : CutSignedCoords (CL e))
    (cF : FineCut d) {g : ℕ} (hg0 : 0 < g) (hg : (cF.vacuum.V.dB : ℂ) = g) :
    ∀ (Z : (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).EvenBlocks) l,
      Z.k l = g :=
  signedFibre_blocks_k M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC
    (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω) rfl rfl rfl rfl rfl rfl
    (signedFibreData_sepMems M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω) cF hg0 hg

/-- **The part of the fibre algebra at a summand is one graded-simple summand of the residual dimension** (Lemma 15.72,
Step 8): for an even central self-adjoint idempotent `p` of the fibre algebra of `𝔄̲` at `e` with `τ p = d`, the summand
fibre `p A` is graded-simple of dimension `d`. -/
theorem signedFibreAlg_summand_gradedSimple (he : regAlgProd (frobRegAlg R) e e = e)
    (hs : regAlgStar (frobRegAlg R) e = e) (hc : RegAlgCentral (frobRegAlg R) e)
    (hC : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e = wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
    (ω : CutSignedCoords (CL e))
    (cF : FineCut d) {g : ℕ} (hg0 : 0 < g) (hg : (cF.vacuum.V.dB : ℂ) = g)
    {p : Fin (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).N → ℂ}
    (hp : (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).EvenCentral p)
    (hpp : (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).mul p p = p)
    (hps : (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).sstar p = p)
    (hτ : (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).τ p = g) :
    (summandAlg _ p hp hpp hps).GradedSimple ∧ (summandAlg _ p hp hpp hps).N = g :=
  summandAlg_gradedSimple
    (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).fibreAlgebra_special hg0
    (signedFibreAlg_blocks_k M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω cF hg0 hg)
    hp hpp hps hτ

end SymPlGH.Paper.Section15Steps
