module

public import SymPlGH.Paper.Section15ZeroAlgCentreColumnProof
public import SymPlGH.Paper.Section15PiecesChartSummandDimZero

/-!
# The bundled separability diagram of `𝔄` and its column (Lemma 15.72, Step 8)

The separability diagram `D₀` of the grade-zero algebra `𝔄` (Lemma 15.63, *The centre*), a nonzero multiple of a map of
`𝔉₀`, has a lift `D̲` to the bundle of `𝔄` (rule (L2)); the column of Step 3, `m₀ (1 ⊗ D₀) m₀^* = d⁻¹ · 1`, lifts to
the column of the bundled code, and so holds in the calculus of the lifts at every cut.

* `ZeroAlgSepRealisable`: `D₀` is a nonzero multiple of a map of `𝔉₀`;
* `zeroAlgSepL`, `zeroAlgSepL_spec`: **the bundled separability diagram `D̲`**, the lift of `D₀`;
* `zeroAlgCode_centre_column`: **`m̲ (1 ⊗ D̲) m̲^* = d⁻¹ · 1`** on the bundle;
* `zeroMul_cut_centre_column`: the column at a cut `e`, `μ (1_e ⊗_𝒩 L_e (1 ⊗ D̲ ⊗ 1)) μ^* = d⁻¹ · 1_e`.

Paper: Lemma 15.72 (Step 8, *the calculus of the lifts*); Lemma 15.63 (Step 3, *The centre*, *Equal dimensions*);
rule (L2).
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "D₀" => zeroAlgSepD₀ M xfer roots conj keep positive d hpc

/-- **The separability diagram of `𝔄` is realisable**: a nonzero multiple of it is a map of `𝔉₀`. -/
def ZeroAlgSepRealisable : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ F0Map (BA).X (BA).X (c • D₀)

/-- **The bundled separability diagram `D̲`** (Lemma 15.72, Step 8): the lift of the separability diagram of `𝔄` to its
bundle (rule (L2)). -/
def zeroAlgSepL (h : ZeroAlgSepRealisable M xfer roots conj keep positive d hpc) : Matrix (BA).L (BA).L ℂ :=
  (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc (B := BA) (B' := BA) h).choose

/-- `D̲` is the lift of `D₀`. -/
theorem zeroAlgSepL_spec (h : ZeroAlgSepRealisable M xfer roots conj keep positive d hpc) :
    IsLiftOf (BA).base (BA).base D₀ (zeroAlgSepL M xfer roots conj keep positive d hpc h) :=
  (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc (B := BA) (B' := BA) h).choose_spec

/-- **The column of the bundled code of `𝔄`** (Lemma 15.72, Step 8; Lemma 15.63, *Equal dimensions*; rule (L2)): from
the column of `𝔄` at a fine cut `c` (`zeroAlg_centre_column`), `m̲ (1 ⊗ D̲) m̲^* = d⁻¹ · 1` on the bundle, `d` the dimension of the vacuum
of `c`. -/
theorem zeroAlgCode_centre_column (h : ZeroAlgSepRealisable M xfer roots conj keep positive d hpc)
    (c : FineCut d) :
    (zeroAlgCode M xfer roots conj keep positive d hpc).m *
        ((1 : Matrix (BA).L (BA).L ℂ) ⊗ₖ zeroAlgSepL M xfer roots conj keep positive d hpc h) *
      (zeroAlgCode M xfer roots conj keep positive d hpc).mᴴ = ((c.vacuum.V.dB : ℂ))⁻¹ • 1 := by
  obtain ⟨c₀, hc₀, hF⟩ := h
  exact zeroAlgCode_column M xfer roots conj keep positive d hpc D₀ hc₀ hF
    (zeroAlgSepL_spec M xfer roots conj keep positive d hpc ⟨c₀, hc₀, hF⟩) _
    (zeroAlg_centre_column M xfer roots conj keep positive d hpc c)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) {e : Fin k → ℂ}

/-- **The column of the product of `𝔄̲` at a cut** (Lemma 15.72, Step 8): `μ (1_e ⊗_𝒩 L_e (1 ⊗ D̲ ⊗ 1)) μ^* =
d⁻¹ · 1_e` for `μ = L_e (1 ⊗ m̲)`. -/
theorem zeroMul_cut_centre_column (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
    (hc : RegAlgCentral (frobRegAlg R) e)
    (hC : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e = wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
    (h : ZeroAlgSepRealisable M xfer roots conj keep positive d hpc) (c : FineCut d) :
    cutOneKron M xfer roots conj keep positive d lxfer hpc R e (zeroMulWord M xfer roots conj keep positive d hpc) *
        liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (wordLeft M xfer roots conj keep positive d lxfer hpc R [BA] e)
          (cutOneKron M xfer roots conj keep positive d lxfer hpc R e
            (zeroAlgSepL M xfer roots conj keep positive d hpc h ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ))) *
        (cutOneKron M xfer roots conj keep positive d lxfer hpc R e (zeroMulWord M xfer roots conj keep positive d hpc))ᴴ =
      ((c.vacuum.V.dB : ℂ))⁻¹ • wordLeft M xfer roots conj keep positive d lxfer hpc R [BA] e :=
  zeroMul_cut_column M xfer roots conj keep positive d lxfer hpc R he hs hc hC _ _
    (zeroAlgCode_centre_column M xfer roots conj keep positive d hpc h c)

end SymPlGH.Paper.Section15Steps
