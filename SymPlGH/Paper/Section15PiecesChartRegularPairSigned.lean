module

public import SymPlGH.Paper.Section15PiecesChartRegularPairSignedCore
public import SymPlGH.Paper.Section15PiecesChartSignedFibreJWord

/-!
# Reading multiplication of two split pairs in signed coordinates

The exchange of the third leg with the first pair gives the Koszul
sign for the product with the first factor super-opposite.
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

namespace ChartRegularPair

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
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WT" => wordTensor M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WC" => wordCrossB M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc k
set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "LWC" => liftWordCross M xfer roots conj keep positive d hpc (k := k)
set_option quotPrecheck false in
set_option hygiene false in
local notation "IK" => (1 : Matrix (Fin k) (Fin k) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R
set_option quotPrecheck false in
set_option hygiene false in
local notation "COK" => cutOneKron M xfer roots conj keep positive d lxfer hpc R

variable {e : Fin k → ℂ} (ω : CutSignedCoords (CL e))
  (he : regAlgProd (frobRegAlg R) e e = e) (hc : RegAlgCentral (frobRegAlg R) e)
  (hC : ∀ W : List LO, Rt W e = Lf W e)
  {U V W U' V' : List LO}

variable {M xfer roots conj keep positive d lxfer hpc hper R}

/-- The signed matrix of a word map at a cut. -/
abbrev image (ω : CutSignedCoords (CL e)) {U V : List LO} (f : Matrix (WL V) (WL U) ℂ) :
    Matrix (ω.S V) (ω.S U) ℂ := ω.ω U V (COK e f)

/-- The graded tensor of degree-preserving maps of signed words. -/
abbrev tensor (ω : CutSignedCoords (CL e)) {U V U' V' : List LO}
    (a : Matrix (ω.S U') (ω.S U) ℂ) (b : Matrix (ω.S V') (ω.S V) ℂ) :
    Matrix (ω.S (U' ++ V')) (ω.S (U ++ V)) ℂ :=
  (a ⊗ₖ b).submatrix (ω.split U' V') (ω.split U V)

/-- Exchange a pair with a single leg in the signed reading. -/
abbrev cross (ω : CutSignedCoords (CL e)) (B : LO) :
    Matrix (ω.S [B,B,B]) (ω.S [B,B,B]) ℂ :=
  (superSwap (ω.par [B,B]) (ω.par [B])).submatrix (ω.split [B] [B,B]) (ω.split [B,B] [B])

/-- The signed matrix of multiplication on two pairs of separate legs. -/
def product (ω : CutSignedCoords (CL e)) (B : LO)
    (m : Matrix (ω.S [B]) (ω.S [B,B]) ℂ) :
    Matrix (ω.S [B,B]) (ω.S [B,B,B,B]) ℂ :=
  (show Matrix (ω.S [B,B]) (ω.S [B,B,B,B]) ℂ from tensor ω m m) *
    (show Matrix (ω.S [B,B,B,B]) (ω.S [B,B,B,B]) ℂ from
      tensor ω (cross ω B) (1 : Matrix (ω.S [B]) (ω.S [B]) ℂ))

/-- Equality of the two ways to multiply four signed legs. -/
abbrev SignedLaw (ω : CutSignedCoords (CL e)) (B Z : LO)
    (p : Matrix (ω.S [Z]) (ω.S [Z,Z]) ℂ) (j : Matrix (ω.S [Z]) (ω.S [B,B]) ℂ)
    (m : Matrix (ω.S [B]) (ω.S [B,B]) ℂ) : Prop :=
  p * (show Matrix (ω.S [Z,Z]) (ω.S [B,B,B,B]) ℂ from tensor ω j j) =
    j * product ω B m

variable {ω}
local notation "Read" => Reads M xfer roots conj keep positive d lxfer hpc hper R ω

include he hc hC in
private theorem signed_eq (B Z : LO)
    {p : Matrix (WL [Z]) (WL [Z,Z]) ℂ} {j : Matrix (WL [Z]) (WL [B,B]) ℂ}
    {m : Matrix (WL [B]) (WL [B,B]) ℂ}
    {p' : Matrix (ω.S [Z]) (ω.S [Z,Z]) ℂ} {j' : Matrix (ω.S [Z]) (ω.S [B,B]) ℂ}
    {m' : Matrix (ω.S [B]) (ω.S [B,B]) ℂ}
    (hp : Read p p') (hj : Read j j') (hm : Read m m')
    (h : p * (show Matrix (WL [Z,Z]) (WL [B,B,B,B]) ℂ from WT j j) =
      j * ((show Matrix (WL [B,B]) (WL [B,B,B,B]) ℂ from WT m m) *
        (show Matrix (WL [B,B,B,B]) (WL [B,B,B,B]) ℂ from
          WT (WC [B,B] [B]) (1 : Matrix (WL [B]) (WL [B]) ℂ)))) :
    SignedLaw ω B Z p' j' m' := by
  have hu := Reads.tensor he hc hC hj hj
  have hv := Reads.tensor he hc hC hm hm
  have hb := Reads.tensor he hc hC (reads_cross ω [B,B] [B]) (reads_id ω [B])
  exact (Reads.comp he hp hu).eq (Reads.comp he hj (Reads.comp he hv hb)) h

variable (M xfer roots conj keep positive d lxfer hpc hper R ω)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "W₀" => zeroAlgU M xfer roots conj keep positive d hpc

local notation "J₀" => joinWord M xfer roots conj keep positive d hpc
local notation "Aₘ" => scalarLegWord M xfer roots conj keep positive d hpc

set_option maxHeartbeats 540000 in
include he hc hC in
/-- The signed product of joined pairs, expressed entirely in terms of
the single-leg product and the exchange of the first pair with the next leg. -/
theorem chart_regular_pair_signed
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
      (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml) :
    SignedLaw ω (BA) (Z₀) (image ω (prodWord M xfer roots conj keep positive d hpc (Z₀) U ml))
      (image ω J₀) (image ω Aₘ) := by
  have hp := reads_of_smul ω (prodWord M xfer roots conj keep positive d hpc (Z₀) U ml)
    (prodWord_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper hU (cm := 1) one_ne_zero
      (by rw [one_smul]; exact chartProduct_F0 M xfer roots conj keep positive d hpc) hml R)
  have hj := reads_of_smul ω J₀
    (isWordLiftMap_juxtAdj M xfer roots conj keep positive d lxfer hpc hper R (BA) (BA)
      (zeroAlgU_spec M xfer roots conj keep positive d hpc))
  have hm : Read Aₘ (image ω Aₘ) := by
    refine ⟨?_, rfl⟩
    unfold cutOneKron scalarLegWord
    rw [Matrix.kronecker_smul, Matrix.mul_smul]
    exact Submodule.smul_mem _ _ (zeroMulWord_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e)
  exact signed_eq he hc hC (BA) (Z₀) hp hj hm
    (chart_regular_pair_word M xfer roots conj keep positive d lxfer hpc hU hml)

end SymPlGH.Paper.Section15Steps.ChartRegularPair

