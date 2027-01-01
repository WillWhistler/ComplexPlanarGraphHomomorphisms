module

public import SymPlGH.Paper.Section15PiecesChartMulTransportPass
public import SymPlGH.Paper.Section15PiecesChartDomainTransportCore

/-!
# Carrying word multiplication along a chain of pieces

The passage equation of a word product also holds on a matched pair of cuts.
Moving both piece projections to the output leaves the common cut and
the passage of the product on the doubled wire.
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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R
local notation "RC" => rightCut M xfer roots conj keep positive d lxfer hpc R
local notation "WC" => WordChain M xfer roots conj keep positive d lxfer hpc R
local notation "SR" => StrRelW M xfer roots conj keep positive d lxfer hpc R
local notation "ORel" => OneRelW M xfer roots conj keep positive d lxfer hpc R
local notation "InvT" => InvTransport M xfer roots conj keep positive d lxfer hpc hper R
local notation "InvW" => InvTransportW M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
local notation "WL" => wordL M xfer roots conj keep positive d hpc
local notation "ρW" => wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
  (positive := positive) (d := d) (hpc := hpc)
local notation "DW" => strType q [false, true]
local notation "PM" => strProdMat M xfer roots conj keep positive d hpc

local notation "LA" => leftMulR (frobRegAlg R)
local notation "NL" => numLeft M xfer roots conj keep positive d lxfer hpc R
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R
local notation "PD" => PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc
local notation "CP" => carriedPast M xfer roots conj keep positive d lxfer hpc R (V₀)
local notation "PR" => strProdMap M xfer roots conj keep positive d lxfer hpc R

/-- A map passed by the doubled wire has identical transport through matching cuts. -/
theorem chart_oneRel_of_physical {A B : List Obj} (m : Matrix (WL B) (WL A) ℂ)
    (hp : MatrixPassNatural (ρW A) (ρW B) m) (x : Cs.X pieceSort)
    {e f : Fin k → ℂ} (he : Cp e) (hf : Cp f) (hcut : LC e (Pr x) = RC f (Pr x)) :
    ORel x A B e (LA e ⊗ₖ m) (LA f ⊗ₖ m) := by
  have hn : NR f * LC e (Pr x) = LC e (Pr x) := by
    rw [hcut, rightCut, ← Matrix.mul_assoc, ← pieceProj_numRight_comm,
      Matrix.mul_assoc, ← numRight_prod, hf.2.1]
  have hc : CP (LA f ⊗ₖ m) = NR f ⊗ₖ m := by
    rw [hf.1, carriedPast_rightMulR_kron]
    rfl
  have hi : LA e * LA e = LA e := by
    rw [← leftMulR_regAlgProd _ (frobRegAlg_assoc R), he.2.1]
  have hleft : liftStrandPass (k := k) (PD B).ρ * ((LA e ⊗ₖ m) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      (NL e ⊗ₖ m) * liftStrandPass (k := k) (PD A).ρ := by
    change liftStrandPass (k := k) (ρW B) * ((LA e ⊗ₖ m) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      ((LA e ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ m) * liftStrandPass (k := k) (ρW A)
    unfold MatrixPassNatural at hp
    rw [liftStrandPass_mul_kron, hp, kron3_mul_liftStrandPass]
  have hstep (U : List Obj) :
      datumPiecePass (PD U) x = (Pr x ⊗ₖ (1 : Matrix (WL U) (WL U) ℂ)) *
        liftStrandPass (k := k) (PD U).ρ := (PD U).rel x
  have hii : ((LA e ⊗ₖ m) ⊗ₖ (1 : Matrix DW DW ℂ)) * ((LA e ⊗ₖ (1 : Matrix (WL A) (WL A) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) = ((LA e ⊗ₖ m) ⊗ₖ (1 : Matrix DW DW ℂ)) := by
    simp only [← Matrix.mul_kronecker_mul, hi, Matrix.mul_one]
  unfold OneRelW
  rw [Matrix.mul_assoc, hii, hstep B, Matrix.mul_assoc, hleft, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← numLeft_pieceProj_comm]
  rw [hc, Matrix.mul_assoc (NR f ⊗ₖ m), datumPiecePass_intertwine_left, hstep A,
    ← Matrix.mul_assoc (NL e ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (NR f ⊗ₖ m), ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  change (LC e (Pr x) ⊗ₖ m) * _ = ((NR f * LC e (Pr x)) ⊗ₖ m) * _
  rw [hn]

theorem chart_strProdMap_oneRel
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
        (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)
    (n : ℕ) (x : Cs.X pieceSort) {e f : Fin k → ℂ} (he : Cp e) (hf : Cp f)
    (hcut : LC e (Pr x) = RC f (Pr x)) :
    ORel x (zw n ++ zw n) (zw n) e (PR e (ml * Uᴴ) n) (PR f (ml * Uᴴ) n) := by
  simp only [strProdMap, wordLeft, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  exact chart_oneRel_of_physical M xfer roots conj keep positive d lxfer hpc R _
    (chart_strProdMat_pass M xfer roots conj keep positive d lxfer hpc hU hml n) x he hf hcut

theorem chart_mul_transport
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
        (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)
    (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (_hf : Cp f) (_hF : NC O f)
    (τ : CalcReading (Kc e) (Kc f)) (xs : List (Cs.X pieceSort)) (hch : WC O xs e f)
    (hinv : InvT xs e f τ.τ) (hiw : InvW xs e f τ.τ) (n : ℕ)
    (hmem : ∀ a, PR a (ml * Uᴴ) n ∈ (Kc a).maps (zw n ++ zw n) (zw n)) :
    τ.τ (zw n ++ zw n) (zw n) (PR f (ml * Uᴴ) n) = PR e (ml * Uᴴ) n :=
  chart_transport_eq_of_rule M xfer roots conj keep positive d lxfer hpc hper R O hc τ xs hch hinv hiw
    (hmem e) (hmem f)
    (chart_transport_rel_of_one M xfer roots conj keep positive d lxfer hpc hper R O
      (U := zw n ++ zw n) (V := zw n) (fun a => PR a (ml * Uᴴ) n)
      (fun {a} _ _ => hmem a)
      (fun x {_ _} ha _ hb _ hr' => chart_strProdMap_oneRel M xfer roots conj keep positive d lxfer
        hpc R hU hml n x ha hb hr') xs hc hC hch)

end SymPlGH.Paper.Section15Steps
