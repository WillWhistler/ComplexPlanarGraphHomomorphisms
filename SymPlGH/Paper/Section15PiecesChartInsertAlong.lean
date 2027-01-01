module

public import SymPlGH.Paper.Section15PiecesChartInsertReduceStep
public import SymPlGH.Paper.Section15PiecesChartInsertChain

/-!
# The physical insertion identity along the whole word transport
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

open SymPlGH.Even.Record (PassReaderNatural)

set_option linter.unusedSectionVars false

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
set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer Wc Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" =>  stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lc" => letterChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sc" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uw" => unitVecW M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pa" => passBlockDW M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ap" => afterPassDW M xfer roots conj keep positive d lxfer hpc R


set_option quotPrecheck false in
set_option hygiene false in
local notation "Ke" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wo" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WdL" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "StD" => stringDomain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "StP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "A₀" => frobRegAlg R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Vec" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RLa" => ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun n => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "IdW" => fun n => (1 : Matrix ((Tn) n) ((Tn) n) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Xp" => wordPastZero M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WP" => liftWordPassDW M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RC" => rightCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GLe" => fun e xs => (LA e ⊗ₖ (IdW) (List.length xs)) * Ps xs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dm" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dp" => fun x e => LC e (Pr x)

set_option quotPrecheck false in
set_option hygiene false in
local notation "chT" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Gm" => chartStringGram M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "G₁" => fun e x => chartClosedGram (chartSliceArray B₀) (LC e (Pr x))

set_option quotPrecheck false in
set_option hygiene false in
local notation "SP" => chartStepPass (Fin k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => R.carrierPass V₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "BP" => R.carrierPass U₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "TP" => chartWordTransport M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "SA" => fun n => (Equiv.prodAssoc (Fin k) (Z₀).L ((Wd) n)).symm

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ot" => OuterOpening (shoreFamily M)

set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pj" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CT" => chartGramChain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "ITn" => fun n => (1 : Matrix ((Wd) n) ((Wd) n) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "UN" => (frobRegAlg R).unit

set_option quotPrecheck false in
set_option hygiene false in
local notation "WCU" => chartDomainWordUncut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PC" => fun B => bundlePassB M xfer roots conj keep positive d B [false,true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sp" => successiveCablePassage

set_option quotPrecheck false in
set_option hygiene false in
local notation "Zp" => zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "BP₀" => R.carrierPass (bundleJointCarrier lxfer Wc (BA))

set_option quotPrecheck false in
set_option hygiene false in
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "AD" => afterDoubled M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "MW" => stringMul M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "QW" => wordNumPass M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WC" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZUnit" => unitBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ChL" => pieceStringChartLinear M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ew" => fun n => (LL k (Zw n) → ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ML" => fun μ n => liftChartProduct A₀ (QW n) (MW μ n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SL" => fun n s => liftChartStar A₀ (QW n) s

set_option quotPrecheck false in
set_option hygiene false in
local notation "RL" => fun μ n => liftChart A₀ (QW n) (placeSlice (MW μ n))

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA₀" => bundlePassB M xfer roots conj keep positive d (Z₀) [false, true]

variable {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    {fl : Matrix (Z₀).L (ZUnit).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
      (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)
    (hfl : IsLiftOf (ZUnit).base (Z₀).base (pairsUnit₀ d true (Z₀).X.incl) fl)

set_option quotPrecheck false in
set_option hygiene false in
local notation "μ₀" => (ml * Uᴴ)
set_option maxHeartbeats 2000000

set_option quotPrecheck false in
set_option hygiene false in
local notation "UC" => stringChartU M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NL" => numLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Iv" => insUnit M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "GD" => gapDropI M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "GW" => gapWeightI M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "MV" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "HR" => fun n => Matrix (LL k (Zw n)) (LL k []) ℂ

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kx" => fun n w => UC n (Uw (Zw n) w)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wct" => WordChain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "SO" => StrRelW M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CO" => calcW M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "ORW" => OneRelW M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "OT" => oneTensorStr M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl y ()

variable {u : (Z₀).L → ℂ}
  (hu : ∀ (y y'' : DW) (l'' : (Z₀).L),
    ∑ l, u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') =
      if y = y'' then u l'' else 0)
  (hB : ∑ l, u l • B₀ l = 1)
  (x : Cs.X pieceSort) (xs ys : List (Cs.X pieceSort))

set_option quotPrecheck false in
set_option hygiene false in
local notation "Nt" => (xs ++ ys).length

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ny" => ys.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kd" => fun h => UC Nt (Iv u [] xs ys (Uw (Zw Ny) h))

set_option quotPrecheck false in
set_option hygiene false in
local notation "RE" => rightEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "HP" => PieceChartOnto M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PCut" => fun (z : Fin k → ℂ) (as : List (Cs.X pieceSort)) (X : Matrix (Fin k × (Tn) as.length) (Fin k × (Tn) as.length) ℂ) => (GLe) z as * X * Ps as

variable (O : Ot) {dd : ℂ} (hdd : dd ≠ 0)
    (hcl : ∀ a : Cs.X pieceSort, Codes.ptrL ((CP) * Pr a * (CP)ᴴ) = dd • LA (RE (Pr a)))
    (honto : HP O)


private theorem chart_insert_absorb {D : Type} [Fintype D] (L G X : Matrix D D ℂ)
    (hl : L * L = L) (hg : G * G = G) (hc : G * L = L * G) :
    L * G * X * G = L * G * (L * G * X * G) * G := by
  have hp : L * G * (L * G) = L * G := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc L G L, hc, ← Matrix.mul_assoc, hl, Matrix.mul_assoc, hg]
  rw [← Matrix.mul_assoc (L * G) _ G, ← Matrix.mul_assoc (L * G) _ X, hp, Matrix.mul_assoc _ G G, hg]

/-- The physical chart already has the two cut supports. -/
theorem chart_insert_base {e : Fin k → ℂ} (hc : Cp e) (v : (Ew) Ny) :
    chT e ys (Iv u [] [] ys v) = (PCut) e ys (chT e ys v) := by
  have hv : Iv u [] [] ys v = v := by
    ext p
    change 1 * v (p.1, p.2) = v p
    exact one_mul _
  rw [hv]
  unfold pieceStringChart
  exact chart_insert_absorb _ _ _
    (chart_string_cut_idem M xfer roots conj keep positive d lxfer hpc R hc ys)
    (chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R ys)
    (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R ys e)

include hu hB hdd hcl honto in
/-- The physical insertion identity along a chain of word transports. -/
theorem chart_insert_chain {e f : Fin k → ℂ} (he : Cp e) (hch : Wct O xs e f)
    {g b : (HR) Ny} (hg : g ∈ CO [] (Zw Ny) e) (hb : b ∈ CO [] (Zw Ny) f)
    (hr : SO xs [] (Zw Ny) e g b) :
    chT e (xs ++ ys) (Iv u [] xs ys (MV g)) =
      (PCut) e (xs ++ ys) (OT ys xs (chT f ys (MV b))) := by
  induction xs generalizing e g with
  | nil =>
    have hfe : f = e := hch
    have hgb := chart_insert_chain_nil M xfer roots conj keep positive d lxfer hpc hper R O he hch hg hb hr
    subst f
    subst g
    exact chart_insert_base M xfer roots conj keep positive d lxfer hpc R ys he (MV b)
  | cons x xs ih =>
    obtain ⟨f₁,g₁,hf₁,hC,hch₁,hg₁,h1,h2⟩ := chart_insert_chain_step M xfer roots conj keep positive d lxfer hpc hper
      R O hdd hcl honto x xs he hch hg hb hr
    have hv := chart_insert_reduce_step M xfer roots conj keep positive d lxfer hpc hper R hu hB x xs ys he hf₁ hg hg₁ h1
    exact chart_insert_cut_step M xfer roots conj keep positive d lxfer hpc R x (xs ++ ys) he hf₁ hC
      (Iv u [] (x :: xs) ys (MV g)) (Iv u [] xs ys (MV g₁))
      (OT ys xs (chT f ys (MV b))) hv (ih hf₁ hch₁ hg₁ h2)

end SymPlGH.Paper.Section15Steps

