module

public import SymPlGH.Paper.Section15PiecesChartRegularLetterUnitCol
public import SymPlGH.Paper.Section15PiecesChartStringDomainMem

/-!
# The unit column of the algebra of a string

The column before projection is a product of one-letter columns over the numbering.
A central cut commutes with every left action, so projection of the vector
corresponds to composition of its column with the projection.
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
variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)
set_option quotPrecheck false in
set_option hygiene false in
local notation "ZUnit" => unitBundle M xfer roots conj keep positive d hpc
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc

variable {fl : Matrix (Z₀).L (ZUnit).L ℂ}
    (hfl : IsLiftOf (ZUnit).base (Z₀).base (pairsUnit₀ d true (Z₀).X.incl) fl)
set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl y ()
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc
local notation "LL" => liftL M xfer roots conj keep positive d hpc k
local notation "vc" => vecCol M xfer roots conj keep positive d lxfer hpc R

local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "UN" => (frobRegAlg R).unit
local notation "lwp" => liftWordProd M xfer roots conj keep positive d lxfer hpc R
local notation "iw" => IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R
local notation "clc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R
local notation "StP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

/-- The first unit column and that of the remaining letters give the whole column. -/
theorem chart_string_unit_col_succ (u : (Z₀).L → ℂ) (n : ℕ) :
    vc (zw (n+1)) (chartPure UN (Su u (n+1))) =
      lwp (vc [Z₀] (chartPure UN (Su u 1))) (vc (zw n) (chartPure UN (Su u n))) := by
  rw [chart_vecCol_pure, chart_vecCol_pure, chart_vecCol_pure]
  unfold liftWordProd
  rw [carriedPast_eq_passOver, passOver_one_kron_of (R.carrierPass_unitary _).1,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  ext ⟨i,x,y⟩ ⟨j,⟨⟩⟩
  change (1 : Matrix (Fin k) (Fin k) ℂ) i j * (u x * Su u n y) =
    ((1 : Matrix (Fin k) (Fin k) ℂ) i j * (u x * 1)) * Su u n y
  rw [mul_one, mul_assoc]

include hfl in
/-- The column of the lifted unit on every word is a map of the lifts. -/
theorem chart_string_unit_col_lift (n : ℕ) :
    iw (vc (zw n) (chartPure UN (Su (uF) n))) := by
  induction n with
  | zero => exact chart_regular_unit_col_nil_lift M xfer roots conj keep positive d lxfer hpc hper R (uF)
  | succ n ih =>
    rw [chart_string_unit_col_succ]
    exact isWordLiftMap_liftWordProd M xfer roots conj keep positive d lxfer hpc hper R
      (chart_regular_unit_col_lift M xfer roots conj keep positive d lxfer hpc hper R hfl) ih

/-- A left-linear operator acts on a column by acting on its vector. -/
theorem chart_vecCol_mulVec {U V : List LO} {T : Matrix (LL V) (LL U) ℂ}
    (hT : ∀ z, T * Lf U z = Lf V z * T) (v : LL U → ℂ) :
    vc V (T *ᵥ v) = T * vc U v := by
  ext i j
  change (Lf V (Pi.single j.1 1) *ᵥ (T *ᵥ v)) i =
    (T *ᵥ (Lf U (Pi.single j.1 1) *ᵥ v)) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hT]

private theorem chart_cut_comm_left {U V : List LO} {e : Fin k → ℂ}
    (hc : RegAlgCentral (frobRegAlg R) e)
    {T : Matrix (LL V) (LL U) ℂ} (hT : T ∈ (clc e).maps U V) :
    ∀ z, T * Lf U z = Lf V z * T := by
  have hcomm (z) : Lf V e * Lf V z = Lf V z * Lf V e := by
    unfold wordLeft
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hc,
      leftMulR_rightMulR_comm_dual (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)]
  intro z
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    rw [Matrix.mul_assoc, hg.2.1 z, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  | zero => rw [Matrix.zero_mul, Matrix.mul_zero]
  | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
  | smul c x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]

/-- At a central cut, applying a map of the calculus to a vector with a lift column gives a cut column. -/
theorem chart_vecCol_mulVec_mem {U V : List LO} {e : Fin k → ℂ}
    (hc : RegAlgCentral (frobRegAlg R) e)
    {T : Matrix (LL V) (LL U) ℂ} (hT : T ∈ (clc e).maps U V)
    {v : LL U → ℂ} (hv : iw (vc U v)) :
    vc V (T *ᵥ v) ∈ (clc e).maps [] V := by
  rw [chart_vecCol_mulVec M xfer roots conj keep positive d lxfer hpc R
    (chart_cut_comm_left M xfer roots conj keep positive d lxfer hpc hper R hc hT)]
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    rw [Matrix.mul_assoc]
    exact Submodule.subset_span ⟨_, isWordLiftMap_mul M xfer roots conj keep positive d lxfer hpc hper R hv hg, rfl⟩
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

include hfl in
/-- Membership of the column of the projected string unit in the calculus at the cut. -/
theorem chart_string_unit_col_mem {e : Fin k → ℂ} (hc : RegAlgCentral (frobRegAlg R) e)
    (n : ℕ) (p : Fin n → Cs.X centreSortJ × Cs.X centreSortJ)
    (hP : StP e n p ∈ (clc e).maps (zw n) (zw n)) :
    vc (zw n) (StP e n p *ᵥ chartPure UN (Su (uF) n)) ∈ (clc e).maps [] (zw n) :=
  chart_vecCol_mulVec_mem M xfer roots conj keep positive d lxfer hpc hper R hc hP
    (chart_string_unit_col_lift M xfer roots conj keep positive d lxfer hpc hper R hfl n)

include hfl in
/-- The projected unit column for a numbered cut, with the map property of the projection supplied by the cut. -/
theorem chart_string_unit_col_mem_of_cut (O : OuterOpening (shoreFamily M)) {k₀ e : Fin k → ℂ}
    (he : IsNumberedCutUnder M xfer roots conj keep positive d lxfer
      (partCFamily M xfer roots conj keep positive d hpc) R O k₀ e)
    (n : ℕ) (p : Fin n → Cs.X centreSortJ × Cs.X centreSortJ) :
    vc (zw n) (StP e n p *ᵥ chartPure UN (Su (uF) n)) ∈ (clc e).maps [] (zw n) :=
  chart_string_unit_col_mem M xfer roots conj keep positive d lxfer hpc hper R hfl he.1.1 n p
    (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O
      ⟨he.1.1, he.2.2.1, he.2.1⟩ he.1 n p)

/-- Reading the projected column at the numbering unit gives the projected vector. -/
theorem chart_string_unit_col_read {e : Fin k → ℂ} (hc : RegAlgCentral (frobRegAlg R) e)
    (n : ℕ) (p : Fin n → Cs.X centreSortJ × Cs.X centreSortJ)
    (hP : StP e n p ∈ (clc e).maps (zw n) (zw n)) (u : (Z₀).L → ℂ) :
    mapUnitVec M xfer roots conj keep positive d lxfer hpc R
      (vc (zw n) (StP e n p *ᵥ chartPure UN (Su u n))) =
        StP e n p *ᵥ chartPure UN (Su u n) := by
  rw [chart_vecCol_mulVec M xfer roots conj keep positive d lxfer hpc R
    (chart_cut_comm_left M xfer roots conj keep positive d lxfer hpc hper R hc hP),
    mapUnitVec, ← Matrix.mulVec_mulVec]
  exact congrArg (fun v => StP e n p *ᵥ v)
    (chart_mapUnitVec_pure M xfer roots conj keep positive d lxfer hpc R (zw n) (Su u n))

end SymPlGH.Paper.Section15Steps
