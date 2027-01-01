module

public import SymPlGH.Paper.Section15PiecesChartCloseUnitAppend
public import SymPlGH.Paper.Section15PiecesChartDomainTransportOne
public import SymPlGH.Paper.Section15PiecesChartWordUnitPass

/-!
# Transport of the projected unit of a string

The raw unit passes the doubled wire. Moving the piece projection to the
output of that passage gives the same relation for the pieces. Composition
with the domain projection then transports the projected unit column.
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
private theorem chart_unit_natural {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W]
    (P : Matrix (Y × W) (W × Y) ℂ) (u : W → ℂ)
    (hu : ∀ w', ∑ w, u w • (Matrix.of fun y y' => P (y,w') (w,y')) = u w' • (1 : Matrix Y Y ℂ)) :
    let c := Matrix.of fun w (_ : Unit) => u w
    P * (c ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ c) * (Matrix.of fun (p : Y × Unit) (r : Unit × Y) => if p.1 = r.2 then 1 else 0) := by
  intro c
  ext ⟨y,w'⟩ ⟨⟨⟩,y'⟩
  have h := congrFun (congrFun (hu w') y) y'
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul] at h
  simp only [c, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, ite_mul, mul_ite, mul_one, mul_zero, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simpa only [mul_ite, mul_one, mul_zero, mul_comm] using h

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
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordLeft M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ
set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R
open SymPlGH.Evaluation.Odd.Codes
set_option quotPrecheck false in
set_option hygiene false in
local notation "VC" => vecCol M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "UN" => (frobRegAlg R).unit
set_option quotPrecheck false in
set_option hygiene false in
local notation "Raw" => fun (u : (Z₀).L → ℂ) (n : ℕ) => VC (zw n) (chartPure UN (Su u n))
set_option quotPrecheck false in
set_option hygiene false in
local notation "UnitCol" => fun (u : (Z₀).L → ℂ) (e : Fin k → ℂ) (n : ℕ) (p : Fin n → PA) =>
  VC (zw n) (DP e n p *ᵥ chartPure UN (Su u n))

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZUnit" => unitBundle M xfer roots conj keep positive d hpc

variable {fl : Matrix (Z₀).L (ZUnit).L ℂ}
    (hfl : IsLiftOf (ZUnit).base (Z₀).base (pairsUnit₀ d true (Z₀).X.incl) fl)

set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl y ()

local notation "DW" => strType q [false, true]
local notation "Wd" => wordL M xfer roots conj keep positive d hpc
local notation "PD" => PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R
local notation "WP" => liftWordPassDW M xfer roots conj keep positive d hpc
local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R
local notation "RC" => rightCut M xfer roots conj keep positive d lxfer hpc R
local notation "Idw" => (1 : Matrix DW DW ℂ)
local notation "CPd" => carriedPast M xfer roots conj keep positive d lxfer hpc R
  (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => fun (A B : List (LiftObj M xfer roots conj keep positive d hpc))
  (g : Matrix (Fin k × Wd B) (Fin k × Wd A) ℂ) => ∀ x : Cs.X pieceSort,
    datumPiecePass (PD B) x * (g ⊗ₖ Idw) = CPd g * datumPiecePass (PD A) x

/-- A physical map passed by the doubled wire passes the pieces beside the numbering. -/
theorem chart_physical_passes_pieces {A B : List (LiftObj M xfer roots conj keep positive d hpc)}
    (w : Matrix (Wd B) (Wd A) ℂ) (hw : WP B * (w ⊗ₖ Idw) = (Idw ⊗ₖ w) * WP A) :
    (PS) A B
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ w) := by
  intro x
  have hA : (PD A).ρ = WP A := wordDWPass_eq_liftWordPassDW _ _ _ _ _ _ _ _ _
  have hB : (PD B).ρ = WP B := wordDWPass_eq_liftWordPassDW _ _ _ _ _ _ _ _ _
  rw [datumPiecePass, datumPiecePass, (PD B).rel x, (PD A).rel x, hA, hB,
    Matrix.mul_assoc, liftStrandPass_mul_kron, hw, ← kron3_mul_liftStrandPass,
    carriedPast_kron, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one,
    (R.carrierPass_unitary _).1, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

include hfl in
/-- The uncut column of the lifted unit passes all pieces at every length. -/
theorem chart_close_unit_passes (n : ℕ) :
    (PS) [] (zw n) ((Raw) (uF) n) := by
  dsimp only
  rw [chart_vecCol_pure]
  apply chart_physical_passes_pieces
  exact chart_unit_natural (WP (zw n)) (Su (uF) n)
    (chartWord_unit_pass M xfer roots conj keep positive d hpc (uF)
      ((bundleUnit_passes M xfer roots conj keep positive d hpc lxfer Z₀ Z₀
        (chartUnit_F0 M xfer roots conj keep positive d hpc) fl hfl).2.1 [false, true]) n)

/-- A map passed by the piece may be precomposed before taking the cut. -/
theorem chart_oneRelW_precomp {A B T : List (LiftObj M xfer roots conj keep positive d hpc)}
    (x : Cs.X pieceSort) (e : Fin k → ℂ)
    {g : Matrix (Fin k × Wd B) (Fin k × Wd A) ℂ} {h h' : Matrix (Fin k × Wd T) (Fin k × Wd B) ℂ}
    (hl : g * WL A e = WL B e * g) (hp : (PS) A B g)
    (hr : OneRelW M xfer roots conj keep positive d lxfer hpc R x B T e h h') :
    OneRelW M xfer roots conj keep positive d lxfer hpc R x A T e (h * g) (h' * g) := by
  unfold OneRelW at hr ⊢
  have hcut : (g ⊗ₖ Idw) * (WL A e ⊗ₖ Idw) = (WL B e ⊗ₖ Idw) * (g ⊗ₖ Idw) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hl]
  unfold wordLeft at hcut
  have hm : (h * g) ⊗ₖ Idw = (h ⊗ₖ Idw) * (g ⊗ₖ Idw) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hm, carriedPast_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (g ⊗ₖ Idw),
    hcut, ← Matrix.mul_assoc, hr, Matrix.mul_assoc, ← hcut,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (datumPiecePass (PD B) x), hp x,
    ← Matrix.mul_assoc]

include hper hfl in
/-- The projected unit column of a word transports through a piece with matching cuts. -/
theorem chart_close_unit_relation_word (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort)
    {e f : Fin k → ℂ} (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (hcut : LC e (Pr x) = RC f (Pr x)) (n : ℕ) (p : Fin n → PA) :
    OneRelW M xfer roots conj keep positive d lxfer hpc R x [] (zw n) e
      ((UnitCol) (uF) e n p) ((UnitCol) (uF) f n p) := by
  have hg := chart_string_unit_col_lift M xfer roots conj keep positive d lxfer hpc hper R hfl n
  have hp := chart_close_unit_passes M xfer roots conj keep positive d lxfer hpc R hfl n
  rw [chart_close_unit_factor M xfer roots conj keep positive d lxfer hpc hper R O hc hC,
    chart_close_unit_factor M xfer roots conj keep positive d lxfer hpc hper R O hf hF]
  exact chart_oneRelW_precomp M xfer roots conj keep positive d lxfer hpc R x e (hg.2.1 e) hp
    (chart_domain_transport_one M xfer roots conj keep positive d lxfer hpc hper R O x hc hC hf hF hcut n p)

include hper hfl in
/-- Singleton version for a fixed pair of centre labels. -/
theorem chart_close_unit_relation (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort)
    {e f : Fin k → ℂ} (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (hcut : LC e (Pr x) = RC f (Pr x)) (i j : Cs.X centreSortJ) :
    OneRelW M xfer roots conj keep positive d lxfer hpc R x [] [Z₀] e
      ((UnitCol) (uF) e 1 (fun _ => (i, j))) ((UnitCol) (uF) f 1 (fun _ => (i, j))) :=
  chart_close_unit_relation_word M xfer roots conj keep positive d lxfer hpc hper R hfl O x
    hc hC hf hF hcut 1 (fun _ => (i, j))

end SymPlGH.Paper.Section15Steps
