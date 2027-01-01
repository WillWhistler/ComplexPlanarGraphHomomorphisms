module

public import SymPlGH.Paper.Section15Lemma1576ArcFacts
public import SymPlGH.Paper.Section15StarReadingTrace
public import SymPlGH.Paper.Section15RankOneProjection

/-!
# Lemma 15.76: the vector of the arcs and the insertion of the arcs cut by `ẽ`

* `arcVector_rankOne`: at a cut `c ≤ k`, in a reading keeping adjoints and reading the trace of the charts, the
  vector of `E_arc` at `c` has the matrix `φφ^*` for a unit vector `φ` of definite parity;
* `insM_cut_eq`: inserting the arcs cut by `f` on the left, `(L_f ⊗ 1) arc`, into an operator `(L_e ⊗ 1) T X T` of the
  string `T₁ T₂` cut by `e`, is inserting the arcs, when `(L_e ⊗ 1) T₁ = T₁ ρ(f)`.

Paper: Lemma 15.76.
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
local notation "JL" => jointLegCarrier lxfer Wc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LNR" => LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc



set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Nr" => numRightString M xfer roots conj keep positive d lxfer hpc R


set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uv" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "StP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option maxHeartbeats 1600000 in
include positive in
/-- **The matrix of `E_arc` at a cut is `φφ^*`** (Lemma 15.76, the scalar and the vector of the arcs): at a central
cut `c ≤ k` in `𝒞`, for signed coordinates `ω` at `c` carrying a reading of the algebra of `T_I` that keeps adjoints
and reads the trace of the charts, the operator `E_arc` of the kind of (T2e) has a vector `b` at `c`, an idempotent and
its own adjoint of trace one; its matrix is `φφ^*` for a unit vector `φ` of definite parity. -/
theorem arcVector_rankOne (O : OuterOpening (shoreFamily M)) {Sc : (Fin k → ℂ) → Prop}
    (hSc : ∀ w, Sc w → RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R w)
    {TI : List (Cs.X pieceSort)}
    {a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ}
    (ha : ArcSystemM (cP) (pieceProj M xfer roots conj keep positive d lxfer hpc R) Sc (frobRegAlg R) TI a)
    (hfix : Ps TI * a = a) {ϰ : ℝ} (hϰ : ϰ ≠ 0) {kk : Fin k → ℂ}
    (haa : aᴴ * a = (ϰ : ℂ) • (leftMulR (frobRegAlg R) kk ⊗ₖ
      (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)))
    (hcut : a * (leftMulR (frobRegAlg R) kk ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)) = a)
    {c : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R c)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O c)
    (hck : regAlgProd (frobRegAlg R) c kk = c) (htrc : (leftMulR (frobRegAlg R) c).trace ≠ 0)
    (ω : CutSignedCoords (CL c))
    (hSR : StarReadingTrace M xfer roots conj keep positive d lxfer hpc hper R c ω TI) :
    ∃ (pairs : Fin TI.length → Cs.X centreSortJ × Cs.X centreSortJ)
      (μ : Matrix (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L
        ((zeroAlgPairBundle M xfer roots conj keep positive d hpc).L × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L) ℂ)
      (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw TI.length))
        (wordL M xfer roots conj keep positive d hpc (zw TI.length)) ℂ)
      (one : liftL M xfer roots conj keep positive d hpc k (zw TI.length) → ℂ)
      (m : Matrix (liftL M xfer roots conj keep positive d hpc k (zw TI.length))
        (liftL M xfer roots conj keep positive d hpc k (zw TI.length ++ zw TI.length)) ℂ)
      (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
      (Ξ : (ω.S (zw TI.length) → ℂ) →ₗ[ℂ] Matrix S S ℂ),
      ReadingLawsStar M xfer roots conj keep positive d lxfer hpc hper R c ω TI pairs μ Sw one m S par Ξ ∧
      ∃ b ∈ (CL c).maps [] (zw TI.length),
        StP c TI.length pairs * b = b ∧
        Ch c TI (Uv b) = (leftMulR (frobRegAlg R) c ⊗ₖ (1 : Matrix (strType q (doubledWord TI.length))
          (strType q (doubledWord TI.length)) ℂ)) * Ps TI * (((ϰ : ℂ))⁻¹ • (a * aᴴ)) * Ps TI ∧
        ∃ φ : S → ℂ, star φ ⬝ᵥ φ = 1 ∧ (∃ a' : ZMod 2, ∀ s, φ s ≠ 0 → par s = a') ∧
          Ξ (stringColOf (ω.ω [] (zw TI.length) b)) = Matrix.vecMulVec φ (star φ) := by
  obtain ⟨p, μ, Sw, one, m, S, i, j, par, Ξ, hstar, hP, hfac, htr⟩ := hSR
  set E := ((ϰ : ℂ))⁻¹ • (a * aᴴ) with hEdef
  set Lc := leftMulR (frobRegAlg R) c ⊗ₖ (1 : Matrix (strType q (doubledWord TI.length))
    (strType q (doubledWord TI.length)) ℂ) with hLc
  have hEop := arcProj_stringLiftOp M xfer roots conj keep positive d lxfer hpc hper R hSc ha hϰ haa hcut O
  obtain ⟨b, hb, hPb, hchb⟩ := hstar.2.2 (Lc * Ps TI * E * Ps TI) ⟨E, Submodule.subset_span hEop, rfl⟩
  refine ⟨p, μ, Sw, one, m, S, i, j, par, Ξ, hstar, b, hb, hPb, hchb, ?_⟩
  have hPsE : Ps TI * E = E := by rw [hEdef, Matrix.mul_smul, ← Matrix.mul_assoc, hfix]
  have haP : aᴴ * Ps TI = aᴴ := by
    rw [← chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R TI, ← Matrix.conjTranspose_mul, hfix]
  have hEPs : E * Ps TI = E := by rw [hEdef, Matrix.smul_mul, Matrix.mul_assoc, haP]
  have hK : Lc * Ps TI * E * Ps TI = Lc * E := by rw [Matrix.mul_assoc Lc, hPsE, Matrix.mul_assoc, hEPs]
  have hLh : Lcᴴ = Lc := chart_string_cut_herm M xfer roots conj keep positive d lxfer hpc R hc TI
  have hLL : Lc * Lc = Lc := by
    rw [hLc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← leftMulR_regAlgProd (frobRegAlg R) (frobRegAlg_assoc R), hc.2.1]
  have hLE : Lc * E = E * Lc := arcProj_left M xfer roots conj keep positive d lxfer hpc hper R hSc ha c
  have hEE := arcProjection_idem M xfer roots conj keep positive d lxfer hpc R hϰ haa hcut
  have hEh : Eᴴ = E := by
    rw [hEdef, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, star_inv₀,
      Complex.star_def, Complex.conj_ofReal]
  have hKh : (Lc * E)ᴴ = Lc * E := by rw [Matrix.conjTranspose_mul, hEh, hLh, hLE]
  have hKK : Lc * E * (Lc * E) = Lc * E := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc E, ← hLE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hLL, Matrix.mul_assoc, hEE]
  have hchb' : Ch c TI (Uv b) = Lc * E := hchb.trans hK
  -- self-adjoint
  have hh : (Ξ (stringColOf (ω.ω [] (zw TI.length) b)))ᴴ = Ξ (stringColOf (ω.ω [] (zw TI.length) b)) :=
    (hstar.2.1 b hb hPb b hb hPb (by rw [hchb', hKh])).symm
  -- idempotent
  obtain ⟨y, hy, hPy, hchy, hΞy⟩ := readingLaws_product M xfer roots conj keep positive d lxfer hpc hper R O c hc hC ω TI p
    μ Sw one m S par Ξ hstar.1 hP b hb hPb b hb hPb
  obtain ⟨-, -, -, -, -, hinj, -, -, -, -, -, -, hpar, -, -⟩ := hstar.1
  have hyb : y = b := by
    have hmy := chart_close_mapUnit_mem M xfer roots conj keep positive d lxfer hpc R hPy
    have hmb := chart_close_mapUnit_mem M xfer roots conj keep positive d lxfer hpc R hPb
    have e1 : Uv y = Uv b := hinj hmy hmb (by rw [hchy, hchb', hKK])
    rw [← vecCol_mapUnitVec_of_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R hc.1 hy, e1,
      vecCol_mapUnitVec_of_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R hc.1 hb]
  rw [hyb] at hΞy
  -- trace one
  have htrK : (Lc * E).trace = (leftMulR (frobRegAlg R) c).trace := by
    have hϰ' : (ϰ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϰ
    rw [hEdef, Matrix.mul_smul, Matrix.trace_smul, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      arc_adj_leftLin M xfer roots conj keep positive d lxfer hpc hper R hSc ha c, Matrix.mul_assoc, haa,
      Matrix.mul_smul, Matrix.trace_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← leftMulR_regAlgProd (frobRegAlg R) (frobRegAlg_assoc R), hck, Matrix.trace_kronecker, Matrix.trace_one]
    have hcard : (Fintype.card (strType q (doubledWord 0)) : ℂ) = 1 := by
      rw [show Fintype.card (strType q (doubledWord 0)) = 1 from rfl]; simp
    rw [hcard, mul_one, smul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hϰ', one_mul]
  have ht : (Ξ (stringColOf (ω.ω [] (zw TI.length) b))).trace = 1 := by
    have h := htr b hb hPb
    rw [hchb', htrK] at h
    exact mul_left_cancel₀ htrc (h.trans (mul_one _).symm)
  -- the parity
  have hev := omega_col_even ω (fun s => omega_nil_par M xfer roots conj keep positive d lxfer hpc hper R c ω s) hb
  have hev' : parityOpS (ω.par (zw TI.length)) *ᵥ stringColOf (ω.ω [] (zw TI.length) b) =
      stringColOf (ω.ω [] (zw TI.length) b) := by
    rw [hev]; simp [zSign]
  have hpb : parityOpS par * Ξ (stringColOf (ω.ω [] (zw TI.length) b)) * parityOpS par =
      Ξ (stringColOf (ω.ω [] (zw TI.length) b)) := by
    rw [← hpar, hev']
  exact rankOne_of_proj_trace_one par _ hh hΞy.symm ht hpb

set_option maxHeartbeats 1600000 in
/-- **Inserting the arcs cut by `f` is inserting the arcs**, into an operator `(L_e ⊗ 1) T X T` of the string
`T₁ T₂` cut by `e` (Lemma 15.76): when `(L_e ⊗ 1) T₁ = T₁ ρ(f)`, the cut by `f` at the junction fixes the operator
from both sides. -/
theorem insM_cut_eq (T₁ TI T₂ : List (Cs.X pieceSort))
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ)
    (hLa : ∀ x, (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix (strType q (doubledWord TI.length))
      (strType q (doubledWord TI.length)) ℂ)) * a =
      a * (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)))
    {e f : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hf : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R f)
    (hjun : (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord T₁.length))
      (strType q (doubledWord T₁.length)) ℂ)) * Ps T₁ = Ps T₁ * Nr T₁.length f)
    (X : Matrix (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) ℂ)
    (hXl : ∀ z, (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord (T₁ ++ T₂).length))
      (strType q (doubledWord (T₁ ++ T₂).length)) ℂ)) * X = X * (leftMulR (frobRegAlg R) z ⊗ₖ
        (1 : Matrix (strType q (doubledWord (T₁ ++ T₂).length)) (strType q (doubledWord (T₁ ++ T₂).length)) ℂ))) :
    insM (cP) T₁ TI T₂ ((leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix (strType q (doubledWord TI.length))
        (strType q (doubledWord TI.length)) ℂ)) * a)
      ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord (T₁ ++ T₂).length))
        (strType q (doubledWord (T₁ ++ T₂).length)) ℂ)) * Ps (T₁ ++ T₂) * X * Ps (T₁ ++ T₂)) =
    insM (cP) T₁ TI T₂ a
      ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord (T₁ ++ T₂).length))
        (strType q (doubledWord (T₁ ++ T₂).length)) ℂ)) * Ps (T₁ ++ T₂) * X * Ps (T₁ ++ T₂)) := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  set Q : Matrix (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) ℂ :=
    placeBetween (cP) T₁ [] [] T₂
      (leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)) with hQ
  have hJ : insJM (cP) T₁ TI T₂ ((leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix (strType q (doubledWord TI.length))
        (strType q (doubledWord TI.length)) ℂ)) * a) = insJM (cP) T₁ TI T₂ a * Q := by
    rw [hLa f]
    exact (placeBetween_mul hc.2 T₁ TI [] [] T₂ a _).symm
  have hQh : Qᴴ = Q := by
    rw [hQ, placeBetween_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      frobRegAlg_leftMulR_adj, hf.2.2]
  set Le : Matrix (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) ℂ :=
    leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord (T₁ ++ T₂).length))
      (strType q (doubledWord (T₁ ++ T₂).length)) ℂ) with hLe
  set Pt := Ps (T₁ ++ T₂) with hPt
  have hjc : Q * (Le * Pt) = Le * Pt := junction_cut M xfer roots conj keep positive d lxfer hpc R T₁ T₂ hf.1 hf.2.1 hjun
  have hLP : Le * Pt = Pt * Le := (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R (T₁ ++ T₂) e).symm
  have hLPh : (Le * Pt)ᴴ = Le * Pt := by
    rw [Matrix.conjTranspose_mul, hPt, chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R,
      hLe, chart_string_cut_herm M xfer roots conj keep positive d lxfer hpc R he (T₁ ++ T₂), ← hLe, ← hPt, hLP]
  have hLPQ : Le * Pt * Q = Le * Pt := by
    have h := congrArg Matrix.conjTranspose hjc
    rw [Matrix.conjTranspose_mul, hQh, hLPh] at h
    exact h
  have hLL : Le * Le = Le := by
    rw [hLe, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← leftMulR_regAlgProd (frobRegAlg R) (frobRegAlg_assoc R), he.2.1]
  have h1' : ∀ N : Matrix (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) ℂ,
      X * (Le * N) = Le * (X * N) := fun N => by rw [← Matrix.mul_assoc, ← hXl e, Matrix.mul_assoc]
  have h2' : ∀ N : Matrix (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) ℂ,
      Pt * (Le * N) = Le * (Pt * N) := fun N => by rw [← Matrix.mul_assoc, ← hLP, Matrix.mul_assoc]
  have hLL' : ∀ N : Matrix (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) ℂ,
      Le * (Le * N) = Le * N := fun N => by rw [← Matrix.mul_assoc, hLL]
  have hY : Le * Pt * X * Pt = Le * Pt * X * (Le * Pt) := by
    simp only [Matrix.mul_assoc]
    rw [h1', h2', hLL']
  have hQY : Q * (Le * Pt * X * Pt) = Le * Pt * X * Pt := by
    rw [show Le * Pt * X * Pt = Le * Pt * (X * Pt) by simp only [Matrix.mul_assoc], ← Matrix.mul_assoc, hjc]
  have hYQ : Le * Pt * X * Pt * Q = Le * Pt * X * Pt := by
    rw [hY, Matrix.mul_assoc (Le * Pt * X), hLPQ]
  unfold insM
  rw [hJ, Matrix.conjTranspose_mul, hQh]
  calc insJM (cP) T₁ TI T₂ a * Q * (Le * Pt * X * Pt) * (Q * (insJM (cP) T₁ TI T₂ a)ᴴ)
      = insJM (cP) T₁ TI T₂ a * (Q * (Le * Pt * X * Pt)) * Q * (insJM (cP) T₁ TI T₂ a)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = insJM (cP) T₁ TI T₂ a * (Le * Pt * X * Pt * Q) * (insJM (cP) T₁ TI T₂ a)ᴴ := by
        rw [hQY]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hYQ]

end SymPlGH.Paper.Section15Steps
