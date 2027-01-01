module

public import SymPlGH.Paper.Section15SameKindCloseLeft
public import SymPlGH.Paper.Section15PiecesChartClosePath
public import SymPlGH.Paper.Section15PiecesChartStringIdem

/-!
# Lemma 15.75 (T2e): the closure of the letters of `T₁` from the left leaves an operator of the kind

For `T = T₁ T′` and the cuts `e`, `ẽ = f` joined by a path along `T₁` (at each letter `x` a central projection `g` with
`eG_x = G_x g`), the closure of the letters of `T₁` from the left of an operator of the kind of (T2e) on `eT`, the cut
`(L_e ⊗ 1) T K₀ T` of a combination `K₀` of maps of the lifts, is an operator of the kind on `ẽT′`.

* `closeLeft_mem_span`: the closure of the first letter maps the combinations of maps of the lifts into the
  combinations of maps of the lifts;
* `cutKindOp_closeLeft_one`: **the closure of one letter**: the cut `e` passes the piece as the cut `g` on its right,
  and the closure leaves the cut by `g` of the projection of the rest of the string around a combination of maps of the
  lifts;
* `cutKindOp_closeLeftStr`: **the closure of the letters of `T₁` from the left leaves an operator of the kind**.

Paper: Lemma 15.75 (T2e), *closures in any order*, *the closure from the left*.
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
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SLO" => StringLiftOp M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Nr" => numRightString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cZ" Z:max => R.carrierPass (bundleJointCarrier lxfer Wc Z)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρS" Z:max n:max => bundlePassB M xfer roots conj keep positive d Z (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "AD" => afterDoubled M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

/-- **The closure of the first letter maps the combinations of maps of the lifts into the combinations of maps of
the lifts.** -/
theorem closeLeft_mem_span (m : ℕ) {Y : Matrix (Fin k × (DWn) (m + 1)) (Fin k × (DWn) (m + 1)) ℂ}
    (hY : Y ∈ Submodule.span ℂ {X | SLO (m + 1) X}) :
    closeLeftBeside (R.carrierPass V₀) (Y.submatrix (doubledSplit m).symm (doubledSplit m).symm) ∈
      Submodule.span ℂ {X | SLO m X} := by
  induction hY using Submodule.span_induction with
  | mem X hX => exact Submodule.subset_span (stringLiftOp_closeLeft M xfer roots conj keep positive d lxfer hpc hper R m hX)
  | zero =>
    have h0 : closeLeftBeside (R.carrierPass V₀)
        ((0 : Matrix (Fin k × (DWn) (m + 1)) (Fin k × (DWn) (m + 1)) ℂ).submatrix (doubledSplit m).symm
          (doubledSplit m).symm) = 0 := by
      ext a b
      simp [closeLeftBeside]
    rw [h0]
    exact Submodule.zero_mem _
  | add X X' _ _ h h' =>
    rw [show (X + X').submatrix (doubledSplit m).symm (doubledSplit m).symm =
      X.submatrix (doubledSplit m).symm (doubledSplit m).symm + X'.submatrix (doubledSplit m).symm (doubledSplit m).symm
      from rfl, closeLeftBeside_add]
    exact Submodule.add_mem _ h h'
  | smul a X _ h =>
    rw [show (a • X).submatrix (doubledSplit m).symm (doubledSplit m).symm =
      a • X.submatrix (doubledSplit m).symm (doubledSplit m).symm from rfl, closeLeftBeside_smul]
    exact Submodule.smul_mem _ a h

set_option maxHeartbeats 800000 in
/-- **The closure of one letter from the left leaves an operator of the kind** (Lemma 15.75 (T2e), *the closure from
the left*): for a letter `x` with `eG_x = G_x g`, `g` a central projection, the closure of the first doubled wire of
`(L_e ⊗ 1) T K₀ T`, `T = x zs`, is `(L_g ⊗ 1) T′ K₀′ T′`, `T′ = zs`, with `K₀′` the closure of `T K₀ T`: the cut passes
the piece as the right action of `g`, which passes the closure as the left action of the central `g`; the projection of
the rest of the string placed after the doubled wire passes the closure. -/
theorem cutKindOp_closeLeft_one (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) (zs : List (Cs.X pieceSort))
    {e g : Fin k → ℂ} (hg : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R g)
    (hLR : leftCut M xfer roots conj keep positive d lxfer hpc R e (GG x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R g (GG x))
    {K₀ : Matrix (Fin k × (DWn) (x :: zs).length) (Fin k × (DWn) (x :: zs).length) ℂ}
    (hK₀ : K₀ ∈ Submodule.span ℂ {X | SLO (x :: zs).length X}) :
    CutKindOp M xfer roots conj keep positive d lxfer hpc hper R g zs
      (closeLeftBeside (R.carrierPass V₀)
        (((LA e ⊗ₖ (1 : Matrix ((DWn) (x :: zs).length) ((DWn) (x :: zs).length) ℂ)) * PS (x :: zs) * K₀ *
          PS (x :: zs)).submatrix (doubledSplit zs.length).symm (doubledSplit zs.length).symm)) := by
  set n := zs.length with hn
  set c := R.carrierPass V₀ with hcdef
  have hcu := R.carrierPass_unitary V₀
  set P := PS zs with hP
  set G := GG x with hG
  set A := AD P with hA
  set Q := (G ⊗ₖ (1 : Matrix ((DWn) n) ((DWn) n) ℂ)) * A with hQ
  have hQc : (G ⊗ₖ (1 : Matrix ((DWn) n) ((DWn) n) ℂ)) * A = A * (G ⊗ₖ (1 : Matrix ((DWn) n) ((DWn) n) ℂ)) :=
    chart_afterDoubled_comm M xfer roots conj keep positive d lxfer hpc R G
      (pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x) P
      (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R zs)
  have hAA : A * A = A := by
    have h := carriedPast_mul M xfer roots conj keep positive d lxfer hpc R V₀ P P
    rw [chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R zs] at h
    exact h.symm
  have hAQ : A * Q = Q := by
    rw [hQ, ← Matrix.mul_assoc, ← hQc, Matrix.mul_assoc, hAA]
  have hQA : Q * A = Q := by
    rw [hQ, Matrix.mul_assoc, hAA]
  have hm : ∀ X Y : Matrix (Fin k × (DWn) (n + 1)) (Fin k × (DWn) (n + 1)) ℂ,
      (X * Y).submatrix (doubledSplit n).symm (doubledSplit n).symm =
        X.submatrix (doubledSplit n).symm (doubledSplit n).symm * Y.submatrix (doubledSplit n).symm (doubledSplit n).symm :=
    fun X Y => (Matrix.submatrix_mul_equiv X Y _ (doubledSplit n).symm _).symm
  have hQs : (PS (x :: zs)).submatrix (doubledSplit n).symm (doubledSplit n).symm = Q := by
    change (Q.submatrix (doubledSplit n) (doubledSplit n)).submatrix (doubledSplit n).symm (doubledSplit n).symm = Q
    rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  have hL : (LA e ⊗ₖ (1 : Matrix ((DWn) (n + 1)) ((DWn) (n + 1)) ℂ)).submatrix (doubledSplit n).symm
      (doubledSplit n).symm = numLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ
        (1 : Matrix ((DWn) n) ((DWn) n) ℂ) := by
    rw [kron_one_doubledSplit (q := q) n (LA e), Matrix.submatrix_submatrix, Equiv.self_comp_symm,
      Matrix.submatrix_id_id]
    rfl
  have hLQ : (numLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ (1 : Matrix ((DWn) n) ((DWn) n) ℂ)) * Q =
      (numRight M xfer roots conj keep positive d lxfer hpc R g ⊗ₖ (1 : Matrix ((DWn) n) ((DWn) n) ℂ)) * Q := by
    rw [hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
    have h1 : numLeft M xfer roots conj keep positive d lxfer hpc R e * G =
        numRight M xfer roots conj keep positive d lxfer hpc R g * G := by
      change leftCut M xfer roots conj keep positive d lxfer hpc R e (GG x) = _
      rw [hLR]
      exact pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x g
    rw [h1]
  set Kd := K₀.submatrix (doubledSplit n).symm (doubledSplit n).symm with hKd
  set Zm := Q * Kd * Q with hZm
  have hsplit : ((LA e ⊗ₖ (1 : Matrix ((DWn) (x :: zs).length) ((DWn) (x :: zs).length) ℂ)) * PS (x :: zs) * K₀ *
      PS (x :: zs)).submatrix (doubledSplit n).symm (doubledSplit n).symm =
      (numRight M xfer roots conj keep positive d lxfer hpc R g ⊗ₖ (1 : Matrix ((DWn) n) ((DWn) n) ℂ)) * Zm := by
    rw [hm, hm, hm, hL, hQs, hLQ, hZm]
    simp only [Matrix.mul_assoc]
    rfl
  have hZA : Zm = A * Zm * A := by
    rw [hZm, ← Matrix.mul_assoc A, ← Matrix.mul_assoc A, hAQ, Matrix.mul_assoc (Q * Kd) Q A, hQA]
  have hZ : closeLeftBeside c Zm = P * closeLeftBeside c Zm * P := by
    have h1 := closeLeftBeside_mul_after c hcu.2 (A * Zm) P
    have h2 := closeLeftBeside_after_mul c hcu.2 Zm P
    change closeLeftBeside c (A * Zm * A) = _ at h1
    change closeLeftBeside c (A * Zm) = _ at h2
    conv_lhs => rw [hZA]
    rw [h1, h2]
  have hmem : closeLeftBeside c Zm ∈ Submodule.span ℂ {X | SLO n X} := by
    have hPS : PS (x :: zs) ∈ Submodule.span ℂ {X | SLO (x :: zs).length X} :=
      Submodule.subset_span (stringLiftOp_pieceString M xfer roots conj keep positive d lxfer hpc hper R O (x :: zs))
    have h := span_stringLiftOp_mul M xfer roots conj keep positive d lxfer hpc hper R
      (span_stringLiftOp_mul M xfer roots conj keep positive d lxfer hpc hper R hPS hK₀) hPS
    have e : Zm = (PS (x :: zs) * K₀ * PS (x :: zs)).submatrix (doubledSplit n).symm (doubledSplit n).symm := by
      rw [hm, hm, hQs]
    rw [e]
    exact closeLeft_mem_span M xfer roots conj keep positive d lxfer hpc hper R n h
  refine ⟨closeLeftBeside c Zm, hmem, ?_⟩
  conv_lhs => rw [hsplit, closeLeftBeside_numRight_mul, ← hg.1, hZ]
  simp only [Matrix.mul_assoc]
  rfl

/-- **The closure of the letters of `T₁` from the left leaves an operator of the kind** (Lemma 15.75 (T2e)): along a
path from the cut `e` to the cut `ẽ = f` through the letters of `T₁ = xs`, the closure of the letters of `T₁` from the
left of an operator of the kind on `eT`, `T = T₁ T′`, is an operator of the kind on `ẽT′`. -/
theorem cutKindOp_closeLeftStr (O : OuterOpening (shoreFamily M)) (ys : List (Cs.X pieceSort)) :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ)
      (p : Fin xs.length → Cs.X centreSortJ × Cs.X centreSortJ),
      ChartClosePath M xfer roots conj keep positive d lxfer hpc R O xs e f p →
      ∀ K, CutKindOp M xfer roots conj keep positive d lxfer hpc hper R e (xs ++ ys) K →
        CutKindOp M xfer roots conj keep positive d lxfer hpc hper R f ys
          (closeLeftStr M xfer roots conj keep positive d lxfer hpc R ys xs K)
  | [], e, f, p, h, K, hK => by
    have h' : f = e := h
    subst h'
    exact hK
  | x :: xs, e, f, p, h, K, hK => by
    obtain ⟨g, hg, -, hLR, -, -, -, -, -, -, hrest⟩ := h
    obtain ⟨K₀, hK₀, rfl⟩ := hK
    exact cutKindOp_closeLeftStr O ys xs g f _ hrest _
      (cutKindOp_closeLeft_one M xfer roots conj keep positive d lxfer hpc hper R O x (xs ++ ys) hg hLR hK₀)

end SymPlGH.Paper.Section15Steps
