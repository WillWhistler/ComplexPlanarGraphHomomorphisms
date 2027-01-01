module

public import SymPlGH.Paper.Section15PiecesT3_1572ProjChart
public import SymPlGH.Paper.Section15PiecesT3_1572ProjVector

/-!
# Lemma 15.76 (T3): a realisable projection on a string has a vector at a cut

For a string `T = xs` of pieces, a cut `e` (a central projection of `𝒩` in `𝒞`) at which the chart of `T` has the
physical laws of (T2e) on the product `𝖠_T` of the algebras of the letters, with `P` the orthogonal projection onto
`𝖠_T`, and a realisable projection `X` on `T` commuting with the two actions whose half-closed chart Gram of `T X T` is
a map of the lifts:

* `cutMap_of_stringProj`: **the cut `X_e = (L_e ⊗ 1) T X T` is the chart of a map of the calculus at `e` from the
  unit**, `P (L_e ⊗ 1)(c G)`, `G` the half-closed Gram and `c = ⟨one, one⟩ / tr((L_e ⊗ 1) T)`.

Paper: Lemma 15.76 (T3); Lemma 15.75 (T2e), *two spaces*.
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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "EL[" e ", " n "]" =>
  (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ))

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

include hper in
/-- **A realisable projection on a string has a vector at a cut** (Lemma 15.76 (T3); Lemma 15.75 (T2e), *two
spaces*): at a cut `e` of `𝒞` where the chart of the string `xs` has the physical laws of (T2e) with the unit `one`
and `P` is the orthogonal projection onto `𝖠_T`, for an operator `X` on the string commuting with the two actions whose
half-closed chart Gram of `T X T` is a map of the lifts, `X_e = (L_e ⊗ 1) T X T` is the chart of a map of the calculus
at `e` from the unit. -/
theorem cutMap_of_stringProj (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (xs : List (Cs.X pieceSort)) (pairs : Fin xs.length → Cs.X centreSortJ × Cs.X centreSortJ)
    (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw xs.length))
      (wordL M xfer roots conj keep positive d hpc (zw xs.length)) ℂ)
    (one : LL k (zw xs.length) → ℂ)
    (hL : ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R e xs pairs μ Sw one)
    (hP : Pr e xs.length pairs * Pr e xs.length pairs = Pr e xs.length pairs ∧
      (Pr e xs.length pairs)ᴴ = Pr e xs.length pairs)
    {X : Matrix (Fin k × (DWn) xs.length) (Fin k × (DWn) xs.length) ℂ}
    (hXl : ∀ z, (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)) * X =
      X * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)))
    (hXr : ∀ z, X * numRightString M xfer roots conj keep positive d lxfer hpc R xs.length z =
      numRightString M xfer roots conj keep positive d lxfer hpc R xs.length z * X)
    (hG : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      (stringHalfGram M xfer roots conj keep positive d hpc xs.length (PS xs * X * PS xs))) :
    ∃ h ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw xs.length),
      pieceStringChart M xfer roots conj keep positive d lxfer hpc R e xs
          (mapUnitVec M xfer roots conj keep positive d lxfer hpc R h) =
        EL[e, xs.length] * PS xs * X * PS xs := by
  refine ⟨_, stringDomainProj_cut_mem M xfer roots conj keep positive d lxfer hpc hper R O hc hC xs.length pairs hG
    (star one ⬝ᵥ one / Matrix.trace (EL[e, xs.length] * PS xs)), ?_⟩
  exact stringOpMap_cut_chart_of M xfer roots conj keep positive d lxfer hpc hper R O hc hC xs pairs μ Sw one hL hP X
    (hXl e) hXr (stringOpMap_cut_eq M xfer roots conj keep positive d lxfer hpc R xs hc.1 hXl hXr).symm

/-- **The cut of the projection of a system of arcs** (Lemma 15.76): for `a` on `T_I` with `T_I a = a`,
`(L_ẽ ⊗ 1) a (L_ẽ ⊗ 1)`-linear on the left (`(L_z ⊗ 1) a = a (L_z ⊗ 1)`) and `aᴴ a = ϰ (L_ẽ ⊗ 1)`, the cut
`(L_ẽ ⊗ 1) T_I (ϰ⁻¹ a aᴴ) T_I` is `ϰ⁻¹ a aᴴ`. -/
theorem arcProj_cut_eq (et : Fin k → ℂ) (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R et)
    (TI : List (Cs.X pieceSort))
    {a : Matrix (Fin k × (DWn) TI.length) (Fin k × (DWn) 0) ℂ} (hΘ : PS TI * a = a)
    (hal : ∀ z, (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) TI.length) ((DWn) TI.length) ℂ)) * a =
      a * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)))
    {κ : ℂ} (hκ : κ ≠ 0) (haa : aᴴ * a = κ • (leftMulR (frobRegAlg R) et ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ))) :
    EL[et, TI.length] * PS TI * (κ⁻¹ • (a * aᴴ)) * PS TI = κ⁻¹ • (a * aᴴ) := by
  set E0 := leftMulR (frobRegAlg R) et ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ) with hE0
  have hEh : E0ᴴ = E0 := by
    rw [hE0, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, hc.2.2]
  have hEi : E0 * E0 = E0 := by
    rw [hE0, ← Matrix.mul_kronecker_mul, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hc.2.1, Matrix.one_mul]
  -- `a = a E0`: the defect `a - a E0` has zero Gram
  have haE : a * E0 = a := by
    have hd : (a - a * E0)ᴴ * (a - a * E0) = 0 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hEh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [← Matrix.mul_assoc]
      rw [haa, Matrix.smul_mul, Matrix.mul_assoc E0 aᴴ a, haa, Matrix.mul_smul, Matrix.smul_mul, hEi, hEi]
      simp
    exact (sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hd)).symm
  have hEa : EL[et, TI.length] * a = a := by rw [hal, ← hE0, haE]
  have hTh := chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R TI
  have haT : aᴴ * PS TI = aᴴ := by
    have := congrArg Matrix.conjTranspose hΘ
    rwa [Matrix.conjTranspose_mul, hTh] at this
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [← Matrix.mul_assoc _ a aᴴ, Matrix.mul_assoc _ (PS TI) a, hΘ, hEa, Matrix.mul_assoc a aᴴ, haT]

include hper in
/-- **The projection of a system of arcs is the chart of a map of the calculus** (Lemma 15.76): if `ϰ⁻¹ a aᴴ` on
`T_I` has a vector at the cut `ẽ` (`cutMap_of_stringProj`), that vector has the chart `ϰ⁻¹ a aᴴ`. -/
theorem arc_vec_of_conv (et : Fin k → ℂ) (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R et)
    (TI : List (Cs.X pieceSort))
    {a : Matrix (Fin k × (DWn) TI.length) (Fin k × (DWn) 0) ℂ} (hΘ : PS TI * a = a)
    (hal : ∀ z, (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) TI.length) ((DWn) TI.length) ℂ)) * a =
      a * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)))
    {κ : ℂ} (hκ : κ ≠ 0) (haa : aᴴ * a = κ • (leftMulR (frobRegAlg R) et ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)))
    (hconv : ∃ h ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R et).maps [] (zw TI.length),
      pieceStringChart M xfer roots conj keep positive d lxfer hpc R et TI
          (mapUnitVec M xfer roots conj keep positive d lxfer hpc R h) =
        EL[et, TI.length] * PS TI * (κ⁻¹ • (a * aᴴ)) * PS TI) :
    ∃ bz ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R et).maps [] (zw TI.length),
      pieceStringChart M xfer roots conj keep positive d lxfer hpc R et TI
          (mapUnitVec M xfer roots conj keep positive d lxfer hpc R bz) = κ⁻¹ • (a * aᴴ) := by
  obtain ⟨h, hh, hch⟩ := hconv
  exact ⟨h, hh, hch.trans (arcProj_cut_eq M xfer roots conj keep positive d lxfer hpc R et hc TI hΘ hal hκ haa)⟩

end SymPlGH.Paper.Section15Steps
