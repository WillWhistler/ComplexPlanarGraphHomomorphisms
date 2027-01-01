module

public import SymPlGH.Paper.Section15PiecesPrintedFamily
public import SymPlGH.Paper.Section15PiecesPartialTraceCentral
public import SymPlGH.Paper.Section15PiecesPartialTraceLeft
public import SymPlGH.Paper.Section15PiecesChart1572
public import SymPlGH.Paper.Section15BundlesKeptMates
public import SymPlGH.Paper.Section15PiecesPassEquiv
public import SymPlGH.Paper.Section15PiecesGram
public import SymPlGH.Paper.Section15BundlesLabelsActNatural

/-!
# The two partial traces of a piece at the family of Lemma 15.67(a)

The closure of an operator on `𝒩 ⊗ Vᵛ V` from the right is its partial trace over the doubled wire, a map of `𝒩` to
itself (`ptrR`); its closure from the left is the partial trace over the doubled wire of the operator carried to
`Vᵛ V ⊗ 𝒩` by the passage `c` of `𝒩` through the doubled wire (`ptrL (c G cᴴ)`).

* `eq_leftMulR_of_comm_rightMulR`, `central_of_comm_both`: a map of a regular algebra that commutes with the right
  multiplications is a left multiplication, by a central element if it commutes with the left multiplications too.
* `isLeftEndProj_of_ptrR`: if the closure from the right of a projection `G` is `ξ L_w`, with `w` a central projection
  and `ξ ≠ 0`, then `w` is the left end projection of `G`;
* `isRightEndProj_of_ptrL`: if the closure from the left is `ξ L_w`, then `w` is the right end projection of `G`.

Paper: Lemma 15.72 (the left and the right weight of a piece); Lemma 15.17(b), Step 6 (the partial traces).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

local notation "trR" => SymPlGH.Evaluation.Odd.Codes.ptrR
local notation "trL" => SymPlGH.Evaluation.Odd.Codes.ptrL

/-! ### Partial traces against tensor factors -/

section PartialTraces

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem codes_ptrR_kron_one_mul (A : Matrix X X ℂ) (M : Matrix (X × Y) (X × Y) ℂ) :
    trR ((A ⊗ₖ (1 : Matrix Y Y ℂ)) * M) = A * trR M := by
  ext a b
  simp only [SymPlGH.Evaluation.Odd.Codes.ptrR, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  exact Finset.sum_comm

theorem codes_ptrR_mul_kron_one (A : Matrix X X ℂ) (M : Matrix (X × Y) (X × Y) ℂ) :
    trR (M * (A ⊗ₖ (1 : Matrix Y Y ℂ))) = trR M * A := by
  ext a b
  simp only [SymPlGH.Evaluation.Odd.Codes.ptrR, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul]
  exact Finset.sum_comm

theorem codes_ptrL_one_kron_mul (A : Matrix X X ℂ) (M : Matrix (Y × X) (Y × X) ℂ) :
    trL (((1 : Matrix Y Y ℂ) ⊗ₖ A) * M) = A * trL M := by
  exact ptrL_one_kron_mul A M

theorem codes_ptrL_mul_one_kron (A : Matrix X X ℂ) (M : Matrix (Y × X) (Y × X) ℂ) :
    trL (M * ((1 : Matrix Y Y ℂ) ⊗ₖ A)) = trL M * A := by
  exact ptrL_mul_one_kron M A

theorem codes_trace_ptrR (M : Matrix (X × Y) (X × Y) ℂ) : (trR M).trace = M.trace := by
  simp only [SymPlGH.Evaluation.Odd.Codes.ptrR, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]

theorem codes_trace_ptrL (M : Matrix (Y × X) (Y × X) ℂ) : (trL M).trace = M.trace := by
  simp only [SymPlGH.Evaluation.Odd.Codes.ptrL, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- **A projection with a vanishing closure of its sandwich**: if `tr_R(Q G Q) = 0` for a projection `G` and a
self-adjoint `Q`, then `G Q = 0`. -/
theorem mul_eq_zero_of_trR {G Q : Matrix (X × Y) (X × Y) ℂ} (hG : Gᴴ = G) (hGG : G * G = G) (hQ : Qᴴ = Q)
    (h : trR (Q * G * Q) = 0) : G * Q = 0 := by
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
  have e : (G * Q)ᴴ * (G * Q) = Q * G * Q := by
    rw [Matrix.conjTranspose_mul, hQ, hG, Matrix.mul_assoc, ← Matrix.mul_assoc G G Q, hGG, ← Matrix.mul_assoc]
  rw [e, ← codes_trace_ptrR, h, Matrix.trace_zero]

/-- The same for the closure from the left. -/
theorem mul_eq_zero_of_trL {G Q : Matrix (Y × X) (Y × X) ℂ} (hG : Gᴴ = G) (hGG : G * G = G) (hQ : Qᴴ = Q)
    (h : trL (Q * G * Q) = 0) : G * Q = 0 := by
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
  have e : (G * Q)ᴴ * (G * Q) = Q * G * Q := by
    rw [Matrix.conjTranspose_mul, hQ, hG, Matrix.mul_assoc, ← Matrix.mul_assoc G G Q, hGG, ← Matrix.mul_assoc]
  rw [e, ← codes_trace_ptrL, h, Matrix.trace_zero]

end PartialTraces

/-! ### Mates of successive passages -/

section SuccMate

variable {X X' Y Y' U : Type} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Y'] [Fintype U] [DecidableEq U]

/-- **The mate of a successive passage is the successive passage of the mates in the other order**: if `A'` is the
mate of `B` and `B'` the mate of `A`, the passage through `X' ⊗ Y'` is the mate of that through `X ⊗ Y`, read through
the exchange of the two factors. -/
theorem successiveCarrierPassage_mate (A : Matrix (X × U) (U × X) ℂ) (B : Matrix (Y × U) (U × Y) ℂ)
    (A' : Matrix (X' × U) (U × X') ℂ) (B' : Matrix (Y' × U) (U × Y') ℂ) (e₁ : X' ≃ Y) (e₂ : Y' ≃ X)
    (h₁ : ∀ x₂ h' h x, A' (x₂, h') (h, x) = starRingEnd ℂ (B (e₁ x₂, h) (h', e₁ x)))
    (h₂ : ∀ y₂ h' h y, B' (y₂, h') (h, y) = starRingEnd ℂ (A (e₂ y₂, h) (h', e₂ y)))
    (p₂ : X' × Y') (h' h : U) (p : X' × Y') :
    successiveCarrierPassage A' B' (p₂, h') (h, p) =
      starRingEnd ℂ (successiveCarrierPassage A B ((e₂ p₂.2, e₁ p₂.1), h) (h', (e₂ p.2, e₁ p.1))) := by
  obtain ⟨x₂, y₂⟩ := p₂
  obtain ⟨x, y⟩ := p
  rw [successiveCarrierPassage_apply, successiveCarrierPassage_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [h₁, h₂, map_mul]
  ring

end SuccMate

/-! ### Maps of a regular algebra that commute with the multiplications -/

section Commutant

variable {X : Type} [Fintype X] [DecidableEq X] {A : RegAlgebra X ℂ}
  (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)

omit hmu in
theorem rightMulR_mulVec_unit (z : X → ℂ) : rightMulR A z *ᵥ A.unit = z := by
  rw [← regAlgProd_eq_rightMulR, regAlgProd_eq_leftMulR, leftMulR_unit', Matrix.one_mulVec]

/-- **A map commuting with every right multiplication is a left multiplication**: `T = L_(T 1)`. -/
theorem eq_leftMulR_of_comm_rightMulR {T : Matrix X X ℂ} (hT : ∀ z, T * rightMulR A z = rightMulR A z * T) :
    T = leftMulR A (T *ᵥ A.unit) := by
  refine SymPlGH.Evaluation.Odd.Codes.eq_of_mulVec_eq fun x => ?_
  conv_lhs => rw [← rightMulR_mulVec_unit (A := A) x]
  rw [Matrix.mulVec_mulVec, hT, ← Matrix.mulVec_mulVec, ← regAlgProd_eq_rightMulR, regAlgProd_eq_leftMulR]

include hmu in
/-- **A map commuting with both multiplications is the left multiplication by a central element.** -/
theorem central_of_comm_both {T : Matrix X X ℂ} (hR : ∀ z, T * rightMulR A z = rightMulR A z * T)
    (hL : ∀ z, T * leftMulR A z = leftMulR A z * T) : RegAlgCentral A (T *ᵥ A.unit) := by
  have hT := eq_leftMulR_of_comm_rightMulR hR
  unfold RegAlgCentral
  refine SymPlGH.Evaluation.Odd.Codes.eq_of_mulVec_eq fun x => ?_
  rw [← regAlgProd_eq_rightMulR, regAlgProd_eq_leftMulR A x, Matrix.mulVec_mulVec, ← hL, ← Matrix.mulVec_mulVec,
    eq_leftMulR_mulVec_unit hmu]
  conv_rhs => rw [hT]

end Commutant


section Printed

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

theorem leftMulM_slotFrame_eq (w : Fin k → ℂ) : leftMulM R.toSlotFrame.mul w = leftMulR (frobRegAlg R) w := rfl

theorem rightMulM_slotFrame_eq (w : Fin k → ℂ) : rightMulM R.toSlotFrame.mul w = rightMulR (frobRegAlg R) w := rfl

set_option quotPrecheck false in
set_option hygiene false in
local notation "NL" => numLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

/-- **The right action of `𝒩` on `𝒩 ⊗ Vᵛ V` is the right multiplication carried by the passage**:
`r(z) = cᴴ (1 ⊗ R_z) c`. -/
theorem numRight_eq_doubledPassConj (z : Fin k → ℂ) :
    NR z = (cP)ᴴ * ((1 : Matrix DW DW ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) * cP := by
  have hP := frobRefPass_productLaw R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hU := frobRefPass_unit R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hL := passLeft_of_passMul (frobRegAlg R) _ hP
  rw [numRight, ← SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    _ hL hU z]
  rfl

variable {M xfer roots conj keep positive d lxfer hpc R} in
theorem leftMulR_herm_of {w : Fin k → ℂ} (hw : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R w) :
    (leftMulR (frobRegAlg R) w)ᴴ = leftMulR (frobRegAlg R) w := by
  rw [frobRegAlg_leftMulR_adj, hw.2.2]

variable {M xfer roots conj keep positive d lxfer hpc R} in
theorem leftMulR_idem_of {w : Fin k → ℂ} (hw : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R w) :
    leftMulR (frobRegAlg R) w * leftMulR (frobRegAlg R) w = leftMulR (frobRegAlg R) w := by
  rw [← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hw.2.1]

theorem sandwich_compl_eq_zero {ξ : ℂ} {w : Fin k → ℂ}
    (hw : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R w) :
    (1 - leftMulR (frobRegAlg R) w) * (ξ • leftMulR (frobRegAlg R) w) * (1 - leftMulR (frobRegAlg R) w) = 0 := by
  rw [Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, leftMulR_idem_of hw, sub_self, smul_zero, Matrix.zero_mul]

/-- **The closure from the right determines the left end projection** (Lemma 15.72, the left weight): if the closure
from the right of a projection `G` on `𝒩 ⊗ Vᵛ V` is `ξ L_w`, with `w` a central projection of `𝒩` and `ξ ≠ 0`, then
`w` is the left end projection of `G`. -/
theorem isLeftEndProj_of_ptrR {G : Matrix (Fin k × DW) (Fin k × DW) ℂ} (hG : Gᴴ = G) (hGG : G * G = G) {ξ : ℂ}
    (hξ : ξ ≠ 0) {w : Fin k → ℂ} (hw : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R w)
    (htr : trR G = ξ • leftMulR (frobRegAlg R) w) :
    IsLeftEndProj M xfer roots conj keep positive d lxfer hpc R G w := by
  set Q := (1 - leftMulR (frobRegAlg R) w) ⊗ₖ (1 : Matrix DW DW ℂ) with hQd
  have hQ : Qᴴ = Q := by
    rw [hQd, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_one, leftMulR_herm_of hw]
  have hQGQ : trR (Q * G * Q) = 0 := by
    rw [hQd, codes_ptrR_mul_kron_one, codes_ptrR_kron_one_mul, htr, sandwich_compl_eq_zero M xfer roots conj keep positive d lxfer hpc R hw]
  have hGQ := mul_eq_zero_of_trR hG hGG hQ hQGQ
  have hQG : Q * G = 0 := by
    have e := congrArg Matrix.conjTranspose hGQ
    rwa [Matrix.conjTranspose_mul, hQ, hG, Matrix.conjTranspose_zero] at e
  have hQe : Q = 1 - NL w := by
    rw [hQd, numLeft]
    ext ⟨a, b⟩ ⟨c, e⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hb : b = e <;> simp [hb, sub_mul]
  refine ⟨hw, ?_, fun y hy hyw hyG => ?_⟩
  · unfold leftCut
    rw [hQe, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hQG
    exact hQG.symm
  · unfold leftCut at hyG
    have e := congrArg SymPlGH.Evaluation.Odd.Codes.ptrR hyG
    rw [numLeft, codes_ptrR_kron_one_mul, htr, Matrix.mul_smul, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hyw]
      at e
    have hz : trR (0 : Matrix (Fin k × DW) (Fin k × DW) ℂ) = 0 := by
      ext a b
      simp [SymPlGH.Evaluation.Odd.Codes.ptrR]
    rw [hz, smul_eq_zero] at e
    rw [← eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit R) y, e.resolve_left hξ, Matrix.zero_mulVec]

/-- **The closure from the left determines the right end projection** (Lemma 15.72, the right weight): if the
closure from the left of a projection `G`, carried to `Vᵛ V ⊗ 𝒩` by the passage `c`, is `ξ L_w`, with `w` a central
projection of `𝒩` and `ξ ≠ 0`, then `w` is the right end projection of `G`. -/
theorem isRightEndProj_of_ptrL {G : Matrix (Fin k × DW) (Fin k × DW) ℂ} (hG : Gᴴ = G) (hGG : G * G = G) {ξ : ℂ}
    (hξ : ξ ≠ 0) {w : Fin k → ℂ} (hw : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R w)
    (htr : trL (cP * G * (cP)ᴴ) = ξ • leftMulR (frobRegAlg R) w) :
    IsRightEndProj M xfer roots conj keep positive d lxfer hpc R G w := by
  have hu1 := (R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)).1
  have hu2 := (R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)).2
  set H := cP * G * (cP)ᴴ with hHd
  have hH : Hᴴ = H := by
    rw [hHd, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hG,
      Matrix.mul_assoc]
  have hHH : H * H = H := by
    rw [hHd]
    calc cP * G * (cP)ᴴ * (cP * G * (cP)ᴴ) = cP * (G * ((cP)ᴴ * cP) * G) * (cP)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu1, Matrix.mul_one, hGG]
  have hGH : G = (cP)ᴴ * H * cP := by
    rw [hHd]
    calc G = ((cP)ᴴ * cP) * G * ((cP)ᴴ * cP) := by rw [hu1, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hcen : rightMulR (frobRegAlg R) w = leftMulR (frobRegAlg R) w := hw.1.symm
  set Q := (1 : Matrix DW DW ℂ) ⊗ₖ (1 - leftMulR (frobRegAlg R) w) with hQd
  have hQ : Qᴴ = Q := by
    rw [hQd, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_one, leftMulR_herm_of hw]
  have hQHQ : trL (Q * H * Q) = 0 := by
    rw [hQd, codes_ptrL_mul_one_kron, codes_ptrL_one_kron_mul, htr, sandwich_compl_eq_zero M xfer roots conj keep positive d lxfer hpc R hw]
  have hHQ := mul_eq_zero_of_trL hH hHH hQ hQHQ
  have hNQ : NR ((frobRegAlg R).unit - w) = (cP)ᴴ * Q * cP := by
    rw [numRight_eq_doubledPassConj, rightMulR_sub', rightMulR_unit' _ (frobRegAlg_mul_unit R), hcen]
  have hGN : G * NR ((frobRegAlg R).unit - w) = 0 := by
    rw [hNQ, hGH]
    calc (cP)ᴴ * H * cP * ((cP)ᴴ * Q * cP) = (cP)ᴴ * (H * (cP * (cP)ᴴ) * Q) * cP := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hu2, Matrix.mul_one, hHQ, Matrix.mul_zero, Matrix.zero_mul]
  refine ⟨hw, ?_, fun y hy hyw hyG => ?_⟩
  · unfold rightCut
    rw [numRight_sub, numRight_unit, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hGN
    exact hGN.symm
  · unfold rightCut at hyG
    have hcy : rightMulR (frobRegAlg R) y = leftMulR (frobRegAlg R) y := hy.1.symm
    have e1 : H * ((1 : Matrix DW DW ℂ) ⊗ₖ leftMulR (frobRegAlg R) y) = 0 := by
      have e2 : cP * (G * NR y) * (cP)ᴴ = H * ((1 : Matrix DW DW ℂ) ⊗ₖ leftMulR (frobRegAlg R) y) := by
        rw [numRight_eq_doubledPassConj, hcy, hHd]
        calc cP * (G * ((cP)ᴴ * ((1 : Matrix DW DW ℂ) ⊗ₖ leftMulR (frobRegAlg R) y) * cP)) * (cP)ᴴ =
            cP * G * (cP)ᴴ * ((1 : Matrix DW DW ℂ) ⊗ₖ leftMulR (frobRegAlg R) y) * (cP * (cP)ᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hu2, Matrix.mul_one]
      rw [← e2, hyG, Matrix.mul_zero, Matrix.zero_mul]
    have e := congrArg SymPlGH.Evaluation.Odd.Codes.ptrL e1
    rw [codes_ptrL_mul_one_kron, htr, Matrix.smul_mul, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R),
      ← regAlgProd_comm_of_central hy.1, hyw] at e
    have hz : trL (0 : Matrix (DW × Fin k) (DW × Fin k) ℂ) = 0 := by
      ext a b
      simp [SymPlGH.Evaluation.Odd.Codes.ptrL]
    rw [hz, smul_eq_zero] at e
    rw [← eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit R) y, e.resolve_left hξ, Matrix.zero_mulVec]

/-! ### The doubled wire is its own mate -/

/-- **The exchange of the two legs of the doubled wire**, `Vᵛ V ≃ Vᵛ V`. -/
def dwLegSwap : DW ≃ DW where
  toFun w := (w.2.1, (w.1, ()))
  invFun w := (w.2.1, (w.1, ()))
  left_inv w := by obtain ⟨a, b, ⟨⟩⟩ := w; rfl
  right_inv w := by obtain ⟨a, b, ⟨⟩⟩ := w; rfl

theorem successive_unitC_apply {σ : Type} [Fintype σ] [DecidableEq σ] {F : SymPlGH.Evaluation.Frames.CodeFamily σ}
    (s : σ) (P : Matrix (Fin q × F.X s) (F.X s × Fin q) ℂ) (x : Fin q) (u₁ u₀ : F.X s) (x₀ : Fin q) :
    successiveCarrierPassage P ((SymPlGH.Evaluation.Frames.CodeFamily.Carrier.unitC F).pass s)
      ((x, ()), u₁) (u₀, (x₀, ())) = P (x, u₁) (u₀, x₀) := by
  rw [successiveCarrierPassage_apply]
  show ∑ h, P (x, h) (u₀, x₀) * coordinateCodeExchange (D := F.X s) (X := Unit) ((), u₁) (h, ()) = _
  simp only [coordinateCodeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id,
    Matrix.one_apply, Prod.mk.injEq, and_true, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- **The coarse label wires pass the doubled wire by their own mate**, with the two legs exchanged. -/
theorem coarse_doubled_mate (s : Bool) (y₂ : DW) (h' h : (outerCodeFamily _ _ M.hL M.hR).X s) (y : DW) :
    ((shoreKindCharts M).strCarrier [false, true]).pass s (y₂, h') (h, y) =
      starRingEnd ℂ (((shoreKindCharts M).strCarrier [false, true]).pass s (dwLegSwap y₂, h) (h', dwLegSwap y)) := by
  have hm := (shoreKindCharts M).legMate s
  have hf : ∀ x₂ h' h x, ((shoreKindCharts M).legCarrier false).pass s (x₂, h') (h, x) =
      starRingEnd ℂ (((shoreKindCharts M).legCarrier true).pass s (x₂, h) (h', x)) := by
    intro x₂ h' h x
    rw [hm]
    rfl
  obtain ⟨a, b, ⟨⟩⟩ := y₂
  obtain ⟨c, e, ⟨⟩⟩ := y
  have e1 := successiveCarrierPassage_mate (((shoreKindCharts M).legCarrier false).pass s)
    (successiveCarrierPassage (((shoreKindCharts M).legCarrier true).pass s)
      ((SymPlGH.Evaluation.Frames.CodeFamily.Carrier.unitC _).pass s))
    (((shoreKindCharts M).legCarrier false).pass s)
    (successiveCarrierPassage (((shoreKindCharts M).legCarrier true).pass s)
      ((SymPlGH.Evaluation.Frames.CodeFamily.Carrier.unitC _).pass s))
    (Equiv.prodPUnit (Fin q)).symm (Equiv.prodPUnit (Fin q))
    (fun x₂ h' h x => by
      show _ = starRingEnd ℂ (successiveCarrierPassage _ _ ((x₂, ()), h) (h', (x, ())))
      rw [successive_unitC_apply, hf])
    (fun y₂ h' h y => by
      obtain ⟨y₂, ⟨⟩⟩ := y₂
      obtain ⟨y, ⟨⟩⟩ := y
      show successiveCarrierPassage _ _ ((y₂, ()), h') (h, (y, ())) = _
      rw [successive_unitC_apply, hf, Complex.conj_conj]
      rfl) (a, (b, ())) h' h (c, (e, ()))
  exact e1

include lxfer in
/-- **The bundles pass the doubled wire by their own mate**, with the two legs exchanged: the passage through `Vᵛ V`
is that through `Vᵛ` followed by that through `V` (L1), and the passages through the two legs are mates. -/
theorem bundle_doubled_mate (t : PartCIndex) (y₂ : DW)
    (h' h : ((partCFamily M xfer roots conj keep positive d hpc) t).B.L) (y : DW) :
    bundlePassB M xfer roots conj keep positive d ((partCFamily M xfer roots conj keep positive d hpc) t).B
        [false, true] (y₂, h') (h, y) =
      starRingEnd ℂ (bundlePassB M xfer roots conj keep positive d
        ((partCFamily M xfer roots conj keep positive d hpc) t).B [false, true] (dwLegSwap y₂, h) (h', dwLegSwap y)) := by
  set Y := ((partCFamily M xfer roots conj keep positive d hpc) t).B.base with hY
  obtain ⟨hL1, -⟩ := Corner.bothSides_rules M lxfer xfer roots conj keep positive d hpc Y Y
  have hcup := (Corner.bothSides_placesCups M lxfer xfer roots conj keep positive d hpc Y).2.2.1
  have hdm := bundlePass_dual_mate (shoreFamily_mixedLiteral (M := M)) Y hL1 hcup
  have hdm' : ∀ (y₂ : strType q [true]) (h' h : Y.Λ.L) (y : strType q [true]),
      bundlePass Y [true] (y₂, h') (h, y) = starRingEnd ℂ (bundlePass Y [false] (y₂, h) (h', y)) := by
    intro y₂ h' h y
    rw [hdm y₂ h h' y, Complex.conj_conj]
  have happ : bundlePass Y [false, true] = bundleAppendPass Y [false] [true] :=
    bundlePass_append (shoreFamily_mixedLiteral (M := M)) Y hL1 [false] [true]
  obtain ⟨a, b, ⟨⟩⟩ := y₂
  obtain ⟨c, e, ⟨⟩⟩ := y
  show bundlePass Y [false, true] _ _ = starRingEnd ℂ (bundlePass Y [false, true] _ _)
  rw [happ, bundleAppendPass_apply, bundleAppendPass_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  show bundlePass Y [false] ((a, ()), m) (h, (c, ())) * bundlePass Y [true] ((b, ()), h') (m, (e, ())) =
    starRingEnd ℂ (bundlePass Y [false] ((b, ()), m) (h', (e, ())) * bundlePass Y [true] ((a, ()), h) (m, (c, ())))
  rw [map_mul, hdm (b, ()) m h' (e, ()), hdm' (a, ()) h m (c, ()), Complex.conj_conj, Complex.conj_conj]
  ring

/-- **The doubled wire is its own mate** (Lemma 15.67, for Lemma 15.17(b) and Lemma 15.72): every code of the family
of Lemma 15.67(a) passes `Vᵛ V` by the mate of its passage, read through the exchange of the two legs. -/
theorem doubledCarrier_mateOf :
    (doubledCarrier M xfer roots conj keep positive d lxfer hpc).MateOf
      (doubledCarrier M xfer roots conj keep positive d lxfer hpc) dwLegSwap := by
  rintro (s | t) y₂ h' h y
  · exact coarse_doubled_mate M s y₂ h' h y
  · exact bundle_doubled_mate M xfer roots conj keep positive d lxfer hpc t y₂ h' h y


/-- The code of `J` is on its whole space. -/
theorem pieceCode_P : ((Fp).code pieceSort).P = 1 := rfl

/-- **A central projection read as a map of `𝒩`**: an orthogonal projection on `𝒩` commuting with the left and the
right multiplications is the left multiplication by a central projection. -/
theorem exists_centralProj_of_comm {E : Matrix (Fin k) (Fin k) ℂ} (hE : E * E = E) (hEh : Eᴴ = E)
    (hL : ∀ z, E * leftMulR (frobRegAlg R) z = leftMulR (frobRegAlg R) z * E)
    (hR : ∀ z, E * rightMulR (frobRegAlg R) z = rightMulR (frobRegAlg R) z * E) :
    ∃ w, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R w ∧ E = leftMulR (frobRegAlg R) w := by
  have hT := eq_leftMulR_of_comm_rightMulR hR
  have hc := central_of_comm_both (frobRegAlg_mul_unit R) hR hL
  refine ⟨E *ᵥ (frobRegAlg R).unit, ?_, hT⟩
  have h := isRegCentralProj_of_leftMulR (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R) hc
    (by rw [← hT, hE]) (by rw [← hT, hEh])
  exact h

variable {M xfer roots conj keep positive d lxfer hpc R} in
/-- **The closure of a piece from the right** (Lemma 15.72, the left weight; Lemma 15.17(b), Step 6), from the
partial trace of the projection of a label: for the Gram `r Π` of the slices of `υ_J`, with `Π` an orthogonal
projection and `r ≠ 0`, and natural slices, the closure from the right of the piece
`G = Θ_x` is `r L_(sp′)`, with `sp′` the left end projection of `G`. -/
theorem pieceProj_ptrRight_of {r : ℂ} (hr : r ≠ 0)
    {Pj : Matrix ((Fp).code pieceSort).H ((Fp).code pieceSort).H ℂ} (hPj : IsOrthProjection Pj)
    (hg : SymPlGH.Evaluation.Odd.Codes.famGram
      (SymPlGH.Evaluation.Odd.Codes.placeSlice (pieceAction M xfer roots conj keep positive d lxfer hpc)) = r • Pj)
    (nat : ∀ t, SymPlGH.Even.Record.PassReaderNatural ((doubledCarrier M xfer roots conj keep positive d lxfer hpc).pass t)
      ((Fp).T t pieceSort)
      (SymPlGH.Evaluation.Odd.Codes.placeSlice (pieceAction M xfer roots conj keep positive d lxfer hpc)))
    (x : Cs.X pieceSort) :
    trR (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      r • leftMulR (frobRegAlg R)
        (leftEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) := by
  have hρ := pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc
  have htr : trR (pieceProj M xfer roots conj keep positive d lxfer hpc R x) = r • R.ptrProj pieceSort Pj x x :=
    R.openedProj_ptrR hρ hg x
  have hcen := R.ptrProj_central hρ (doubledCarrier M xfer roots conj keep positive d lxfer hpc) dwLegSwap
    (doubledCarrier_mateOf M xfer roots conj keep positive d lxfer hpc) nat hr hg x
  obtain ⟨w, hw, hEw⟩ := exists_centralProj_of_comm M xfer roots conj keep positive d lxfer hpc R
    (R.ptrProj_idem hρ (pieceCode_P M xfer roots conj keep positive d lxfer hpc) hr hPj hg x) (R.ptrProj_herm hPj x) (fun z => (hcen z).1) (fun z => (hcen z).2)
  rw [hEw] at htr
  have hl := isLeftEndProj_of_ptrR M xfer roots conj keep positive d lxfer hpc R
    (pieceProj_herm M xfer roots conj keep positive d lxfer hpc R x)
    (pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x) hr hw htr
  rw [htr, ← eq_leftEndProj M xfer roots conj keep positive d lxfer hpc R hl]

variable {M xfer roots conj keep positive d lxfer hpc R} in
/-- **The closure of a piece from the left** (Lemma 15.72, the right weight; Lemma 15.17(b), Step 6, the other partial
trace), from the trace form `h′` of the carried fibres: if `m(h′ ⊗ h′) = r h′` with `r` real and nonzero, and the slices
are natural, the closure from the left of the piece `G = Θ_x`, carried to
`Vᵛ V ⊗ 𝒩` by the passage, is `r L_(sp)`, with `sp` the right end projection of `G`. -/
theorem pieceProj_ptrLeft_of {r : ℂ} (hr : r ≠ 0) (hrr : star r = r)
    (hmt : ∀ a, ∑ h, ∑ h', ((Fp).code pieceSort).m a (h, h') *
        SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution.carriedTrace (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
          (pieceAction M xfer roots conj keep positive d lxfer hpc) h *
        SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution.carriedTrace (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
          (pieceAction M xfer roots conj keep positive d lxfer hpc) h' =
      r * SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution.carriedTrace (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
          (pieceAction M xfer roots conj keep positive d lxfer hpc) a)
    (nat : ∀ t, SymPlGH.Even.Record.PassReaderNatural ((doubledCarrier M xfer roots conj keep positive d lxfer hpc).pass t)
      ((Fp).T t pieceSort)
      (SymPlGH.Evaluation.Odd.Codes.placeSlice (pieceAction M xfer roots conj keep positive d lxfer hpc)))
    (x : Cs.X pieceSort) :
    trL (cP * pieceProj M xfer roots conj keep positive d lxfer hpc R x * (cP)ᴴ) =
      r • leftMulR (frobRegAlg R)
        (rightEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) := by
  have hρ := pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc
  have htr : trL (cP * pieceProj M xfer roots conj keep positive d lxfer hpc R x * (cP)ᴴ) =
      r • R.ptrLProj (doubledCarrier M xfer roots conj keep positive d lxfer hpc) pieceSort
        (pieceAction M xfer roots conj keep positive d lxfer hpc) r x :=
    R.openedProj_ptrL (doubledCarrier M xfer roots conj keep positive d lxfer hpc) hρ nat hr x
  have hcen := R.ptrLProj_central (doubledCarrier M xfer roots conj keep positive d lxfer hpc) hρ dwLegSwap
    (doubledCarrier_mateOf M xfer roots conj keep positive d lxfer hpc) nat r x
  obtain ⟨w, hw, hEw⟩ := exists_centralProj_of_comm M xfer roots conj keep positive d lxfer hpc R
    (R.ptrLProj_idem (doubledCarrier M xfer roots conj keep positive d lxfer hpc) hr hmt x)
    (R.ptrLProj_herm (doubledCarrier M xfer roots conj keep positive d lxfer hpc) hρ nat hrr x)
    (fun z => (hcen z).1) (fun z => (hcen z).2)
  rw [hEw] at htr
  have hl := isRightEndProj_of_ptrL M xfer roots conj keep positive d lxfer hpc R
    (pieceProj_herm M xfer roots conj keep positive d lxfer hpc R x)
    (pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x) hr hw htr
  rw [htr, ← eq_rightEndProj M xfer roots conj keep positive d lxfer hpc R hl]

/-! ### The two closures entrywise -/

/-- **The closure from the right, entrywise**: `Σ_j G(a, j)(b, j) = ξ L_w(a, b)`. -/
theorem ptrR_entry_of {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {G : Matrix (X × Y) (X × Y) ℂ} {ξ : ℂ} {T : Matrix X X ℂ} (h : trR G = ξ • T) (a b : X) :
    ∑ j, G (a, j) (b, j) = ξ * T a b := by
  have e := congrFun (congrFun h a) b
  simpa [SymPlGH.Evaluation.Odd.Codes.ptrR] using e

/-- **The closure from the left in passed coordinates, entrywise**: for a unitary passage `P`,
`Σ_j (P G P^{-1})(j, a)(j, b) = ξ T(a, b)`. -/
theorem ptrL_pass_entry_of {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (P : RefPassage X Y ℂ) (hU : P.cinv = P.cᴴ) {G : Matrix (X × Y) (X × Y) ℂ} {ξ : ℂ} {T : Matrix X X ℂ}
    (h : trL (P.c * G * P.cᴴ) = ξ • T) (a b : X) :
    ∑ j, passMatrix P G (j, a) (j, b) = ξ * T a b := by
  have e := congrFun (congrFun h a) b
  rw [passMatrix_apply, hU]
  simpa [SymPlGH.Evaluation.Odd.Codes.ptrL] using e

/-- **The Gram of the slices of `υ_J` does not depend on the reading of the doubled wire**: read on the string of legs
`Vᵛ V` or on `Fin q × Fin q`. -/
theorem famGram_pieceAction :
    SymPlGH.Evaluation.Odd.Codes.famGram
        (SymPlGH.Evaluation.Odd.Codes.placeSlice (pieceAction M xfer roots conj keep positive d lxfer hpc)) =
      SymPlGH.Evaluation.Odd.Codes.famGram
        (SymPlGH.Evaluation.Odd.Codes.placeSlice (bundlePairAct M xfer roots conj keep positive d hpc true)) := by
  funext h h'
  simp only [SymPlGH.Evaluation.Odd.Codes.famGram, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  exact Fintype.sum_equiv doubledEquiv _ _ fun i => Fintype.sum_equiv doubledEquiv _ _ fun j => rfl

end Printed

end SymPlGH.Paper.Section15Steps

/-! ### The two partial traces of a piece at a cell -/

namespace SymPlGH.Paper.Section15

namespace RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record.RNatCell SymPlGH.Paper.Section15Steps

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

set_option quotPrecheck false

set_option hygiene false in
local notation "ZB" => centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)

variable (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

set_option hygiene false in
local notation "DtS" => cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)

set_option hygiene false in
local notation "Fq" => jointFamily Yc.lxfer
  (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)

set_option hygiene false in
local notation "Gp" => pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc R x

/-- `υ_J` read on the string of legs `Vᵛ V` is natural for the passages of every code of the family through the
doubled wire (Lemma 15.68). -/
theorem pieceAction_natural_cell {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ}
    (hpc : IsPlace Yc.M bundleSort pc) (t : Bool ⊕ PartCIndex) :
    SymPlGH.Even.Record.PassReaderNatural
      ((doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc).pass t)
      ((Fq).T t pieceSort)
      (placeSlice (pieceAction Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc)) := by
  rcases t with s | t
  · exact bundlePairAct_natural_coarse Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc
      Yc.lxfer s
  · exact bundlePairAct_natural_jointLeg Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc
      Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) t true

/-- **The closure of a piece from the right is `d` times its left end projection** (Lemma 15.72, the left weight;
Lemma 15.17(b), Step 6, the partial traces): at a cell, for every numbering of the family of Lemma 15.67(a) and every
numbered label `x` of `J`, the partial trace of the piece `G = Θ_x` over the doubled wire on the right is
`d L_(sp′)`, with `d` the residual dimension (the block dimension of the host of the cell) and `sp′` the left end
projection of `G`. -/
theorem pieceProj_ptrRight (L : CrossLaws (DtS)) (a : Fin (ZB).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (Fq).Coords} {k : ℕ} (R : Cs.FrameResolution k) (x : Cs.X pieceSort) :
    SymPlGH.Evaluation.Odd.Codes.ptrR (Gp) = (Yc.hostDB : ℂ) • leftMulR (frobRegAlg R)
      (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc R (Gp)) :=
  pieceProj_ptrRight_of (Nat.cast_ne_zero.mpr (hostDB_pos Yc).ne')
    (kerProj_isOrthProjection _)
    ((famGram_pieceAction Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc).trans
      (pieceAction_gram Yc hper Hg Hz comp kc Dd L a hpc))
    (pieceAction_natural_cell Yc hpc) x

end RNatCell

end SymPlGH.Paper.Section15
