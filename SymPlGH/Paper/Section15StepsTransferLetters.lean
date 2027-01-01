module

public import SymPlGH.Paper.Section15StepsTransferActions

/-!
# Lemma 15.36 (7e): the actions of the fine classes on the two letters of the transfer wire

The left and the right action of the fine classes of rows on the transfer wire `𝒥`, multiplying the first,
respectively the second letter `A` by the indicator of a fine class, commute with the passages. The map `ι`
carries them to the actions on the letters `Ȳ` and `Y` of `𝒱`, which commute with the passages by (7c);
`ι` commutes with the passages and `n_R ι` is an isometry onto its range, so the actions on `𝒥` commute with
the compressed passage `c_𝒥`.

* `transferPass_letters`: the two commutations, in the form of 7g (ii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Compress

variable {D X Y J V : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y]
  [DecidableEq Y] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]

/-- A map on the second letter passes into the second string of a successive passage. -/
theorem mul_successive_snd (σ : Matrix (X × D) (D × X) ℂ) (c : Matrix (Y × D) (D × Y) ℂ) (A : Matrix Y Y ℂ) :
    (((1 : Matrix X X ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage σ c =
      successiveCarrierPassage σ ((A ⊗ₖ (1 : Matrix D D ℂ)) * c) := by
  ext ⟨⟨x, y⟩, u⟩ ⟨u0, ⟨x0, y0⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    successiveCarrierPassage_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A map on the first letter passes into the first string of a successive passage. -/
theorem mul_successive_fst (c : Matrix (Y × D) (D × Y) ℂ) (σ : Matrix (X × D) (D × X) ℂ) (A : Matrix Y Y ℂ) :
    ((A ⊗ₖ (1 : Matrix X X ℂ)) ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage c σ =
      successiveCarrierPassage ((A ⊗ₖ (1 : Matrix D D ℂ)) * c) σ := by
  ext ⟨⟨y, x⟩, u⟩ ⟨u0, ⟨y0, x0⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    successiveCarrierPassage_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **A left action carried by a compressing map commutes with the compressed passage.** Let `ι : 𝒥 → 𝒱`
commute with the passages, `ι^* ι = κ P` with `κ ≠ 0` and `P` fixing the passage `c_𝒥` from the left, and let
`ι` carry the action `F` to `F'`, `P` commute with `F`. If the action `F'` commutes with the passages through
`𝒱`, then so does the action `F` through `𝒥`. -/
theorem actLeft_compress {σ : Matrix (D × D) (D × D) ℂ} {cJ : Matrix (J × D) (D × J) ℂ}
    {cV : Matrix (V × D) (D × V) ℂ} {ι : Matrix V J ℂ} {P : Matrix J J ℂ} {κ : ℂ}
    {F : D → Matrix J J ℂ} {F' : D → Matrix V V ℂ} (hκ : κ ≠ 0) (hιι : ιᴴ * ι = κ • P)
    (hPc : (P ⊗ₖ (1 : Matrix D D ℂ)) * cJ = cJ) (hc : CommutesPass cJ cV ι)
    (hI : ∀ φ, ι * F φ = F' φ * ι) (hP : ∀ φ, P * F φ = F φ * P)
    (hV : CommutesPass (successiveCarrierPassage σ cV) cV (actLeft F')) :
    CommutesPass (successiveCarrierPassage σ cJ) cJ (actLeft F) := by
  have hS : CommutesPass (successiveCarrierPassage σ cJ) (successiveCarrierPassage σ cV)
      ((1 : Matrix D D ℂ) ⊗ₖ ι) := CommutesPass.passOne.passKron hc
  unfold CommutesPass at hc hV hS ⊢
  have hIa := actLeft_intertwine ι F F' hI
  have hPa := actLeft_intertwine P F F hP
  -- `(ι ⊗ 1) c_𝒥 (1 ⊗ a) = ((ι a) ⊗ 1) c_{D𝒥}`
  have h1 : (ι ⊗ₖ (1 : Matrix D D ℂ)) * cJ * ((1 : Matrix D D ℂ) ⊗ₖ actLeft F) =
      ((ι * actLeft F) ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage σ cJ := by
    calc (ι ⊗ₖ (1 : Matrix D D ℂ)) * cJ * ((1 : Matrix D D ℂ) ⊗ₖ actLeft F)
        = cV * ((1 : Matrix D D ℂ) ⊗ₖ (ι * actLeft F)) := by
          rw [← hc, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
      _ = cV * ((1 : Matrix D D ℂ) ⊗ₖ actLeft F') * ((1 : Matrix D D ℂ) ⊗ₖ ((1 : Matrix D D ℂ) ⊗ₖ ι)) := by
          rw [hIa, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
      _ = (actLeft F' ⊗ₖ (1 : Matrix D D ℂ)) * (((1 : Matrix D D ℂ) ⊗ₖ ι) ⊗ₖ (1 : Matrix D D ℂ)) *
            successiveCarrierPassage σ cJ := by
          rw [hV, Matrix.mul_assoc, hS, ← Matrix.mul_assoc]
      _ = ((ι * actLeft F) ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage σ cJ := by
          rw [← mul_kronecker_mul, Matrix.one_mul, hIa]
  have hJ : cJ = κ⁻¹ • ((ιᴴ ⊗ₖ (1 : Matrix D D ℂ)) * (ι ⊗ₖ (1 : Matrix D D ℂ)) * cJ) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hιι, smul_kronecker, Matrix.smul_mul, hPc, smul_smul,
      inv_mul_cancel₀ hκ, one_smul]
  have hσ : (((1 : Matrix D D ℂ) ⊗ₖ P) ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage σ cJ =
      successiveCarrierPassage σ cJ := by
    rw [mul_successive_snd, hPc]
  calc cJ * ((1 : Matrix D D ℂ) ⊗ₖ actLeft F)
      = κ⁻¹ • ((ιᴴ ⊗ₖ (1 : Matrix D D ℂ)) * ((ι ⊗ₖ (1 : Matrix D D ℂ)) * cJ *
          ((1 : Matrix D D ℂ) ⊗ₖ actLeft F))) := by
        conv_lhs => rw [hJ]
        rw [Matrix.smul_mul]
        simp only [Matrix.mul_assoc]
    _ = κ⁻¹ • (((ιᴴ * ι) * actLeft F) ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage σ cJ := by
        rw [h1, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc ιᴴ, Matrix.smul_mul]
    _ = (actLeft F ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage σ cJ := by
        rw [hιι, Matrix.smul_mul, Matrix.smul_mul, smul_kronecker, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hκ, one_smul, hPa,
          ← Matrix.one_mul (1 : Matrix D D ℂ), mul_kronecker_mul, Matrix.mul_assoc, Matrix.one_mul, hσ]

/-- **A right action carried by a compressing map commutes with the compressed passage** (the mirror of
`actLeft_compress`). -/
theorem actRight_compress {σ : Matrix (D × D) (D × D) ℂ} {cJ : Matrix (J × D) (D × J) ℂ}
    {cV : Matrix (V × D) (D × V) ℂ} {ι : Matrix V J ℂ} {P : Matrix J J ℂ} {κ : ℂ}
    {F : D → Matrix J J ℂ} {F' : D → Matrix V V ℂ} (hκ : κ ≠ 0) (hιι : ιᴴ * ι = κ • P)
    (hPc : (P ⊗ₖ (1 : Matrix D D ℂ)) * cJ = cJ) (hc : CommutesPass cJ cV ι)
    (hI : ∀ φ, ι * F φ = F' φ * ι) (hP : ∀ φ, P * F φ = F φ * P)
    (hV : CommutesPass (successiveCarrierPassage cV σ) cV (actRight F')) :
    CommutesPass (successiveCarrierPassage cJ σ) cJ (actRight F) := by
  have hS : CommutesPass (successiveCarrierPassage cJ σ) (successiveCarrierPassage cV σ)
      (ι ⊗ₖ (1 : Matrix D D ℂ)) := hc.passKron CommutesPass.passOne
  unfold CommutesPass at hc hV hS ⊢
  have hIa := actRight_intertwine ι F F' hI
  have hPa := actRight_intertwine P F F hP
  have h1 : (ι ⊗ₖ (1 : Matrix D D ℂ)) * cJ * ((1 : Matrix D D ℂ) ⊗ₖ actRight F) =
      ((ι * actRight F) ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage cJ σ := by
    calc (ι ⊗ₖ (1 : Matrix D D ℂ)) * cJ * ((1 : Matrix D D ℂ) ⊗ₖ actRight F)
        = cV * ((1 : Matrix D D ℂ) ⊗ₖ (ι * actRight F)) := by
          rw [← hc, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
      _ = cV * ((1 : Matrix D D ℂ) ⊗ₖ actRight F') * ((1 : Matrix D D ℂ) ⊗ₖ (ι ⊗ₖ (1 : Matrix D D ℂ))) := by
          rw [hIa, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
      _ = (actRight F' ⊗ₖ (1 : Matrix D D ℂ)) * ((ι ⊗ₖ (1 : Matrix D D ℂ)) ⊗ₖ (1 : Matrix D D ℂ)) *
            successiveCarrierPassage cJ σ := by
          rw [hV, Matrix.mul_assoc, hS, ← Matrix.mul_assoc]
      _ = ((ι * actRight F) ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage cJ σ := by
          rw [← mul_kronecker_mul, Matrix.one_mul, hIa]
  have hJ : cJ = κ⁻¹ • ((ιᴴ ⊗ₖ (1 : Matrix D D ℂ)) * (ι ⊗ₖ (1 : Matrix D D ℂ)) * cJ) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hιι, smul_kronecker, Matrix.smul_mul, hPc, smul_smul,
      inv_mul_cancel₀ hκ, one_smul]
  have hσ : ((P ⊗ₖ (1 : Matrix D D ℂ)) ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage cJ σ =
      successiveCarrierPassage cJ σ := by
    rw [mul_successive_fst, hPc]
  calc cJ * ((1 : Matrix D D ℂ) ⊗ₖ actRight F)
      = κ⁻¹ • ((ιᴴ ⊗ₖ (1 : Matrix D D ℂ)) * ((ι ⊗ₖ (1 : Matrix D D ℂ)) * cJ *
          ((1 : Matrix D D ℂ) ⊗ₖ actRight F))) := by
        conv_lhs => rw [hJ]
        rw [Matrix.smul_mul]
        simp only [Matrix.mul_assoc]
    _ = κ⁻¹ • (((ιᴴ * ι) * actRight F) ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage cJ σ := by
        rw [h1, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc ιᴴ, Matrix.smul_mul]
    _ = (actRight F ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage cJ σ := by
        rw [hιι, Matrix.smul_mul, Matrix.smul_mul, smul_kronecker, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hκ, one_smul, hPa,
          ← Matrix.one_mul (1 : Matrix D D ℂ), mul_kronecker_mul, Matrix.mul_assoc, Matrix.one_mul, hσ]

end Compress

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

theorem transferFirstAction_eq (k : ℕ) :
    transferFirstAction M k = actLeft fun φ =>
      (1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ
        (legRowAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
  ext ⟨z, ⟨i, j⟩⟩ ⟨φ, ⟨z', ⟨i', j'⟩⟩⟩
  simp [transferFirstAction, actLeft, kroneckerMap_apply, Matrix.one_apply]

theorem transferLastAction_eq (k : ℕ) :
    transferLastAction M k = actRight fun φ =>
      (1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legRowAction (charts := charts) φ) := by
  ext ⟨z, ⟨i, j⟩⟩ ⟨⟨z', ⟨i', j'⟩⟩, φ⟩
  simp [transferLastAction, actRight, kroneckerMap_apply, Matrix.one_apply, mul_assoc]

theorem transferProj_comm_first (k : ℕ) (r : Fin k) (φ : pair.rightSupport) :
    transferProj M k r * ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ
        (legRowAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) =
      ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ
        (legRowAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) * transferProj M k r := by
  rw [transferProj_eq, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, legRowAction_comm_AL M]

theorem transferProj_comm_last (k : ℕ) (r : Fin k) (φ : pair.rightSupport) :
    transferProj M k r * ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legRowAction (charts := charts) φ)) =
      ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legRowAction (charts := charts) φ)) * transferProj M k r := by
  rw [transferProj_eq, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, legRowAction_comm_AL M]

/-- The projection `l(p) r(p)` fixes the passage `c_𝒥` from the left. -/
theorem transferProj_mul_pass (k : ℕ) (r : Fin k) :
    (transferProj M k r ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * transferPass M k r =
      transferPass M k r := by
  have h : transferProj M k r * (transferIotaV M k r)ᴴ = (transferIotaV M k r)ᴴ := by
    have e := congrArg conjTranspose (iotaV_proj M k r)
    rwa [conjTranspose_mul, transferProj_selfAdjoint] at e
  rw [transferPass, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, h,
    Matrix.one_mul]

/-- **Lemma 15.36, the actions of the fine classes of rows on the two letters of the transfer wire commute with
the passages**, in the form of 7g (ii). The finite-type input is that of the range step. -/
theorem transferPass_letters (k : ℕ) (r : Fin k)
    (hfin : FinitePowerRays (transportedProjection (transferAmbPass M k) (transferRangeProj M k r))) :
    transferPass_letters_statement M k r := by
  have hc := iota_commutesPass M k r hfin
  have hκ := pow_ne_zero 2 (transferScale_ne_zero (pair := pair) (q := q))
  have hιι := iotaV_isometry M k r
  have hPc := transferProj_mul_pass M k r
  constructor
  · have hV : CommutesPass (successiveCarrierPassage (fineSelf M) (transferAmbPass M k)) (transferAmbPass M k)
        (actLeft fun φ => (1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ
          (cornerJDual (charts := charts) φ ⊗ₖ
            (1 : Matrix ((pair.rightSupport × Fin q) × pair.rightSupport) _ ℂ))) := by
      rw [transferAmbPass_eq]
      exact actLeft_prefix_exchange (actLeft_suffix (dual_actions_commutesPass M).1)
    have h := actLeft_compress hκ hιι hPc hc (fun φ => iotaV_first M φ k r)
      (fun φ => transferProj_comm_first M k r φ) hV
    rw [transferFirstAction_eq]
    exact h
  · have hV : CommutesPass (successiveCarrierPassage (transferAmbPass M k) (fineSelf M)) (transferAmbPass M k)
        (actRight fun φ => (1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ
          ((1 : Matrix pair.rightSupport _ ℂ) ⊗ₖ
            ((1 : Matrix (pair.rightSupport × Fin q) _ ℂ) ⊗ₖ cornerJ charts φ))) := by
      rw [transferAmbPass_eq]
      exact actRight_prefix (actRight_prefix (actRight_prefix (corner_actions_commutesPass M).2))
    have h := actRight_compress hκ hιι hPc hc (fun φ => iotaV_last M φ k r)
      (fun φ => transferProj_comm_last M k r φ) hV
    rw [transferLastAction_eq]
    exact h

end Corner

end SymPlGH.Paper.Section15Steps
