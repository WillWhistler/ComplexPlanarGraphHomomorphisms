module

public import SymPlGH.Paper.Section15StepsLiftsContractionRowsHost

/-!
# Section 15.11, Lemma 15.42 (8a) at one number: the contraction commutes with the passages

For nonempty strings `S`, `S'` the contraction `ε_{S,S'} : (S Vᵛ)^p ⊗ (V S')^p → (S S')^p` commutes with the passages
of the fine classes of rows at one number of the coarse classes of columns. On the strings,
`ε (Θ_{S,Vᵛ} ⊗ Θ_{V,S'}) = Θ_{S,S'} ((1 ⊗ χ) ⊗ 1) R` (15.contraction); the gluing maps, the regrouping `R` and the
middle contraction `χ` commute with the passages, and `Θ_{S,Vᵛ} ⊗ Θ_{V,S'}` is onto, so `ε` commutes with them. Carried
back across `Θ_T = B_T J^*` this is (8a) at one number, and with Lemma 15.39 (7h) it holds at every place, for the passages
of the fine classes of rows.

* `stripCap_commutes`: (8a) on the strings;
* `stringPass_capConcat`: **(8a) at one number** for the passages of Lemma 15.38;
* `rowsPass_capConcat_place`: (8a) for the passages of the fine classes of rows at every place.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Strip

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)

namespace Corner

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPass M 1) (transferRangeProj M 1 0)))

local notation "p1" => placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass
local notation "JJ" => Fin q × Fin q

include hfin in
/-- **(8a) on the strings**: the contraction at the place `ε_{S,S'} = B_{S S'} cap (B_{S Vᵛ} ⊗ B_{V S'})` commutes with
the passages `u` of the fine classes of rows. -/
theorem stripCap_commutes (L₀ : List Bool) (b b' : Bool) (L₁ : List Bool) :
    CommutesPass (successiveCarrierPassage (stripPass M ((L₀ ++ [b]) ++ [false])) (stripPass M (true :: b' :: L₁)))
      (stripPass M ((L₀ ++ [b]) ++ (b' :: L₁))) (stripCap M (L₀ ++ [b]) (b' :: L₁)) := by
  have hκ : lamR pair ^ 2 * lamR pair ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 lamR_ne_zero) (pow_ne_zero 2 lamR_ne_zero)
  have h1 := stripGluing_commutes M hfin L₀ b false []
  have h2 : CommutesPass (successiveCarrierPassage (successiveCarrierPassage (stripPass M [true]) (transferStripPass M))
      (stripPass M (b' :: L₁))) (stripPass M (true :: b' :: L₁)) (stripGluingFirst M b' L₁) :=
    stripGluing_commutes M hfin [] true b' L₁
  have h3 := stripGluing_commutes M hfin L₀ b b' L₁
  have hT := h1.passKron h2
  have hR := regroupSix_commutes (stripPass M (L₀ ++ [b])) (transferStripPass M) (stripPass M [false])
    (stripPass M [true]) (transferStripPass M) (stripPass M (b' :: L₁))
  have hχ := ((CommutesPass.passOne (cX := stripPass M (L₀ ++ [b]))).passKron (middleCut_commutes M hfin)).passKron
    (CommutesPass.passOne (cX := stripPass M (b' :: L₁)))
  have hfT := (hR.passComp hχ).passComp h3
  rw [← stripCap_gluing] at hfT
  refine commutesPass_of_mul_onto hκ hT hfT ?_ ?_
    (succ_mul_oneKron_of_onRange (stripPass_onRange M hfin _) (stripPass_onRange M hfin _))
  · have c1 := stripGluing_coiso M L₀ b false []
    have c2 : stripGluingFirst M b' L₁ * (stripGluingFirst M b' L₁)ᴴ = lamR pair ^ 2 • refBlock M (true :: b' :: L₁) :=
      stripGluing_coiso M [] true b' L₁
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, c1, c2, smul_kronecker, kronecker_smul, smul_smul]
  · rw [stripCap, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, refBlock_idem, refBlock_idem]

include hfin in
/-- The successive passage of two passages carried across maps is carried across their product. -/
theorem stripTheta_kron_commutes (T T' : List Bool) :
    CommutesPass (successiveCarrierPassage (stringPass M 1 0 T) (stringPass M 1 0 T'))
      (successiveCarrierPassage (stripPass M T) (stripPass M T')) (stripTheta M T ⊗ₖ stripTheta M T') := by
  exact (stripPass_commutes M hfin T).passKron (stripPass_commutes M hfin T')

include hfin in
/-- **(8a) at one number** (Lemma 15.42): for nonempty strings `S`, `S'` of legs the contraction at the place
`ε_{S,S'}` commutes with the passages of the fine classes of rows through the strings returning to the place
`p = γ_𝔯(e_{csup})` at one number of the coarse classes of columns. -/
theorem stringPass_capConcat : CapConcatPasses M (shoreKindCharts M) (listR 1) p1 (stringPass M 1 0) := by
  intro S₁ S₂ U h hS₁ hS₂
  subst h
  obtain ⟨L₀, b, rfl⟩ : ∃ L₀ b, S₁ = L₀ ++ [b] := by
    rcases List.eq_nil_or_concat S₁ with h0 | ⟨L, c, hc⟩
    · exact absurd h0 hS₁
    · exact ⟨L, c, by rw [hc, List.concat_eq_append]⟩
  obtain ⟨b', L₁, rfl⟩ : ∃ b' L₁, S₂ = b' :: L₁ := by
    cases S₂ with
    | nil => exact absurd rfl hS₂
    | cons c L => exact ⟨c, L, rfl⟩
  set X := (L₀ ++ [b]) ++ [false] with hX
  set Y := true :: b' :: L₁ with hY
  set U := (L₀ ++ [b]) ++ (b' :: L₁) with hU
  rw [passesHostMap_iff_commutesPass]
  have hs := strip_capConcat M (L₀ ++ [b]) (b' :: L₁) U rfl
  have dX := stripTheta_data M X
  have dY := stripTheta_data M Y
  have dU := stripTheta_data M U
  have hε : capConcatTo M (shoreKindCharts M) (listR 1) p1 (L₀ ++ [b]) (b' :: L₁) U rfl =
      (stripTheta M U)ᴴ * (stripCap M (L₀ ++ [b]) (b' :: L₁) * (stripTheta M X ⊗ₖ stripTheta M Y)) := by
    have hL : returning (shoreKindCharts M) (listR 1) p1 U *
        capConcatTo M (shoreKindCharts M) (listR 1) p1 (L₀ ++ [b]) (b' :: L₁) U rfl =
        capConcatTo M (shoreKindCharts M) (listR 1) p1 (L₀ ++ [b]) (b' :: L₁) U rfl := by
      unfold capConcatTo
      simp only [← Matrix.mul_assoc]
      rw [dU.E_idem]
    have hRt : capConcatTo M (shoreKindCharts M) (listR 1) p1 (L₀ ++ [b]) (b' :: L₁) U rfl *
        (returning (shoreKindCharts M) (listR 1) p1 X ⊗ₖ returning (shoreKindCharts M) (listR 1) p1 Y) =
        capConcatTo M (shoreKindCharts M) (listR 1) p1 (L₀ ++ [b]) (b' :: L₁) U rfl := by
      unfold capConcatTo
      rw [Matrix.mul_assoc, ← mul_kronecker_mul, dX.E_idem, dY.E_idem]
    have e : stripCap M (L₀ ++ [b]) (b' :: L₁) = stripTheta M U *
        capConcatTo M (shoreKindCharts M) (listR 1) p1 (L₀ ++ [b]) (b' :: L₁) U rfl *
        ((stripTheta M X)ᴴ ⊗ₖ (stripTheta M Y)ᴴ) := hs.symm
    have k1 : (stripTheta M U)ᴴ * stripTheta M U = returning (shoreKindCharts M) (listR 1) p1 U := by
      rw [dU.iso, one_smul]
    have k2 : ((stripTheta M X)ᴴ ⊗ₖ (stripTheta M Y)ᴴ) * (stripTheta M X ⊗ₖ stripTheta M Y) =
        returning (shoreKindCharts M) (listR 1) p1 X ⊗ₖ returning (shoreKindCharts M) (listR 1) p1 Y := by
      rw [← mul_kronecker_mul, dX.iso, dY.iso, one_smul, one_smul]
    rw [e]
    set TU := stripTheta M U with hTU
    set E := capConcatTo M (shoreKindCharts M) (listR 1) p1 (L₀ ++ [b]) (b' :: L₁) U rfl with hE
    set K' := (stripTheta M X)ᴴ ⊗ₖ (stripTheta M Y)ᴴ with hK'
    set K := stripTheta M X ⊗ₖ stripTheta M Y with hK
    have r : TUᴴ * (TU * E * K' * K) = (TUᴴ * TU) * E * (K' * K) := by simp only [Matrix.mul_assoc]
    rw [r, k1, k2, Matrix.mul_assoc, hRt, hL]
  rw [hε]
  have h1 := stripTheta_kron_commutes M hfin X Y
  have h2 := stripCap_commutes M hfin L₀ b b' L₁
  have h3 := stripPass_commutes_adj M hfin U
  exact (h1.passComp h2).passComp h3

end Corner

end Strip

section RowsPlace

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
  (hfin : FinitePowerRays (transportedProjection (Corner.transferAmbPass M 1) (Corner.transferRangeProj M 1 0)))

namespace Corner

include xfer roots conj keep positive d hfin in
/-- **(8a) for the passages of the fine classes of rows at every place** (Lemma 15.42 with Lemma 15.39). -/
theorem rowsPass_capConcat_place {N : ℕ} (sort : Fin N → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    CapConcatPasses M (shoreKindCharts M) sort pc (rowsPass M sort pc) :=
  rowsPass_capConcat M xfer roots conj keep positive d hfin (stringPass_capConcat M hfin) sort hpc

end Corner

end RowsPlace

end SymPlGH.Paper.Section15Steps
