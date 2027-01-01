module

public import SymPlGH.Core.GramComponentNormalizedSpectrum
public import SymPlGH.Problem.Dressed.DressedGramProjection
public import SymPlGH.Problem.Dressed.DressedTopGramAnchor

/-!
# The saturated quotient from the physical top Gram chart

The cap is an exact algebraic row sum of absolute values. Its
inverse normalizes the Gram. The positive spectral path recovers
the physical top projection and gives a saturated quotient of
the original interaction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Statement (qbarComplexNorm qbarComplexNorm_embed)
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open scoped Classical Matrix ComplexOrder

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- The top projection computed from the physical chart has
algebraic nonzero entries, and the pointwise quotient satisfies
all actual cross interaction relations. -/
theorem exists_dressedTopProjectionSaturatedQuotient
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    {shore : Fin 2} (large : 1 < Fintype.card (Dom shore))
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    {I : Type} [Fintype I]
    (C : GramComponentPhaseChart
      ((D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)).map qbarComplexEmbedding) I) :
    ∃ (top : Dom 0 × Dom 1 → Qbarˣ),
      (∀ p, qbarComplexEmbedding (top p : Qbar) =
        (C.componentTopProjection * (D.dressedCrossTable N).map qbarComplexEmbedding) p.1 p.2) ∧
      ∃ target : Dom 0 × Dom 1 → Qbarˣ,
        D.RespectsActualCrossRelations target ∧
        ∀ p, (target p : Qbar) = D.dressedCrossTable N p.1 p.2 / (top p : Qbar) := by
  let H := D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)
  let A := (D.dressedCrossTable N).map qbarComplexEmbedding
  let x : Dom 0 := Classical.choice inferInstance
  let a : Qbar := ∑ y : Dom 0, qbarComplexNorm (H x y)
  let normalizer := a⁻¹
  have aRead : qbarComplexEmbedding a = (C.cap : ℂ) := by
    change qbarComplexEmbedding (∑ y : Dom 0, qbarComplexNorm (H x y)) = _
    rw [map_sum]
    simp only [qbarComplexNorm_embed]
    rw [← Complex.ofReal_sum]
    exact congrArg Complex.ofReal (C.rowCap x)
  have aLive : a ≠ 0 := (map_ne_zero qbarComplexEmbedding).mp
    (aRead.trans_ne (Complex.ofReal_ne_zero.mpr C.positiveCap.ne'))
  have live : normalizer ≠ 0 := inv_ne_zero aLive
  have normRead : qbarComplexEmbedding normalizer = ((C.cap⁻¹ : ℝ) : ℂ) := by
    change qbarComplexEmbedding a⁻¹ = _
    rw [map_inv₀,aRead,Complex.ofReal_inv]
  let G := (normalizer • H).map qbarComplexEmbedding
  let cap := C.cap
  have normalized : G = cap⁻¹ • H.map qbarComplexEmbedding := by
    change (normalizer • H).map qbarComplexEmbedding = _
    rw [Matrix.map_smul' _ _ _ (map_mul qbarComplexEmbedding),normRead]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) cap⁻¹ (H.map qbarComplexEmbedding)).symm
  have gramRead : H.map qbarComplexEmbedding = A * Aᴴ := by
    change ((D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)).map qbarComplexEmbedding) = _
    rw [Matrix.map_mul,exactCrossAdjoint_complex]
  have psd : G.PosSemidef := by
    have scaled := normalized.trans (congrArg (fun K : Matrix (Dom 0) (Dom 0) ℂ => cap⁻¹ • K) gramRead)
    exact scaled.symm ▸ (Matrix.posSemidef_self_mul_conjTranspose A).smul
      (inv_nonneg.mpr C.positiveCap.le)
  have scale : H.map qbarComplexEmbedding = (cap : ℂ) • G := by
    calc
      _ = cap • G := by
        rw [normalized,smul_smul,mul_inv_cancel₀ C.positiveCap.ne',one_smul]
      _ = _ := RCLike.real_smul_eq_coe_smul (K := ℂ) cap G
  have positive := psd.eigenvalues_nonneg
  have bounded := C.rowSumChart.normalized_eigenvalues_le_one scale psd
  have cut := C.rowSumChart.unitCutoff_eq_weightedTop scale psd.isHermitian
  rw [← C.componentTopProjection_eq_weighted] at cut
  have readTop (p : Dom 0 × Dom 1) :
      (∑ i : Dom 0, if psd.isHermitian.eigenvalues i = 1 then
        (hermitianSpectralLine psd.isHermitian i * A) p.1 p.2 else 0) =
        (C.componentTopProjection * A) p.1 p.2 := by
    let E (i : Dom 0) := if psd.isHermitian.eigenvalues i = 1 then
      hermitianSpectralLine psd.isHermitian i else 0
    calc
      _ = ∑ i : Dom 0, (E i * A) p.1 p.2 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : psd.isHermitian.eigenvalues i = 1 <;> simp [E,h]
      _ = ((∑ i : Dom 0, E i) * A) p.1 p.2 := by rw [Matrix.sum_mul, Matrix.sum_apply]
      _ = _ := congrArg (fun P : Matrix (Dom 0) (Dom 0) ℂ => (P * A) p.1 p.2)
        ((hermitianCutoffProjection_eq_sum psd.isHermitian 1).symm.trans cut)
  have topLive (p : Dom 0 × Dom 1) :
      (∑ i : Dom 0, if psd.isHermitian.eigenvalues i = 1 then
        (hermitianSpectralLine psd.isHermitian i * A) p.1 p.2 else 0) ≠ 0 := by
    rw [readTop]
    exact D.dressedLeftTopProjection_zeroFree N relations zeroFree notHard C p.1 p.2
  obtain ⟨top,topRead,quotient⟩ := D.exists_dressedGramSaturatedQuotient large N relations zeroFree
    normalizer live psd.isHermitian positive bounded topLive
  exact ⟨top,fun p => (topRead p).trans (readTop p),quotient⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData
