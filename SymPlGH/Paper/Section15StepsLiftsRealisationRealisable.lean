module

public import SymPlGH.Paper.Section15StepsLiftsSandwichRealisable

/-!
# Section 15.11, group D8: a realisation read out of a realisable readout is realisable (Lemma 15.46)

Let `J : H ⊗ X ⊗ M → 𝒩 ⊗ (Vᵛ V Vᵛ V)^n` be realisable and `ρ = J A` the realisation it reads out of the lift,
`A` the encoding of the lift by the cap of the leg. By (60c), `A A^* = λ₀⁻¹ S_host^* S_host` and
`(1 ⊗ A) R_T (A^* ⊗ 1) = λ₀⁻¹ (1 ⊗ S_host^*) S_T`, with the sandwiches `S_host`, `S_T` realisable
(`Section15StepsLiftsSandwichRealisable`). Hence:

* `rangeProj_realisable`: the idempotent `E = ν⁻¹ ρ ρ^* = (ν λ₀)⁻¹ J S_host^* S_host J^*` is realisable;
* `passagesRealised_of_readout`: the passages of the lift read through `ρ` are realisable
  (`PassagesRealised`): `ν⁻¹ ε (1 ⊗ ρ) R_T (ρ^* ⊗ 1) ε^* = (ν λ₀)⁻¹ ε (1 ⊗ J)(1 ⊗ S_host^*) S_T (J^* ⊗ 1) ε^*`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open WordChart SymPlGH.Evaluation.Odd.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  {N : ℕ} (sort : Fin (N + 1) → Bool)

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "K" => shoreKindCharts M
local notation "LC" => KindCharts.listChart (shoreKindCharts M) sort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

/-- **The scalar `(ν λ₀)⁻¹` is in the field** when `ν` and `λ₀` are nonzero and in the field. -/
theorem inv_mul_mem_field (ν lam : ℂ) (hν : ν ≠ 0) (hlam : lam ≠ 0)
    (hνK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = ν)
    (hlamK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = lam) :
    ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = (ν * lam)⁻¹ := by
  obtain ⟨a, ha⟩ := hνK
  obtain ⟨b, hb⟩ := hlamK
  refine ⟨(a * b)⁻¹, ?_, ?_⟩
  · intro h
    have e := congrArg D.presentation.field.complexEmbedding h
    rw [map_zero, map_inv₀, map_mul, ha, hb] at e
    exact inv_ne_zero (mul_ne_zero hν hlam) e
  · rw [map_inv₀, map_mul, ha, hb]

include xfer conj keep in
/-- **Lemma 15.46, the range projection of a realisation read out of a realisable readout is realisable**:
`ν⁻¹ ρ ρ^* = (ν λ₀)⁻¹ J S_host^* S_host J^*`, `ρ = J A`. -/
theorem rangeProj_realisable (hunit : UnitRealisable (M := M) (sort := sort))
    (hconc : ConcatsRealisable (M := M) (sort := sort)) (positive : 0 < q) {pc : G → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {Xc : WordChart LP Xo} (hX : Xc.Realisable Xc 1)
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (n : ℕ)
    (Jm : Matrix (G × strType q (realPow n)) ((G × strType q [false]) × (Xo × (G × strType q [true]))) ℂ)
    (hJ : (((LC).tensor (Ls [false])).tensor (Xc.tensor ((LC).tensor (Ls [true])))).Realisable
      ((LC).tensor (Ls (realPow n))) Jm)
    (hHs : (K).Realisable sort [false] [false] (legHs (K) sort pc))
    (hMs : (K).Realisable sort [true] [true] (legMs (q := q) sort pc))
    (h0 : (Xc.tensor ((LC).tensor (Ls (padded [])))).Realisable (((LC).tensor (Ls (padded []))).tensor Xc) (cX []))
    (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap (K) sort pc * (legCap (K) sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hQ : legHs (K) sort pc * legHs (K) sort pc = legHs (K) sort pc)
    (ν : ℝ) (hν : ν ≠ 0)
    (hνK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = (ν : ℂ))
    (hlamK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = lam) :
    (K).Realisable sort (realPow n) (realPow n)
      (((ν : ℂ)⁻¹) • ((Jm * liftEncoding Y) * (Jm * liftEncoding Y)ᴴ)) := by
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  obtain ⟨t, ht, het⟩ := inv_mul_mem_field (D := D) (ν : ℂ) lam hν' hlam hνK hlamK
  have hS := hostSandwich_realisable M xfer conj keep sort hunit hconc positive hX hHs hMs h0
  have hJa := hJ.adjoint C conj keep
  have hSa := hS.adjoint C conj keep
  have h := ((((hJa.comp hS).comp hSa).comp hJ).smul ht)
  refine h.of_eq ?_
  set Sm := hostSandwich (M := M) (pc := pc) (liftHostPass (M := M) (sort := sort) cX) with hSm
  have hA := hostSandwich_gram Y lam hlam hgram hP hQ
  rw [← hSm] at hA
  rw [het, Matrix.conjTranspose_mul, show Jm * liftEncoding Y * ((liftEncoding Y)ᴴ * Jmᴴ) =
      Jm * (liftEncoding Y * (liftEncoding Y)ᴴ) * Jmᴴ by simp only [Matrix.mul_assoc], ← hA, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, mul_inv]
  simp only [Matrix.mul_assoc]

include xfer conj keep in
/-- **Lemma 15.46, the passages of a lift read through a realisation read out of a realisable readout are
realisable** (`PassagesRealised`):
`ν⁻¹ ε (1 ⊗ ρ) R_T (ρ^* ⊗ 1) ε^* = (ν λ₀)⁻¹ ε (1 ⊗ J)(1 ⊗ S_host^*) S_T (J^* ⊗ 1) ε^*`, `ρ = J A`. -/
theorem passagesRealised_of_readout (hunit : UnitRealisable (M := M) (sort := sort))
    (hconc : ConcatsRealisable (M := M) (sort := sort)) (positive : 0 < q) {pc : G → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {Xc : WordChart LP Xo} (hX : Xc.Realisable Xc 1)
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (n : ℕ)
    (Jm : Matrix (G × strType q (realPow n)) ((G × strType q [false]) × (Xo × (G × strType q [true]))) ℂ)
    (hJ : (((LC).tensor (Ls [false])).tensor (Xc.tensor ((LC).tensor (Ls [true])))).Realisable
      ((LC).tensor (Ls (realPow n))) Jm)
    (hHs : (K).Realisable sort [false] [false] (legHs (K) sort pc))
    (hMs : (K).Realisable sort [true] [true] (legMs (q := q) sort pc))
    (hcX : ∀ T : List Bool,
      (Xc.tensor ((LC).tensor (Ls (padded T)))).Realisable (((LC).tensor (Ls (padded T))).tensor Xc) (cX T))
    (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap (K) sort pc * (legCap (K) sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hQ : legHs (K) sort pc * legHs (K) sort pc = legHs (K) sort pc)
    (ν : ℝ) (hν : ν ≠ 0)
    (hνK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = (ν : ℂ))
    (hlamK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = lam) :
    PassagesRealised Y n (Jm * liftEncoding Y) ν := by
  intro T
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  obtain ⟨t, ht, het⟩ := inv_mul_mem_field (D := D) (ν : ℂ) lam hν' hlam hνK hlamK
  have hU := Realisable.one_tensor_one (listChart_wire (M := M) xfer positive sort)
    (legString_wire (M := M) C positive T)
  have hS := hostSandwich_realisable M xfer conj keep sort hunit hconc positive hX hHs hMs (hcX [])
  have hST := stringSandwich_realisable M xfer conj keep sort hunit hconc positive hX hHs hMs T (hcX T)
  have a := (hJ.adjoint C conj keep).tensor hU
  have c := hU.tensor (hS.adjoint C conj keep)
  have d := hU.tensor hJ
  have e1 := hconc T (realPow n)
  have e2 := (hconc (realPow n) T).adjoint C conj keep
  have h := ((((((e2.comp a).comp hST).comp c).comp d).comp e1).smul ht)
  refine h.of_eq ?_
  set A := liftEncoding Y with hAdef
  set ST := stringSandwich (M := M) (pc := pc) (liftStringPass (M := M) (sort := sort) cX T) with hSTdef
  set Sm := hostSandwich (M := M) (pc := pc) (liftHostPass (M := M) (sort := sort) cX) with hSm
  have hc := stringSandwich_compress Y lam hlam hgram hP hQ T
  rw [← hSm, ← hSTdef] at hc
  have k1 : (1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (Jm * A) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Jm) * ((1 : Matrix (G × strType q T) _ ℂ) ⊗ₖ A) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have k2 : (Jm * A)ᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ) =
      (Aᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
        (Jmᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have k3 : ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (Jm * A)) * Y.R T *
      ((Jm * A)ᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Jm) *
        (((1 : Matrix (G × strType q T) _ ℂ) ⊗ₖ A) * Y.R T * (Aᴴ ⊗ₖ (1 : Matrix (G × strType q T) _ ℂ))) *
        (Jmᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := by
    rw [k1, k2]; simp only [Matrix.mul_assoc]
  rw [k3, ← hc, het, mul_inv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps
