module

public import SymPlGH.Paper.Section15StepsLiftsRealisationRealisable
public import SymPlGH.Paper.Section15StepsLiftsSandwichRealisableGen
public import SymPlGH.Paper.Section15StepsLiftsPassingRealisableGen

/-!
# Section 15.11, group D8: the realisations read out of realisable readouts are realisable, for charts with either
leg (Lemma 15.46)

For charts `K` over the coarse label wires of the shores (the charts of the shore and those with the legs
exchanged, Lemma 15.17(a)) whose legs obey the laws at the place (`LegPlaceLaws`):

* `rangeProj_realisableGen`: the range projection `ν⁻¹ ρ ρ^*` of a realisation `ρ = J A` read out of a realisable
  readout `J` is realisable.
* `passagesRealised_of_readoutGen`: the passages of the lift read through such a realisation are realisable.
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

open WordChart

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  (M : pair.ShoreMatrices C finite charts)
  (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  {N : ℕ} (sort : Fin (N + 1) → Bool)

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "LC" => KindCharts.listChart K sort
local notation "Ls" => KindCharts.legString K

include conj keep in
/-- **Lemma 15.46, the range projection of a realisation read out of a realisable readout is realisable**:
`ν⁻¹ ρ ρ^* = (ν λ₀)⁻¹ J S_host^* S_host J^*`, `ρ = J A`, for charts `K` whose legs obey the laws at the
place. -/
theorem rangeProj_realisableGen {pc : G → ℂ} (L : LegPlaceLaws K sort pc) {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {Xc : WordChart LP Xo} (hX : Xc.Realisable Xc 1)
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (n : ℕ)
    (Jm : Matrix (G × strType q (realPow n)) ((G × strType q [false]) × (Xo × (G × strType q [true]))) ℂ)
    (hJ : (((LC).tensor (Ls [false])).tensor (Xc.tensor ((LC).tensor (Ls [true])))).Realisable
      ((LC).tensor (Ls (realPow n))) Jm)
    (h0 : (Xc.tensor ((LC).tensor (Ls (padded [])))).Realisable (((LC).tensor (Ls (padded []))).tensor Xc) (cX []))
    (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap K sort pc * (legCap K sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hQ : legHs K sort pc * legHs K sort pc = legHs K sort pc)
    (ν : ℝ) (hν : ν ≠ 0)
    (hνK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = (ν : ℂ))
    (hlamK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = lam) :
    K.Realisable sort (realPow n) (realPow n)
      (((ν : ℂ)⁻¹) • ((Jm * liftEncodingGen (K := K) Y) * (Jm * liftEncodingGen (K := K) Y)ᴴ)) := by
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  obtain ⟨t, ht, het⟩ := inv_mul_mem_field (D := D) (ν : ℂ) lam hν' hlam hνK hlamK
  have hS := hostSandwich_realisableGen M K conj keep sort L hX h0
  have hJa := hJ.adjoint C conj keep
  have hSa := hS.adjoint C conj keep
  have h := ((((hJa.comp hS).comp hSa).comp hJ).smul ht)
  refine h.of_eq ?_
  set Sm := hostSandwichGen (K := K) (M := M) (pc := pc) (liftHostPassGen (K := K) (M := M) (sort := sort) cX) with hSm
  have hA := hostSandwich_gramGen Y lam hlam hgram hP hQ
  rw [← hSm] at hA
  rw [het, Matrix.conjTranspose_mul, show Jm * liftEncodingGen (K := K) Y * ((liftEncodingGen (K := K) Y)ᴴ * Jmᴴ) =
      Jm * (liftEncodingGen (K := K) Y * (liftEncodingGen (K := K) Y)ᴴ) * Jmᴴ by simp only [Matrix.mul_assoc], ← hA, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, mul_inv]
  simp only [Matrix.mul_assoc]

include conj keep in
/-- **Lemma 15.46, the passages of a lift read through a realisation read out of a realisable readout are
realisable** (`PassagesRealisedGen`), for charts `K` whose legs obey the laws at the place:
`ν⁻¹ ε (1 ⊗ ρ) R_T (ρ^* ⊗ 1) ε^* = (ν λ₀)⁻¹ ε (1 ⊗ J)(1 ⊗ S_host^*) S_T (J^* ⊗ 1) ε^*`, `ρ = J A`. -/
theorem passagesRealised_of_readoutGen {pc : G → ℂ} (L : LegPlaceLaws K sort pc) {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {Xc : WordChart LP Xo} (hX : Xc.Realisable Xc 1)
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (n : ℕ)
    (Jm : Matrix (G × strType q (realPow n)) ((G × strType q [false]) × (Xo × (G × strType q [true]))) ℂ)
    (hJ : (((LC).tensor (Ls [false])).tensor (Xc.tensor ((LC).tensor (Ls [true])))).Realisable
      ((LC).tensor (Ls (realPow n))) Jm)
    (hcX : ∀ T : List Bool,
      (Xc.tensor ((LC).tensor (Ls (padded T)))).Realisable (((LC).tensor (Ls (padded T))).tensor Xc) (cX T))
    (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap K sort pc * (legCap K sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hQ : legHs K sort pc * legHs K sort pc = legHs K sort pc)
    (ν : ℝ) (hν : ν ≠ 0)
    (hνK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = (ν : ℂ))
    (hlamK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = lam) :
    PassagesRealisedGen (K := K) Y n (Jm * liftEncodingGen (K := K) Y) ν := by
  intro T
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  obtain ⟨t, ht, het⟩ := inv_mul_mem_field (D := D) (ν : ℂ) lam hν' hlam hνK hlamK
  have hU := Realisable.one_tensor_one L.listChart_one_realisable (L.legString_wire T)
  have hS := hostSandwich_realisableGen M K conj keep sort L hX (hcX [])
  have hST := stringSandwich_realisableGen M K conj keep sort L hX T (hcX T)
  have a := (hJ.adjoint C conj keep).tensor hU
  have c := hU.tensor (hS.adjoint C conj keep)
  have d := hU.tensor hJ
  have e1 := L.strConcat_realisable T (realPow n)
  have e2 := (L.strConcat_realisable (realPow n) T).adjoint C conj keep
  have h := ((((((e2.comp a).comp hST).comp c).comp d).comp e1).smul ht)
  refine h.of_eq ?_
  set A := liftEncodingGen (K := K) Y with hAdef
  set ST := stringSandwichGen (K := K) (M := M) (pc := pc) (liftStringPassGen (K := K) (M := M) (sort := sort) cX T) with hSTdef
  set Sm := hostSandwichGen (K := K) (M := M) (pc := pc) (liftHostPassGen (K := K) (M := M) (sort := sort) cX) with hSm
  have hc := stringSandwich_compressGen Y lam hlam hgram hP hQ T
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
