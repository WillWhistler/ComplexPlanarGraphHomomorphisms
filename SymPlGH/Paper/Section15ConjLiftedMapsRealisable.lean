module

public import SymPlGH.Paper.Section15ConjPassRealisable
public import SymPlGH.Paper.Section15ConjFineMap

/-!
# Section 15.11 and Lemma 15.66: the maps of `𝔉₁` with the conjugate passages are realisable

The conjugate `ū` of the passage of Step 1 is realisable (Lemma 15.66), so every map composed of the generators of
`𝔉₁` and of `ū` is realisable, and the lift of such a map between objects of grade zero, read through the
realisations, is realisable (Lemma 15.46, (10b)), as for the maps of `𝔉₀`.

* `FineMapC.stringRealisableC`: **every map of `FineMapC` is realisable**.
* `liftedMap_realised_realisableC`: **the lift of a map of `F0MapC`, read through the realisations, is realisable**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open WordChart SymPlGH.Evaluation.Odd.Record MarkedRectangularOperator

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
  (d : FineCodeData M.X S.charts.right S.charts.left)

include xfer conj keep in
/-- **Every map of `𝔉₁` with the conjugate passages is realisable** (Lemmas 15.43, 15.66): by induction on the
generators, the conjugate passage `ū` being realisable. -/
theorem FineMapC.stringRealisableC {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {L L' : List FineLetter} {g : Matrix (stringWire d L') (stringWire d L) ℂ}
    (hg : FineMapC M d sort pc FP L L' g) : StringRealisable M d L L' g := by
  induction hg with
  | mul b => exact strMul_realisable M xfer conj keep d b
  | unit b => exact strUnit_realisable M xfer conj keep d b
  | pass i j => exact strPass_realisable M xfer conj keep d i j
  | passConj i j => exact strPassConj_realisable M xfer conj keep d i j
  | cup b du => exact strCup_realisable M xfer conj keep d b du
  | anchored L e he => exact he.1
  | objProj L Pz e _ _ _ hr _ => exact hr
  | id L => exact fineToLocal_zero xfer (stringWire_one_mem d L)
  | @comp L₁ L₂ L₃ f₁ g₁ _ _ hf hg =>
    have hf' : (stringWC M (d := d) L₁).Realisable (stringWC M (d := d) L₂) f₁ := hf
    have hg' : (stringWC M (d := d) L₂).Realisable (stringWC M (d := d) L₃) g₁ := hg
    exact hf'.comp hg'
  | @adjoint L₁ L₂ f₁ _ hf =>
    have hf' : (stringWC M (d := d) L₁).Realisable (stringWC M (d := d) L₂) f₁ := hf
    exact hf'.adjoint C conj keep
  | juxt _ _ h₁ h₂ => exact stringRealisable_juxt h₁ h₂

local notation "LC" sort => KindCharts.listChart (shoreKindCharts M) sort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

include xfer roots conj keep in
/-- **The lift of a map of `𝔉₀` with the conjugate passages, read through the realisations, is realisable** (Lemma 15.46): for a map `f : X → X'`
of `𝔉₀` between objects of grade zero at a place, with lifts `Y`, `Y'` and the lift `f^♮`, the map
`ρ_{X'} f^♮ ρ_X^*` from `𝒩 ⊗ (Vᵛ V Vᵛ V)^n` to `𝒩 ⊗ (Vᵛ V Vᵛ V)^{n'}` is realisable. -/
theorem liftedMap_realised_realisableC (positive : 0 < q) {N : ℕ} (sort : Fin (N + 1) → Bool)
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (X X' : GradeZeroRange M d sort pc (fun T => FPc (padded T))) (Y : Lifted X) (Y' : Lifted X')
    {f : Matrix X'.Xo X.Xo ℂ} (hf : F0MapC X X' f) (fl : Matrix Y'.Λ.L Y.Λ.L ℂ) (hfl : IsLiftOf Y Y' f fl) :
    (shoreKindCharts M).Realisable sort (realPow (wordLen X.word)) (realPow (wordLen X'.word))
      (realOf (placeReadout M d sort pc FPc) Y' * fl * (realOf (placeReadout M d sort pc FPc) Y)ᴴ) := by
  obtain ⟨g, hg, -, rfl⟩ := hf
  obtain ⟨hP, hPh, hQ, lam, hlam, hgram, hlamK⟩ := place_leg_facts M sort hpc
  obtain ⟨-, hlam0⟩ := place_legCap_gram hpc
  have hl0 : ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast hlam0.ne'
  have hl0K : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t =
      ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) :=
    ⟨(pair.rightSupport.card : D.presentation.field.K) * pair.leftSupport.card * (q : D.presentation.field.K)⁻¹, by
      rw [map_mul, map_mul, map_inv₀, map_natCast, map_natCast, map_natCast]; push_cast; rfl⟩
  have hPr := GradeZeroRange.inclProj_realisable M xfer d sort X
  have hPr' := GradeZeroRange.inclProj_realisable M xfer d sort X'
  have hX := rangeChart_wire X.iso hPr
  have hι := rangeChart_incl X.iso hPr
  have hιa := rangeChart_incl_adjoint X.iso hPr
  have hLC := listChart_wire (M := M) xfer positive sort
  have hH := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false])
  have hM := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  have hJ := stringJ_realisable M xfer roots conj keep d sort positive hpc (fun T => FPc (padded T)) _ hl0 hl0K X.word
  have hJ' := stringJ_realisable M xfer roots conj keep d sort positive hpc (fun T => FPc (padded T)) _ hl0 hl0K X'.word
  have hgR : (stringWC M (d := d) X.word).Realisable (stringWC M (d := d) X'.word) g :=
    FineMapC.stringRealisableC M xfer conj keep d hg
  have hmid := hH.tensor ((hgR.comp hPr').tensor hM)
  have h0 : ((rangeChart (stringWC M (d := d) X.word) X.incl X.iso).tensor
      (((shoreKindCharts M).listChart sort).tensor (Ls (padded [])))).Realisable
      ((((shoreKindCharts M).listChart sort).tensor (Ls (padded []))).tensor
        (rangeChart (stringWC M (d := d) X.word) X.incl X.iso)) (X.pass []) := by
    have hY := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive (padded []))
    have r1 := hX.tensor (kindList_returning_realisable M xfer roots conj keep sort positive hpc (padded []))
    have r2 := hι.tensor hY
    have r3 := stringThrough_realisable M xfer conj keep d sort positive (fun T => FPc (padded T)) [] X.word
    have r4 := hY.tensor hιa
    exact (((r1.comp r2).comp r3).comp r4).of_eq (by unfold GradeZeroRange.pass; simp only [Matrix.mul_assoc])
  have hS := hostSandwich_realisable M xfer conj keep sort (unitRealisable_kinds M xfer roots sort)
    (concatsRealisable_kinds M xfer roots conj keep sort positive) positive hX
    (legHs_realisable M xfer roots conj keep sort positive hpc) (legMs_realisable M xfer roots conj keep sort positive hpc) h0
  have hSS := ((hH.tensor (hιa.tensor hM)).comp (hS.comp (hS.adjoint C conj keep))).comp (hH.tensor (hι.tensor hM))
  obtain ⟨t, ht, het⟩ : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = lam⁻¹ := by
    obtain ⟨a, ha⟩ := hlamK
    refine ⟨a⁻¹, ?_, by rw [map_inv₀, ha]⟩
    intro h0; rw [inv_eq_zero] at h0; rw [h0, map_zero] at ha; exact hlam ha.symm
  have tot := ((((hJ.adjoint C conj keep).comp hSS).comp hmid).comp hJ').smul ht
  refine tot.of_eq ?_
  have hA := liftEncoding_mul_lift_of Y Y' (X'.inclᴴ * g * X.incl) fl (isLiftOf_conjTranspose hpc hfl)
  have hG := hostSandwich_gram Y lam hlam hgram hP hQ
  unfold realOf
  have hK : ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ) ⊗ₖ
        (X'.incl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ))) *
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ) ⊗ₖ
        ((X'.inclᴴ * g * X.incl) ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ))) =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ) ⊗ₖ
        ((X'.incl * X'.inclᴴ * g) ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ))) *
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ) ⊗ₖ
        (X.incl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ))) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_assoc, Matrix.one_mul]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_one]
  symm
  calc _ = placeReadout M d sort pc FPc X'.word * (((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ) ⊗ₖ
        (X'.incl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ))) *
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ) ⊗ₖ
        ((X'.inclᴴ * g * X.incl) ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ)))) *
        (liftEncoding Y * (liftEncoding Y)ᴴ) *
        ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ) ⊗ₖ
        (X.inclᴴ ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ))) *
        (placeReadout M d sort pc FPc X.word)ᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (liftEncoding Y') fl, hA]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hK, ← hG, het]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps
