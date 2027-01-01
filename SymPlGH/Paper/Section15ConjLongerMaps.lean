module

public import SymPlGH.Paper.Section15ConjLiftsConcrete
public import SymPlGH.Paper.Section15StepsBundlesLongerStrings
public import SymPlGH.Paper.Section15StepsBundlesLongerListsMaps

/-!
# Section 15.11, Lemmas 15.56 and 15.66: the maps with the conjugate passages and the passages of the further lists

The maps of `FineMapC` and of `F0MapC` (the maps of `𝔉₁` and `𝔉₀` with the conjugate passages `ū` of Step 1,
Lemma 15.66) commute with the passages of the further lists, and their lifts over the longer lists are read as for
the maps of `𝔉₀` (Lemma 15.56):

* `Corner.fineMap_rho_naturalC`, `Corner.objRhoOf_naturalC`: naturality for the passages of the further lists;
* `Corner.F0MapC.of_longerC`, `Corner.F0MapC.to_longerC`: the maps of `F0MapC` over the longer lists and over `𝒩`;
* `longerString_mapsC`, `longer_mapsC`: Lemma 15.56 (vi), the lifted maps, for strings and for objects of grade zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Rho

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
  {N Pt : ℕ} (t : Fin Pt → Bool)

namespace Corner

include xfer roots conj keep positive in
/-- **The maps of `𝔉₁` with the conjugate passages commute with the passages of the further lists** (Lemma 15.56): at a place `p_c` of `𝒩`, for
a map `g : L → L'` of `𝔉₁` with the conjugate passages and further lists `ℛ`, the passages of the further lists through the two strings satisfy
`ρ_{L'} (g ⊗ 1) = (1 ⊗ g) ρ_L`. -/
theorem fineMap_rho_naturalC {s : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup s → ℂ} (hpc : IsPlace M s pc)
    {L L' : List FineLetter} {g : Matrix (stringWire d L') (stringWire d L) ℂ}
    (hg : FineMapC M d s pc (fun T => bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) L L' g) :
    listRhoPass (shoreFamily M) t (wordCarrier M d L') *
        (g ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ g) *
        listRhoPass (shoreFamily M) t (wordCarrier M d L) := by
  have hR := stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := colCut_capConcat_place M xfer roots conj keep positive
  have hnat := FineMapC.stringNaturalC (finePasses39_bothSides M xfer roots conj keep positive d hR hC
    (N := Pt + N) (CodeFamily.appendSort t s) (isPlace_appended M s t hpc))
    (fun i j => Corner.stringNatural_passConj_bothSides (N := Pt + N) M xfer roots conj keep positive d
      (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) i j) hg.transfer []
  have hFP : ∀ (T : List Bool) (b : Bool),
      PassBeside (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
        (finePassOf (bothSidesFP (N := Pt + N) M xfer roots conj keep positive d (CodeFamily.appendSort t s)
          (isPlace_appended M s t hpc) (padded T)) b)
        (finePassOf (bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) b)
        (listRhoPass (shoreFamily M) t (fineCarrier M d b)) :=
    fun T b => finePassOf_appended M xfer roots conj keep positive d t hpc (padded T) b
  have h₁ := cutString_appended M d t hpc hFP [] L
  have h₂ := cutString_appended M d t hpc hFP [] L'
  have hu := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded []))
  have hK := PassBeside.natural hu.1 h₁ h₂ g hnat
  set FP := fun T : List Bool => bothSidesFP M xfer roots conj keep positive d s hpc (padded T)
  have hh : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (finePassOf (FP []) b) a a')ᴴ =
      passageBlock (finePassOf (FP []) b) a a' := by
    intro b; cases b
    · exact (FP []).blocks_hermL
    · exact (FP []).blocks_hermR
  have htw : ∀ b, Transparent (finePassOf (FP []) b) (FP []).seed := by
    intro b; cases b
    · exact (FP []).seed_transparentL
    · exact (FP []).seed_transparentR
  have htC : ∀ L₀ : List FineLetter, Transparent (stringThrough M d s pc FP [] L₀ *
      ((1 : Matrix (stringWire d L₀) (stringWire d L₀) ℂ) ⊗ₖ returning (shoreKindCharts M) s pc (padded [])))
      (FP []).seed := by
    intro L₀ a b
    rw [passageBlock_mul_cut, ← Matrix.mulVec_mulVec, (FP []).seed_mem]
    exact stringPass_transparent_of d (fun b => finePassOf (FP []) b) hh htw L₀ a b
  exact natural_of_transparent _ _ _ _ g (FP []).seed_ne (htC L) (htC L') hK

include xfer roots conj keep positive in
/-- **The maps of `𝔉₀` with the conjugate passages commute with the passages of the further lists through the objects** (Lemma 15.56): at a
place `p_c` of `𝒩`, for objects `X`, `X₂` of grade zero, a map `f : X → X₂` of `𝔉₀` with the conjugate passages and further lists `ℛ`, the
passages `q_X` of the further lists through the objects satisfy `q_{X₂} (f ⊗ 1) = (1 ⊗ f) q_X`, when the passages
over `𝒩' = 𝒩 ⊗ ℛ` keep the object `X`. -/
theorem objRhoOf_naturalC {s : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup s → ℂ} (hpc : IsPlace M s pc)
    {X X₂ : GradeZeroRange M d s pc (fun T => bothSidesFP M xfer roots conj keep positive d s hpc (padded T))}
    (hk' : (GradeZeroRange.longer M d t X (fun T => bothSidesFP (N := Pt + N) M xfer roots conj keep positive d
      (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll)
    {f : Matrix X₂.Xo X.Xo ℂ} (hf : F0MapC X X₂ f) :
    objRhoOf M d X₂.word X₂.incl t * (f ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ f) * objRhoOf M d X.word X.incl t := by
  obtain ⟨g, hg, hcomm, rfl⟩ := hf
  have hFP : ∀ (T : List Bool) (b : Bool),
      PassBeside (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
        (finePassOf (bothSidesFP (N := Pt + N) M xfer roots conj keep positive d (CodeFamily.appendSort t s)
          (isPlace_appended M s t hpc) (padded T)) b)
        (finePassOf (bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) b)
        (listRhoPass (shoreFamily M) t (fineCarrier M d b)) :=
    fun T b => finePassOf_appended M xfer roots conj keep positive d t hpc (padded T) b
  have hB := fineMap_rho_naturalC M xfer roots conj keep positive d t hpc hg
  have hQ := objRho_comm M d t hpc hFP X hk'
  change objRhoOf M d X₂.word X₂.incl t * ((X₂.inclᴴ * g * X.incl) ⊗ₖ
      (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) =
    ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ (X₂.inclᴴ * g * X.incl)) *
      objRhoOf M d X.word X.incl t
  set B := listRhoPass (shoreFamily M) t (wordCarrier M d X.word)
  set B₂ := listRhoPass (shoreFamily M) t (wordCarrier M d X₂.word)
  set I1 := (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)
  have e1 : X₂.incl * (X₂.inclᴴ * g * X.incl) = g * X.incl := by
    calc X₂.incl * (X₂.inclᴴ * g * X.incl) = (X₂.incl * X₂.inclᴴ) * g * X.incl := by
          simp only [Matrix.mul_assoc]
      _ = g * X.incl * (X.inclᴴ * X.incl) := by
          rw [show X₂.incl * X₂.inclᴴ * g = g * (X.incl * X.inclᴴ) from hcomm.symm]
          simp only [Matrix.mul_assoc]
      _ = g * X.incl := by rw [X.iso, Matrix.mul_one]
  have hkeep : (I1 ⊗ₖ (X.incl * X.inclᴴ)) * B * (X.incl ⊗ₖ I1) = B * (X.incl ⊗ₖ I1) := by
    rw [hQ, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_assoc, X.iso, Matrix.mul_one, Matrix.mul_one]
  unfold objRhoOf
  calc (I1 ⊗ₖ X₂.inclᴴ) * B₂ * (X₂.incl ⊗ₖ I1) * ((X₂.inclᴴ * g * X.incl) ⊗ₖ I1)
      = (I1 ⊗ₖ X₂.inclᴴ) * (B₂ * (g ⊗ₖ I1)) * (X.incl ⊗ₖ I1) := by
        rw [Matrix.mul_assoc _ (X₂.incl ⊗ₖ I1), ← mul_kronecker_mul, e1, Matrix.mul_one,
          show (g * X.incl) ⊗ₖ I1 = (g ⊗ₖ I1) * (X.incl ⊗ₖ I1) by rw [← mul_kronecker_mul, Matrix.mul_one]]
        simp only [Matrix.mul_assoc]
    _ = (I1 ⊗ₖ (X₂.inclᴴ * g)) * B * (X.incl ⊗ₖ I1) := by
        rw [hB, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]
    _ = (I1 ⊗ₖ (X₂.inclᴴ * g)) * ((I1 ⊗ₖ (X.incl * X.inclᴴ)) * B * (X.incl ⊗ₖ I1)) := by
        rw [hkeep]; simp only [Matrix.mul_assoc]
    _ = (I1 ⊗ₖ (X₂.inclᴴ * g * X.incl)) * ((I1 ⊗ₖ X.inclᴴ) * B * (X.incl ⊗ₖ I1)) := by
        simp only [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]

section Longer

variable {s : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup s → ℂ} (hpc : IsPlace M s pc)

local notation "FPs" => fun T : List Bool => bothSidesFP M xfer roots conj keep positive d s hpc (padded T)
local notation "FPl" => fun T : List Bool => bothSidesFP (N := Pt + N) M xfer roots conj keep positive d
  (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)

/-- **A map of `𝔉₀` with the conjugate passages between objects of grade zero read over the longer lists is one over
`𝒩`.** -/
theorem F0MapC.of_longerC {X X₂ : GradeZeroRange M d s pc FPs} {f : Matrix X₂.Xo X.Xo ℂ}
    (hf : F0MapC (GradeZeroRange.longer M d t X FPl) (GradeZeroRange.longer M d t X₂ FPl) f) :
    F0MapC X X₂ f :=
  (F0MapC.reindex_iff _).1 hf

/-- **A map of `𝔉₀` with the conjugate passages over `𝒩` is one between the objects read over the longer lists.** -/
theorem F0MapC.to_longerC {X X₂ : GradeZeroRange M d s pc FPs} {f : Matrix X₂.Xo X.Xo ℂ} (hf : F0MapC X X₂ f) :
    F0MapC (GradeZeroRange.longer M d t X FPl) (GradeZeroRange.longer M d t X₂ FPl) f :=
  (F0MapC.reindex_iff _).2 hf

end Longer

end Corner

end Rho

section Maps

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
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin Pt → Bool) {pc : (shoreFamily M).Tup s → ℂ}

/-- **Lemma 15.56 (vi), the lifted maps of `𝔉₁`**: for a map `g` of `𝔉₁` from a string `L` to a string `L'`, the lift
of `g` over `𝒩` is `i₂^* (g ⊗ 1) i₁` and its lift over `𝒩' = 𝒩 ⊗ ℛ` is that lift beside the identity of `ℛ`. -/
theorem longerString_mapsC (hpc : IsPlace M s pc) {L L' : List FineLetter}
    {L₁ L₂ : Type} [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (i₁ : Matrix (stringWire d L × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
      L₁ ℂ)
    (hi₁ : i₁ᴴ * i₁ = 1)
    (hii₁ : i₁ * i₁ᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L))
    (i₂ : Matrix (stringWire d L' × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])))
      L₂ ℂ)
    (hi₂ : i₂ᴴ * i₂ = 1)
    (hii₂ : i₂ * i₂ᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      (cutStringThrough (M := M) (d := d) (sort := s) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [] L'))
    (g : Matrix (stringWire d L') (stringWire d L) ℂ)
    (hg : FineMapC M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) L L' g) :
    IsLiftOf (stringBaseLift M xfer roots conj keep positive d s hpc L i₁ hi₁ hii₁)
        (stringBaseLift M xfer roots conj keep positive d s hpc L' i₂ hi₂ hii₂) g
        (i₂ᴴ * (g ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
          (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) * i₁) ∧
      IsLiftOf (longerStringLift M xfer roots conj keep positive d s t hpc L i₁ hi₁ hii₁)
        (longerStringLift M xfer roots conj keep positive d s t hpc L' i₂ hi₂ hii₂) g
        ((i₂ᴴ * (g ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
          (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) * i₁) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) := by
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  have hfh := FineMapC.stringNaturalC (Corner.finePasses39_bothSides M xfer roots conj keep positive d hR hC s hpc)
    (fun i j => Corner.stringNatural_passConj_bothSides M xfer roots conj keep positive d
      s hpc i j) hg []
  have hfh' := FineMapC.stringNaturalC (Corner.finePasses39_bothSides M xfer roots conj keep positive d hR hC
    (N := Pt + (n + 1)) (CodeFamily.appendSort t s) (isPlace_appended M s t hpc))
    (fun i j => Corner.stringNatural_passConj_bothSides (N := Pt + (n + 1)) M xfer roots conj keep positive d
      (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) i j) hg.transfer []
  have hρ := Corner.fineMap_rho_naturalC M xfer roots conj keep positive d t hpc hg
  have hq : (longerStrPassN M d s t L')ᴴ *
      ((g ⊗ₖ (1 : Matrix ((shoreFamily M).Tup s × strType q [true]) ((shoreFamily M).Tup s × strType q [true]) ℂ)) ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ
        (g ⊗ₖ (1 : Matrix ((shoreFamily M).Tup s × strType q [true]) ((shoreFamily M).Tup s × strType q [true]) ℂ))) *
        (longerStrPassN M d s t L)ᴴ := by
    simp only [longerStrPassN, successiveCarrierPassage_adjoint, conjTranspose_conjTranspose]
    exact successiveCable_natural _ _ _ g hρ
  have uN₁ := longerStrPassN_unitary M d s t L
  have uN₂ := longerStrPassN_unitary M d s t L'
  refine ⟨?_, ?_⟩
  · exact liftAtOfIso_isLiftOf _ _ i₁ hi₁ hii₁ i₂ hi₂ hii₂ _ rfl _ rfl _
      (stringBaseLift M xfer roots conj keep positive d s hpc L i₁ hi₁ hii₁).isPass _
      (stringBaseLift M xfer roots conj keep positive d s hpc L' i₂ hi₂ hii₂).isPass hfh
  · exact longLift_isLiftOf _ _ _ _ uN₁.1 uN₂.1 i₁ hi₁ hii₁ i₂ hi₂ hii₂
      (longHost_core_string M xfer roots conj keep positive d s t _ hpc L)
      (longHost_core_string M xfer roots conj keep positive d s t _ hpc L') _ rfl _ rfl _
      (longerStringLift M xfer roots conj keep positive d s t hpc L i₁ hi₁ hii₁).isPass _
      (longerStringLift M xfer roots conj keep positive d s t hpc L' i₂ hi₂ hii₂).isPass g hfh' hq

/-- **Lemma 15.56 (vi), the lifted maps**: for a map `f` of `𝔉₀` with the conjugate passages over the longer lists between objects of grade zero,
the lift of `f` over `𝒩` is `i₂^* (f ⊗ 1) i₁` and its lift over `𝒩' = 𝒩 ⊗ ℛ` is that lift beside the identity of
`ℛ`. -/
theorem longer_mapsC (hpc : IsPlace M s pc)
    (X X₂ : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
      positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll)
    (hk₂' : (GradeZeroRange.longer M d t X₂ (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
      positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll)
    {L₁ L₂ : Type} [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (i₁ : Matrix (X.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L₁ ℂ)
    (hi₁ : i₁ᴴ * i₁ = 1)
    (hii₁ : i₁ * i₁ᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass []))
    (i₂ : Matrix (X₂.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L₂ ℂ)
    (hi₂ : i₂ᴴ * i₂ = 1)
    (hii₂ : i₂ * i₂ᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X₂.pass []))
    (f : Matrix X₂.Xo X.Xo ℂ)
    (hf : F0MapC
      (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)))
      (GradeZeroRange.longer M d t X₂ (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))) f) :
    IsLiftOf (longerBaseLift M xfer roots conj keep positive d s hpc X i₁ hi₁ hii₁)
        (longerBaseLift M xfer roots conj keep positive d s hpc X₂ i₂ hi₂ hii₂) f
        (i₂ᴴ * (f ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
          (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) * i₁) ∧
      IsLiftOf (longerPlaceLift M xfer roots conj keep positive d s t hpc X hk' i₁ hi₁ hii₁)
        (longerPlaceLift M xfer roots conj keep positive d s t hpc X₂ hk₂' i₂ hi₂ hii₂) f
        ((i₂ᴴ * (f ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
          (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) * i₁) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) := by
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  have hf₀ : F0MapC X X₂ f := Corner.F0MapC.of_longerC M xfer roots conj keep positive d t hpc hf
  have hfh := Corner.bothSides_F0MapC_pass_naturalC M xfer roots conj keep positive d hR hC hpc
    (GradeZeroRange.keepsAll xfer conj keep X) hf₀ []
  have hfh' := Corner.bothSides_F0MapC_pass_naturalC M xfer roots conj keep positive d hR hC
    (isPlace_appended M s t hpc) hk' hf []
  have hρ := Corner.objRhoOf_naturalC M xfer roots conj keep positive d t hpc hk' hf₀
  have hq : (longerPassN M xfer roots conj keep positive d s t hpc X₂)ᴴ *
      ((f ⊗ₖ (1 : Matrix ((shoreFamily M).Tup s × strType q [true]) ((shoreFamily M).Tup s × strType q [true]) ℂ)) ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ
        (f ⊗ₖ (1 : Matrix ((shoreFamily M).Tup s × strType q [true]) ((shoreFamily M).Tup s × strType q [true]) ℂ))) *
        (longerPassN M xfer roots conj keep positive d s t hpc X)ᴴ := by
    simp only [longerPassN, successiveCarrierPassage_adjoint, conjTranspose_conjTranspose]
    exact successiveCable_natural _ _ _ f hρ
  have uN₁ := longerPassN_unitary M xfer roots conj keep positive d s t hpc X hk'
  have uN₂ := longerPassN_unitary M xfer roots conj keep positive d s t hpc X₂ hk₂'
  refine ⟨?_, ?_⟩
  · exact liftAtOfIso_isLiftOf _ _ i₁ hi₁ hii₁ i₂ hi₂ hii₂ X.pass rfl X₂.pass rfl _
      (longerBaseLift M xfer roots conj keep positive d s hpc X i₁ hi₁ hii₁).isPass _
      (longerBaseLift M xfer roots conj keep positive d s hpc X₂ i₂ hi₂ hii₂).isPass hfh
  · exact longLift_isLiftOf _ _ _ _ uN₁.1 uN₂.1 i₁ hi₁ hii₁ i₂ hi₂ hii₂
      (longer_core M xfer roots conj keep positive d s t _ hpc X hk')
      (longer_core M xfer roots conj keep positive d s t _ hpc X₂ hk₂') _ rfl _ rfl _
      (longerPlaceLift M xfer roots conj keep positive d s t hpc X hk' i₁ hi₁ hii₁).isPass _
      (longerPlaceLift M xfer roots conj keep positive d s t hpc X₂ hk₂' i₂ hi₂ hii₂).isPass f hfh' hq

end Maps

end SymPlGH.Paper.Section15Steps
