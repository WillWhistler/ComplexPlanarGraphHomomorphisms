module

public import SymPlGH.Paper.Section15StepsBundlesObjectShore
public import SymPlGH.Paper.Section15StepsLiftsContractionRows
public import SymPlGH.Paper.Section15StepsLiftsContractionColumnPlace

/-!
# Section 15.11, Lemma 15.56: the maps of `𝔉₀` commute with the passages of the further lists

Over the longer lists `𝒩' = 𝒩 ⊗ ℛ`, carried by `Γ`, the passage of a string through `T⁺` is its passage over `𝒩`
followed by the passage of the further lists `ℛ` through the string (Lemma 15.56, (iv)). A map of `𝔉₁` over `𝒩'`
commutes with the passages over `𝒩'` (15.passingnat); the seed of the passages over `𝒩` is transparent and not zero,
so the map commutes with the passages of the further lists through the strings:

* `transparent_row`, `natural_of_transparent`: a transparent vector separates the second passage of a successive
  passage, for a map between two passing wires;
* `PassBeside.natural`: a map natural for the passages over `𝒩'` is natural for the successive passages;
* `fineMap_rho_natural`: every map of `𝔉₁` commutes with the passages of the further lists through its strings,
  `ρ_{L'} (g ⊗ 1) = (1 ⊗ g) ρ_L` (the maps do not depend on the list algebra, `FineMap.transfer`);
* `objRhoOf_natural`: every map of `𝔉₀` between objects of grade zero commutes with the passages of the further
  lists through the objects, `q_{X₂} (f ⊗ 1) = (1 ⊗ f) q_X`.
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

section Separate

variable {W W' R U U' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] [Fintype R]
  [DecidableEq R] [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U']

/-- A transparent vector, read on the rows of the passage. -/
theorem transparent_row (C : Matrix (W × U) (U × W) ℂ) {w : W → ℂ} (ht : Transparent C w) (v : W) (h b : U) :
    ∑ v', C (v, h) (b, v') * w v' = if h = b then w v else 0 := by
  have := congrFun (ht h b) v
  simp only [Matrix.mulVec, dotProduct, passageBlock] at this
  rw [this]
  split_ifs <;> simp

/-- **A transparent vector separates the second passage, for a map between two passing wires**: if `g : U → U'`
commutes with the successive passages through `W` and `R`, and `W` has a nonzero vector transparent for both
passages through `W`, then `g` commutes with the passages through `R`. -/
theorem natural_of_transparent (Cm : Matrix (W × U) (U × W) ℂ) (Cm' : Matrix (W × U') (U' × W) ℂ)
    (B : Matrix (R × U) (U × R) ℂ) (B' : Matrix (R × U') (U' × R) ℂ) (g : Matrix U' U ℂ) {w : W → ℂ} (hw : w ≠ 0)
    (ht : Transparent Cm w) (ht' : Transparent Cm' w)
    (hK : successiveCarrierPassage Cm' B' * (g ⊗ₖ (1 : Matrix (W × R) (W × R) ℂ)) =
      ((1 : Matrix (W × R) (W × R) ℂ) ⊗ₖ g) * successiveCarrierPassage Cm B) :
    B' * (g ⊗ₖ (1 : Matrix R R ℂ)) = ((1 : Matrix R R ℂ) ⊗ₖ g) * B := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hw
  ext ⟨r, a'⟩ ⟨b, r'⟩
  have hL : ∀ v', (successiveCarrierPassage Cm' B' * (g ⊗ₖ (1 : Matrix (W × R) (W × R) ℂ))) ((v, r), a')
      (b, (v', r')) = ∑ b', (∑ h, Cm' (v, h) (b', v') * B' (r, a') (h, r')) * g b' b := by
    intro v'
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, successiveCarrierPassage_apply,
      Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have hR : ∀ v', (((1 : Matrix (W × R) (W × R) ℂ) ⊗ₖ g) * successiveCarrierPassage Cm B) ((v, r), a')
      (b, (v', r')) = ∑ a, g a' a * ∑ h, Cm (v, h) (b, v') * B (r, a) (h, r') := by
    intro v'
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, successiveCarrierPassage_apply,
      Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [Finset.sum_eq_single v (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    rw [Finset.sum_eq_single r (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp
  have e2 : ∑ v', (successiveCarrierPassage Cm' B' * (g ⊗ₖ (1 : Matrix (W × R) (W × R) ℂ))) ((v, r), a')
      (b, (v', r')) * w v' = ∑ v', (((1 : Matrix (W × R) (W × R) ℂ) ⊗ₖ g) * successiveCarrierPassage Cm B)
      ((v, r), a') (b, (v', r')) * w v' := by rw [hK]
  simp only [hL, hR] at e2
  have sL : ∑ v', (∑ b', (∑ h, Cm' (v, h) (b', v') * B' (r, a') (h, r')) * g b' b) * w v' =
      w v * ∑ b', B' (r, a') (b', r') * g b' b := by
    have : ∀ v', (∑ b', (∑ h, Cm' (v, h) (b', v') * B' (r, a') (h, r')) * g b' b) * w v' =
        ∑ b', ∑ h, B' (r, a') (h, r') * g b' b * (Cm' (v, h) (b', v') * w v') := fun v' => by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [this]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, transparent_row Cm' ht' v, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have sR : ∑ v', (∑ a, g a' a * ∑ h, Cm (v, h) (b, v') * B (r, a) (h, r')) * w v' =
      w v * ∑ a, g a' a * B (r, a) (b, r') := by
    have : ∀ v', (∑ a, g a' a * ∑ h, Cm (v, h) (b, v') * B (r, a) (h, r')) * w v' =
        ∑ a, ∑ h, g a' a * B (r, a) (h, r') * (Cm (v, h) (b, v') * w v') := fun v' => by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [this]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, transparent_row Cm ht v, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [sL, sR] at e2
  have e3 := mul_left_cancel₀ hv e2
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_eq_single r (fun x hx => by simp [Ne.symm hx])]
  simp only [ite_true]
  rw [← e3]

/-- **A map natural for the passages over the longer lists is natural for the successive passages**: if `Γ` carries
the passages `c'ᵢ` to `cᵢ` followed by `Bᵢ`, a map `g` with `c'₂ (g ⊗ 1) = (1 ⊗ g) c'₁` satisfies the same relation
for the successive passages. -/
theorem PassBeside.natural {Γ : Matrix (W × R) W' ℂ} (hu : Γ * Γᴴ = 1)
    {c'₁ : Matrix (W' × U) (U × W') ℂ} {c₁ : Matrix (W × U) (U × W) ℂ} {B₁ : Matrix (R × U) (U × R) ℂ}
    {c'₂ : Matrix (W' × U') (U' × W') ℂ} {c₂ : Matrix (W × U') (U' × W) ℂ} {B₂ : Matrix (R × U') (U' × R) ℂ}
    (h₁ : PassBeside Γ c'₁ c₁ B₁) (h₂ : PassBeside Γ c'₂ c₂ B₂) (g : Matrix U' U ℂ)
    (hg : c'₂ * (g ⊗ₖ (1 : Matrix W' W' ℂ)) = ((1 : Matrix W' W' ℂ) ⊗ₖ g) * c'₁) :
    successiveCarrierPassage c₂ B₂ * (g ⊗ₖ (1 : Matrix (W × R) (W × R) ℂ)) =
      ((1 : Matrix (W × R) (W × R) ℂ) ⊗ₖ g) * successiveCarrierPassage c₁ B₁ := by
  have e : ∀ {V : Type} [Fintype V] [DecidableEq V] {c' : Matrix (W' × V) (V × W') ℂ} {c : Matrix (W × V) (V × W) ℂ}
      {B : Matrix (R × V) (V × R) ℂ}, PassBeside Γ c' c B →
      successiveCarrierPassage c B = (Γ ⊗ₖ (1 : Matrix V V ℂ)) * c' * ((1 : Matrix V V ℂ) ⊗ₖ Γᴴ) := by
    intro V _ _ c' c B h
    unfold PassBeside at h
    rw [h, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hu, one_kronecker_one, Matrix.mul_one]
  have k1 : ((1 : Matrix U' U' ℂ) ⊗ₖ Γᴴ) * (g ⊗ₖ (1 : Matrix (W × R) (W × R) ℂ)) =
      (g ⊗ₖ (1 : Matrix W' W' ℂ)) * ((1 : Matrix U U ℂ) ⊗ₖ Γᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have k2 : (Γ ⊗ₖ (1 : Matrix U' U' ℂ)) * ((1 : Matrix W' W' ℂ) ⊗ₖ g) =
      ((1 : Matrix (W × R) (W × R) ℂ) ⊗ₖ g) * (Γ ⊗ₖ (1 : Matrix U U ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  rw [e h₁, e h₂, Matrix.mul_assoc, k1, ← Matrix.mul_assoc, Matrix.mul_assoc _ c'₂, hg, ← Matrix.mul_assoc,
    k2]
  simp only [Matrix.mul_assoc]

end Separate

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
/-- **The maps of `𝔉₁` commute with the passages of the further lists** (Lemma 15.56): at a place `p_c` of `𝒩`, for
a map `g : L → L'` of `𝔉₁` and further lists `ℛ`, the passages of the further lists through the two strings satisfy
`ρ_{L'} (g ⊗ 1) = (1 ⊗ g) ρ_L`. -/
theorem fineMap_rho_natural {s : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup s → ℂ} (hpc : IsPlace M s pc)
    {L L' : List FineLetter} {g : Matrix (stringWire d L') (stringWire d L) ℂ}
    (hg : FineMap M d s pc (fun T => bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) L L' g) :
    listRhoPass (shoreFamily M) t (wordCarrier M d L') *
        (g ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ g) *
        listRhoPass (shoreFamily M) t (wordCarrier M d L) := by
  have hR := stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := colCut_capConcat_place M xfer roots conj keep positive
  have hnat := FineMap.stringNatural (finePasses39_bothSides M xfer roots conj keep positive d hR hC
    (N := Pt + N) (CodeFamily.appendSort t s) (isPlace_appended M s t hpc)) hg.transfer []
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
/-- **The maps of `𝔉₀` commute with the passages of the further lists through the objects** (Lemma 15.56): at a
place `p_c` of `𝒩`, for objects `X`, `X₂` of grade zero, a map `f : X → X₂` of `𝔉₀` and further lists `ℛ`, the
passages `q_X` of the further lists through the objects satisfy `q_{X₂} (f ⊗ 1) = (1 ⊗ f) q_X`, when the passages
over `𝒩' = 𝒩 ⊗ ℛ` keep the object `X`. -/
theorem objRhoOf_natural {s : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup s → ℂ} (hpc : IsPlace M s pc)
    {X X₂ : GradeZeroRange M d s pc (fun T => bothSidesFP M xfer roots conj keep positive d s hpc (padded T))}
    (hk' : (GradeZeroRange.longer M d t X (fun T => bothSidesFP (N := Pt + N) M xfer roots conj keep positive d
      (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll)
    {f : Matrix X₂.Xo X.Xo ℂ} (hf : F0Map X X₂ f) :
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
  have hB := fineMap_rho_natural M xfer roots conj keep positive d t hpc hg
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

end Corner

end SymPlGH.Paper.Section15Steps
