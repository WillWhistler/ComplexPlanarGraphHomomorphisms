module

public import SymPlGH.Paper.Section15StepsBundlesLongStringTilde
public import SymPlGH.Paper.Section15StepsBundlesLongHost
public import SymPlGH.Paper.Section15StepsBundlesBraidSymmetry

/-!
# Section 15.11, Lemma 15.56 (vi): the insertion and the contraction through `T⁺` over the longer lists

Over the list algebra with further numbers `𝒩' = 𝒩 ⊗ ℛ`, at a place of `𝒩`, read through `Γ` on every wire:

* `longOut_strConcatTo`, `longOut_padConc`, `longOut_legKappa`: the concatenations, the padding cut to the place and
  the cup of the leg are those over `𝒩` beside `ℛ`;
* `longPhi_counit`, `legKappa_transparent`, `invariant_of_transparent`, `padRet_natural`, `padRet_adjoint`: the laws
  of the passages of `ℛ` used;
* `strIns_long`, `strCon_long`: **the insertion `ι_T` and the contraction `β_T` over `𝒩'` are `ι_T` and `β_T` beside
  `ℛ`**, `m^* (f ⊗ 1) m`;
* `strIns_natural`, `insPassS_natural`: the insertion, and the insertion followed by the passage of an object, are
  natural for the passages of `ℛ`.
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {E E' M M' U U' H H' R : Type} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] [Fintype M]
  [DecidableEq M] [Fintype M'] [DecidableEq M'] [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U']
  [Fintype H] [DecidableEq H] [Fintype H'] [DecidableEq H'] [Fintype R] [DecidableEq R]

/-- The insertion `(C ⊗ 1) κ` read through `Γ` on its wires. -/
theorem kapInsW_conj (ΓE : Matrix (E × R) E' ℂ) (Γm : Matrix (M × R) M' ℂ) (ΓU : Matrix (U × R) U' ℂ)
    (Γh : Matrix (H × R) H' ℂ) (Y : Matrix E' ((M' × U') × H') ℂ) (Xt : Matrix (E × R) (((M × R) × (U × R)) × (H × R)) ℂ)
    (κ' : H' × M' → ℂ) (cc : ℂ) (hY : ΓE * Y = Xt * ((Γm ⊗ₖ ΓU) ⊗ₖ Γh)) (hm : Γm * Γmᴴ = 1) (hU : ΓU * ΓUᴴ = 1) :
    (ΓE ⊗ₖ Γm) * (cc • (Y ⊗ₖ (1 : Matrix M' M' ℂ)) * kapInsW (Z := M' × U') κ') * (Γm ⊗ₖ ΓU)ᴴ =
      cc • ((Xt ⊗ₖ (1 : Matrix (M × R) (M × R) ℂ)) * kapInsW (Z := (M × R) × (U × R)) ((Γh ⊗ₖ Γm) *ᵥ κ')) := by
  have h1 : ΓE * Y * ((Γm ⊗ₖ ΓU)ᴴ ⊗ₖ (1 : Matrix H' H' ℂ)) = Xt * ((1 : Matrix ((M × R) × (U × R)) _ ℂ) ⊗ₖ Γh) := by
    rw [hY, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, conjTranspose_kronecker, ← mul_kronecker_mul, hm,
      hU, one_kronecker_one]
  calc _ = cc • (((ΓE * Y * ((Γm ⊗ₖ ΓU)ᴴ ⊗ₖ (1 : Matrix H' H' ℂ))) ⊗ₖ Γm) *
        kapInsW (Z := (M × R) × (U × R)) κ') := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, kapInsW_nat κ' ((Γm ⊗ₖ ΓU)ᴴ), Matrix.smul_mul, Matrix.mul_smul,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
          Matrix.mul_one]
    _ = cc • ((Xt ⊗ₖ (1 : Matrix (M × R) (M × R) ℂ)) *
        ((((1 : Matrix ((M × R) × (U × R)) _ ℂ) ⊗ₖ Γh) ⊗ₖ Γm) * kapInsW (Z := (M × R) × (U × R)) κ')) := by
        rw [h1, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
    _ = _ := by rw [kapInsW_legs]

theorem kapInsL_nat2 {Gh Gm V V' H₂ H₃ : Type} [Fintype Gh] [DecidableEq Gh] [Fintype Gm] [DecidableEq Gm]
    [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype H₂] [DecidableEq H₂] [Fintype H₃]
    [DecidableEq H₃] (κ : Gh × Gm → ℂ) (A : Matrix V' V ℂ) (B : Matrix H₃ H₂ ℂ) :
    kapInsL (V := V') (H' := H₃) κ * (A ⊗ₖ B) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ (((1 : Matrix Gm Gm ℂ) ⊗ₖ A) ⊗ₖ B)) * kapInsL (V := V) (H' := H₂) κ := by
  ext ⟨h, ⟨mm, v⟩, h'⟩ ⟨v', h''⟩
  simp only [kapInsL, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, ite_and]
  ring

/-- The insertion `(1 ⊗ C) κ` on the left read through `Γ` on its wires. -/
theorem kapInsL_conj (ΓE : Matrix (E × R) E' ℂ) (Γm : Matrix (M × R) M' ℂ) (ΓU : Matrix (U × R) U' ℂ)
    (Γh : Matrix (H × R) H' ℂ) (Y : Matrix E' ((M' × U') × H') ℂ) (Xt : Matrix (E × R) (((M × R) × (U × R)) × (H × R)) ℂ)
    (κ' : H' × M' → ℂ) (cc : ℂ) (hY : ΓE * Y = Xt * ((Γm ⊗ₖ ΓU) ⊗ₖ Γh)) (hU : ΓU * ΓUᴴ = 1) (hh : Γh * Γhᴴ = 1) :
    (Γh ⊗ₖ ΓE) * (cc • ((1 : Matrix H' H' ℂ) ⊗ₖ Y) * kapInsL (V := U') (H' := H') κ') * (ΓU ⊗ₖ Γh)ᴴ =
      cc • (((1 : Matrix (H × R) (H × R) ℂ) ⊗ₖ Xt) * kapInsL (V := U × R) (H' := H × R) ((Γh ⊗ₖ Γm) *ᵥ κ')) := by
  have h1 : ΓE * Y * (((1 : Matrix M' M' ℂ) ⊗ₖ ΓUᴴ) ⊗ₖ Γhᴴ) =
      Xt * ((Γm ⊗ₖ (1 : Matrix (U × R) (U × R) ℂ)) ⊗ₖ (1 : Matrix (H × R) (H × R) ℂ)) := by
    rw [hY, Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hU, hh]
  calc _ = cc • ((Γh ⊗ₖ (ΓE * Y * (((1 : Matrix M' M' ℂ) ⊗ₖ ΓUᴴ) ⊗ₖ Γhᴴ))) *
        kapInsL (V := U × R) (H' := H × R) κ') := by
        rw [conjTranspose_kronecker, Matrix.mul_assoc, Matrix.mul_assoc, kapInsL_nat2, Matrix.smul_mul,
          Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul,
          Matrix.mul_one, Matrix.mul_one]
    _ = cc • (((1 : Matrix (H × R) (H × R) ℂ) ⊗ₖ Xt) *
        ((Γh ⊗ₖ ((Γm ⊗ₖ (1 : Matrix (U × R) (U × R) ℂ)) ⊗ₖ (1 : Matrix (H × R) (H × R) ℂ))) *
          kapInsL (V := U × R) (H' := H × R) κ')) := by
        rw [h1, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
    _ = _ := by rw [kapInsL_legs]

/-- Sums in the order 3 4 5 1 2. -/
theorem lstr_perm5g {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (f : A → B → C → D → F → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ c, ∑ d, ∑ e, ∑ a, ∑ b, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ p : A × B × C × D × F, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ d, ∑ e, ∑ a, ∑ b, f a b c d e = ∑ p : C × D × F × A × B, f p.2.2.2.1 p.2.2.2.2 p.1 p.2.1 p.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.1, p.2.1)
      invFun := fun p => (p.2.2.2.1, p.2.2.2.2, p.1, p.2.1, p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


theorem regroupP {M0 K0 H0 Mm Vv : Type} [Fintype M0] [Fintype K0] [Fintype H0] [Fintype Mm] [Fintype Vv]
    (sF : M0 → K0 → ℂ) (A : H0 → Vv → ℂ) (B : M0 → K0 → Vv → Mm → ℂ) (κ : H0 → Mm → ℂ) :
    ∑ m₀, ∑ k₀, sF m₀ k₀ * ∑ h, ∑ mm, (∑ v, A h v * B m₀ k₀ v mm) * κ h mm =
      ∑ h, ∑ mm, ∑ v, A h v * κ h mm * ∑ m₀, ∑ k₀, sF m₀ k₀ * B m₀ k₀ v mm := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [lstr_perm5g]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **A cup transparent for the passage through `H ⊗ M`**: passing `H` forwards is passing `M` backwards. -/
theorem invariant_of_transparent (ΦH : Matrix (H × R) (R × H) ℂ) (ΦM : Matrix (M × R) (R × M) ℂ) (κ : H × M → ℂ)
    (hT : Transparent (successiveCarrierPassage ΦH ΦM) κ) (hU : ΦMᴴ * ΦM = 1) (h' : H) (k a : R) (m' : M) :
    ∑ h, ΦH (h', k) (a, h) * κ (h, m') = ∑ m₀, star (ΦM (m₀, a) (k, m')) * κ (h', m₀) := by
  have T' : ∀ (m₀ : M) (k₀ : R), ∑ h, ∑ mm, (∑ v, ΦH (h', v) (a, h) * ΦM (m₀, k₀) (v, mm)) * κ (h, mm) =
      if k₀ = a then κ (h', m₀) else 0 := by
    intro m₀ k₀
    have := congrFun (hT k₀ a) (h', m₀)
    simp only [mulVec, dotProduct, passageBlock, successiveCarrierPassage_apply, Fintype.sum_prod_type] at this
    rw [this]
    split_ifs <;> rfl
  have U' : ∀ (v : R) (mm : M), ∑ m₀, ∑ k₀, star (ΦM (m₀, k₀) (k, m')) * ΦM (m₀, k₀) (v, mm) =
      if k = v ∧ m' = mm then 1 else 0 := by
    intro v mm
    have := congrFun (congrFun hU (k, m')) (v, mm)
    simpa only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq] using this
  symm
  calc _ = ∑ m₀, ∑ k₀, star (ΦM (m₀, k₀) (k, m')) * (if k₀ = a then κ (h', m₀) else 0) := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = ∑ m₀, ∑ k₀, star (ΦM (m₀, k₀) (k, m')) *
          ∑ h, ∑ mm, (∑ v, ΦH (h', v) (a, h) * ΦM (m₀, k₀) (v, mm)) * κ (h, mm) := by simp only [T']
    _ = ∑ h, ∑ mm, ∑ v, ΦH (h', v) (a, h) * κ (h, mm) *
          ∑ m₀, ∑ k₀, star (ΦM (m₀, k₀) (k, m')) * ΦM (m₀, k₀) (v, mm) := regroupP _ _ _ _
    _ = _ := by
        simp only [U', mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The adjoint form of the naturality of a map for unitary passages, on entries. -/
theorem natural_adjoint_apply {E W : Type} [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W]
    (ΦE : Matrix (E × R) (R × E) ℂ) (S : Matrix (W × R) (R × W) ℂ) (Pm : Matrix E W ℂ) (h : CommutesPass S ΦE Pm)
    (hE : ΦEᴴ * ΦE = 1) (hS : S * Sᴴ = 1) (e : E) (x r₀ : R) (w : W) :
    ∑ e₀, star (ΦE (e₀, x) (r₀, e)) * Pm e₀ w = ∑ w₁, Pm e w₁ * star (S (w, x) (r₀, w₁)) := by
  unfold CommutesPass at h
  have key : ΦEᴴ * (Pm ⊗ₖ (1 : Matrix R R ℂ)) = ((1 : Matrix R R ℂ) ⊗ₖ Pm) * Sᴴ := by
    calc _ = ΦEᴴ * ((Pm ⊗ₖ (1 : Matrix R R ℂ)) * S) * Sᴴ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hS, Matrix.mul_one]
      _ = _ := by rw [← h, ← Matrix.mul_assoc, hE, Matrix.one_mul]
  have := congrFun (congrFun key (r₀, e)) (w, x)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero] at this
  rw [this]

theorem insPassS_eq {Xo : Type} [Fintype Xo] [DecidableEq Xo] (S' : Matrix (E × Xo) (Xo × E) ℂ)
    (ι : Matrix (E × M) (M × U) ℂ) :
    insPassS S' ι = (Carrier.assocMat E Xo M)ᴴ * ((S' ⊗ₖ (1 : Matrix M M ℂ)) * (Carrier.assocMat Xo E M *
      (((1 : Matrix Xo Xo ℂ) ⊗ₖ ι) * (Carrier.assocMat Xo M U)ᴴ))) := by
  ext ⟨e, x, mm⟩ ⟨⟨x', m'⟩, u⟩
  simp only [insPassS, of_apply, Matrix.mul_apply, Carrier.assocMat, kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply,
    Fintype.sum_prod_type, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    ite_and]

/-- **The insertion followed by the passage of `X` is natural for the passages of `ℛ`** (through a string). -/
theorem insPassS_natural {Xo : Type} [Fintype Xo] [DecidableEq Xo] (S' : Matrix (E × Xo) (Xo × E) ℂ)
    (ι : Matrix (E × M) (M × U) ℂ) (ΦX : Matrix (Xo × R) (R × Xo) ℂ) (ΦE : Matrix (E × R) (R × E) ℂ)
    (ΦM : Matrix (M × R) (R × M) ℂ) (ΦU : Matrix (U × R) (R × U) ℂ)
    (hS : CommutesPass (successiveCarrierPassage ΦX ΦE) (successiveCarrierPassage ΦE ΦX) S')
    (hι : CommutesPass (successiveCarrierPassage ΦM ΦU) (successiveCarrierPassage ΦE ΦM) ι) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage ΦX ΦM) ΦU)
      (successiveCarrierPassage ΦE (successiveCarrierPassage ΦX ΦM)) (insPassS S' ι) := by
  rw [insPassS_eq]
  have a0 := (commutesPass_assoc ΦX ΦM ΦU).adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2
  have c1 := (CommutesPass.passOne (cX := ΦX)).passKron hι
  have c2 := commutesPass_assoc ΦX ΦE ΦM
  have c3 := hS.passKron (CommutesPass.passOne (cX := ΦM))
  have c4 := (commutesPass_assoc ΦE ΦX ΦM).adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2
  exact (((a0.passComp c1).passComp c2).passComp c3).passComp c4

end Generic

section Shores

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {n : ℕ} (s : Fin (n + 2) → Bool)
  (pc : (shoreFamily M).Tup s → ℂ) (c : ℝ) {P : ℕ} (t : Fin P → Bool)

/-- **A concatenation of strings over the longer lists, read through `Γ`, is the concatenation beside `ℛ`.** -/
theorem longOut_strConcatTo (S S' U : List Bool) (h : S ++ S' = U) :
    longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier U) *
        strConcatTo (shoreKindCharts M) (CodeFamily.appendSort t s) S S' U h =
      tilde2 (strConcatTo (shoreKindCharts M) s S S' U h)
          (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier S')) ((shoreFamily M).frameMul t) *
        (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier S) ⊗ₖ
          longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier S')) := by
  subst h
  rw [show strConcatTo (shoreKindCharts M) (CodeFamily.appendSort t s) S S' (S ++ S') rfl =
    strConcat (shoreKindCharts M) (CodeFamily.appendSort t s) S S' from rfl, longOut_strConcat, rawConc_eq M s t S S']

/-- **The padding cut to the place over the longer lists, read through `Γ`.** -/
theorem longOut_padConc (hpc : IsPlace M s pc) (T : List Bool) :
    longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)) *
        (returning (shoreKindCharts M) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) (padded T) *
          padConc (shoreKindCharts M) (CodeFamily.appendSort t s) T) =
      (returning (shoreKindCharts M) s pc (padded T) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        tilde2 (strConcatTo (shoreKindCharts M) s (true :: T) [false] (padded T) rfl)
          (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])) ((shoreFamily M).frameMul t) *
        (tilde2 (strConcatTo (shoreKindCharts M) s [true] T (true :: T) rfl)
          (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) ((shoreFamily M).frameMul t) ⊗ₖ
          (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × (shoreFamily M).Tup t)
            (((shoreFamily M).Tup s × strType q [false]) × (shoreFamily M).Tup t) ℂ)) *
        ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]) ⊗ₖ
          longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) ⊗ₖ
          longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])) := by
  rw [← Matrix.mul_assoc, longOut_returning M s t hpc (padded T), Matrix.mul_assoc, padConc, ← Matrix.mul_assoc
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T))),
    longOut_strConcatTo M s t (true :: T) [false] (padded T) rfl, Matrix.mul_assoc, ← mul_kronecker_mul,
    longOut_strConcatTo M s t [true] T (true :: T) rfl, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  congr 3
  rw [← mul_kronecker_mul, Matrix.one_mul]

/-- **The cup of the leg over the longer lists, read through `Γ`, is the cup beside `ℛ`.** -/
theorem longOut_legKappa (hpc : IsPlace M s pc) :
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]) ⊗ₖ
        longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) *ᵥ
      legKappa M (n := P + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) =
    kapTilde (legKappa M s pc) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
      ((shoreFamily M).frameMul t) := by
  have hPm := (legs_longStrPass M s t pc hpc).1
  have hL : legCapRaw M s t pc = (tilde2 (legCap (shoreKindCharts M) s pc)
      (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) ((shoreFamily M).frameMul t)).submatrix
      ((shoreFamily M).tupJoinEquiv t s).symm id := by
    have e1 : legCapRaw M s t pc = ((((cupMap (shoreFamily M) (q := q) s)ᴴ ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        tilde2 (strConcatTo (shoreKindCharts M) s [false] [true] [false, true] rfl)
          (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) ((shoreFamily M).frameMul t) *
        ((legHs (shoreKindCharts M) s pc ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) ⊗ₖ
          (legMs (q := q) s pc ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ))))).submatrix
        ((shoreFamily M).tupJoinEquiv t s).symm id := by
      rw [legCapRaw]
      erw [rawConc_eq M s t [false] [true]]
      rw [conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one, submatrix_rows_mul, submatrix_rows_mul]
      rfl
    have eL : legCap (shoreKindCharts M) s pc = (cupMap (shoreFamily M) (q := q) s)ᴴ *
        strConcatTo (shoreKindCharts M) s [false] [true] [false, true] rfl *
        (legHs (shoreKindCharts M) s pc ⊗ₖ legMs (q := q) s pc) := by
      unfold legCap; rfl
    rw [e1, Matrix.mul_assoc, tilde2_mul_cuts _ _ _ _ _ hPm, kron_one_mul_tilde2, eL, Matrix.mul_assoc]
  have hcap : legCap (shoreKindCharts M) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) =
      legCapRaw M s t pc * (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]) ⊗ₖ
        longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) := by
    rw [legCap_appended M s t hpc]; rfl
  have uh := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])
  have um := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])
  unfold legKappa
  rw [hcap, conjTranspose_mul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, conjTranspose_kronecker,
    ← mul_kronecker_mul, uh.1, um.1, one_kronecker_one, Matrix.one_mul, hL, conjTranspose_submatrix,
    submatrix_mulVec_equiv]
  rw [show ((shoreFamily M).frameUnit (CodeFamily.appendSort t s) ∘ (((shoreFamily M).tupJoinEquiv t s).symm).symm) =
    fun _ => (1 : ℂ) from rfl, show (shoreFamily M).frameUnit s = fun _ => (1 : ℂ) from rfl, ← kapTilde_eq]
  rfl

/-- **The counit of `ℛ` is invariant under the passage `Φ_Y`**: summed over the outgoing list, the passage of the
further lists through `𝒩 ⊗ Y` is the identity of `𝒩 ⊗ Y`. -/
theorem longPhi_counit (Y : List Bool) (h₃ : (shoreFamily M).Tup s × strType q Y) (s' : (shoreFamily M).Tup t)
    (h₂ : (shoreFamily M).Tup s × strType q Y) :
    ∑ k, longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier Y) (h₃, k) (s', h₂) =
      if h₃ = h₂ then 1 else 0 := by
  obtain ⟨b, y⟩ := h₃
  obtain ⟨b₂, y₀⟩ := h₂
  simp only [longPhi_apply]
  rw [Finset.sum_comm]
  have hc := cableBlocks_colSum_of (fun i => ((shoreKindCharts M).strCarrier Y).pass (t i))
    (fun i c => (((shoreKindCharts M).strCarrier Y).magic (t i)).columnSum c)
  have e : ∀ h, ∑ k, (shoreFamily M).tailCross t s b b₂ h s' *
      cableBlocks (fun i => ((shoreKindCharts M).strCarrier Y).pass (t i)) k h y y₀ =
      (shoreFamily M).tailCross t s b b₂ h s' * (if y = y₀ then 1 else 0) := by
    intro h
    rw [← Finset.mul_sum]
    congr 1
    have := congrFun (congrFun (hc h) y) y₀
    simpa only [Matrix.sum_apply, Matrix.one_apply] using this
  simp only [e, ← Finset.sum_mul]
  have e2 : ∑ h, (shoreFamily M).tailCross t s b b₂ h s' = if b = b₂ then 1 else 0 := by
    have e3 : ∀ h, (shoreFamily M).tailCross t s b b₂ h s' = star ((shoreFamily M).tailCross s t s' h b₂ b) := by
      intro h
      conv_lhs => rw [← star_star ((shoreFamily M).tailCross t s b b₂ h s'), tailCross_star (shoreFamily M) s t b b₂ h s']
    simp only [e3, ← star_sum, long_sum_tailCross (shoreFamily M) t s s' b₂ b]
    by_cases hb : b = b₂
    · subst hb; simp only [if_true, star_one]
    · rw [if_neg (Ne.symm hb), if_neg hb, star_zero]
  rw [e2]
  by_cases hb : b = b₂
  · subst hb
    by_cases hy : y = y₀
    · subst hy; simp only [if_true, mul_one]
    · rw [if_pos rfl, if_neg hy, if_neg (fun h => hy (Prod.mk.inj h).2), mul_zero]
  · rw [if_neg hb, if_neg (fun h => hb (Prod.mk.inj h).1), zero_mul]

/-- **The cup of the leg is transparent for the passage of the further lists through `H ⊗ M`.** -/
theorem legKappa_transparent (hpc : IsPlace M s pc) :
    Transparent (successiveCarrierPassage (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
      (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))) (legKappa M s pc) := by
  have hcap := legCap_longStrPass M s t pc hpc
  have hu1 := longStrPass_unitary (shoreKindCharts M) s t [false]
  have hu2 := longStrPass_unitary (shoreKindCharts M) s t [true]
  have hs := successiveCarrierPassage_unitary (longStrPass (shoreKindCharts M) s t [false])
    (longStrPass (shoreKindCharts M) s t [true]) hu1.2 hu1.1 hu2.2 hu2.1
  obtain ⟨u1, u2⟩ := framePassage_unitary (shoreFamily M) s (longTailCarrier (shoreFamily M) t)
  have hρ : (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))ᴴ *
      listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t) = 1 := by
    rw [listRhoPass, conjTranspose_conjTranspose]; exact u1
  have hadj := hcap.adjoint_of_passUnitary hs.2 hρ
  have h1 : Transparent (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
      (fun _ : (shoreFamily M).Tup s => (1 : ℂ)) :=
    transparent_of_passesTail (shoreFamily M) s t _ fun h A C => by
      simpa only [mul_one] using long_sum_tailCross (shoreFamily M) s t h A C
  rw [commutesPass_iff_block] at hadj
  intro a b
  unfold legKappa
  rw [Matrix.mulVec_mulVec, hadj a b, ← Matrix.mulVec_mulVec, show (shoreFamily M).frameUnit s =
    fun _ => (1 : ℂ) from rfl, h1 a b]
  split_ifs
  · rfl
  · rw [Matrix.mulVec_zero]

/-- **The padding cut to the place commutes with the passages of the further lists.** -/
theorem padRet_natural (hpc : IsPlace M s pc) (T : List Bool) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage
        (longStrPass (shoreKindCharts M) s t [true]) (longStrPass (shoreKindCharts M) s t T))
        (longStrPass (shoreKindCharts M) s t [false]))
      (longStrPass (shoreKindCharts M) s t (padded T))
      (returning (shoreKindCharts M) s pc (padded T) * padConc (shoreKindCharts M) s T) := by
  have c2 : CommutesPass (successiveCarrierPassage (successiveCarrierPassage
        (longStrPass (shoreKindCharts M) s t [true]) (longStrPass (shoreKindCharts M) s t T))
        (longStrPass (shoreKindCharts M) s t [false]))
      (successiveCarrierPassage (longStrPass (shoreKindCharts M) s t (true :: T))
        (longStrPass (shoreKindCharts M) s t [false]))
      (strConcatTo (shoreKindCharts M) s [true] T (true :: T) rfl ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup s × strType q [false]) ((shoreFamily M).Tup s × strType q [false]) ℂ)) :=
    (strConcatTo_longStrPass (shoreKindCharts M) s t [true] T (true :: T) rfl).passKron CommutesPass.passOne
  have c1 : CommutesPass (successiveCarrierPassage (longStrPass (shoreKindCharts M) s t (true :: T))
        (longStrPass (shoreKindCharts M) s t [false]))
      (longStrPass (shoreKindCharts M) s t (padded T))
      (strConcatTo (shoreKindCharts M) s (true :: T) [false] (padded T) rfl) :=
    strConcatTo_longStrPass (shoreKindCharts M) s t (true :: T) [false] (padded T) rfl
  have cr : CommutesPass (longStrPass (shoreKindCharts M) s t (padded T))
      (longStrPass (shoreKindCharts M) s t (padded T)) (returning (shoreKindCharts M) s pc (padded T)) :=
    returning_longListPass M s t hpc (padded T)
  exact (c2.passComp c1).passComp cr

theorem padRet_apply (T : List Bool) (e₀ : (shoreFamily M).Tup s × strType q (padded T))
    (m₀ : (shoreFamily M).Tup s × strType q [true]) (u : (shoreFamily M).Tup s × strType q T)
    (h₄ : (shoreFamily M).Tup s × strType q [false]) :
    (returning (shoreKindCharts M) s pc (padded T) * padConc (shoreKindCharts M) s T) e₀ ((m₀, u), h₄) =
      ∑ v, (∑ e', returning (shoreKindCharts M) s pc (padded T) e₀ e' *
        strConcatTo (shoreKindCharts M) s (true :: T) [false] (padded T) rfl e' (v, h₄)) *
        strConcatTo (shoreKindCharts M) s [true] T (true :: T) rfl v (m₀, u) := by
  simp only [padConc, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul]
  rw [lstr_perm4d]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- The adjoint form of the naturality of the padding cut to the place, on entries. -/
theorem padRet_adjoint (hpc : IsPlace M s pc) (T : List Bool) (e : (shoreFamily M).Tup s × strType q (padded T))
    (x r₀ : (shoreFamily M).Tup t) (m₀ : (shoreFamily M).Tup s × strType q [true]) (u : (shoreFamily M).Tup s × strType q T)
    (h₄ : (shoreFamily M).Tup s × strType q [false]) :
    ∑ e₀, star (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)) (e₀, x) (r₀, e)) *
        ∑ v, (∑ e', returning (shoreKindCharts M) s pc (padded T) e₀ e' *
          strConcatTo (shoreKindCharts M) s (true :: T) [false] (padded T) rfl e' (v, h₄)) *
          strConcatTo (shoreKindCharts M) s [true] T (true :: T) rfl v (m₀, u) =
      ∑ m₁, ∑ u₁, ∑ h₁, (∑ v, (∑ e', returning (shoreKindCharts M) s pc (padded T) e e' *
          strConcatTo (shoreKindCharts M) s (true :: T) [false] (padded T) rfl e' (v, h₁)) *
          strConcatTo (shoreKindCharts M) s [true] T (true :: T) rfl v (m₁, u₁)) *
        star (∑ k₂, (∑ k₁, longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]) (m₀, k₁) (r₀, m₁) * longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T) (u, k₂) (k₁, u₁)) *
          longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]) (h₄, x) (k₂, h₁)) := by
  have hu1 := longStrPass_unitary (shoreKindCharts M) s t [true]
  have huT := longStrPass_unitary (shoreKindCharts M) s t T
  have hu0 := longStrPass_unitary (shoreKindCharts M) s t [false]
  have hs1 := successiveCarrierPassage_unitary (longStrPass (shoreKindCharts M) s t [true])
    (longStrPass (shoreKindCharts M) s t T) hu1.2 hu1.1 huT.2 huT.1
  have hs := successiveCarrierPassage_unitary _ (longStrPass (shoreKindCharts M) s t [false]) hs1.1 hs1.2 hu0.2 hu0.1
  have := natural_adjoint_apply _ _ _ (padRet_natural M s pc t hpc T)
    (longStrPass_unitary (shoreKindCharts M) s t (padded T)).2 hs.2 e x r₀ ((m₀, u), h₄)
  simp only [padRet_apply, successiveCarrierPassage_apply] at this
  rw [this]
  simp only [Fintype.sum_prod_type, padRet_apply, successiveCarrierPassage_apply]

/-- **The insertion through `T⁺` over the longer lists, read through `Γ`, is the insertion beside `ℛ`.** -/
theorem strIns_long (hpc : IsPlace M s pc) (T : List Bool) :
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)) ⊗ₖ longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) *
        strIns M (n := P + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c T *
        (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]) ⊗ₖ longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))ᴴ =
      (longMul ((shoreFamily M).Tup s × strType q (padded T)) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) ((shoreFamily M).frameMul t))ᴴ *
        ((strIns M s pc c T ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
          longMul ((shoreFamily M).Tup s × strType q [true]) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)) ((shoreFamily M).frameMul t)) := by
  have hY := longOut_padConc M s pc t hpc T
  have um := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])
  have uU := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)
  have hκ := invariant_of_transparent _ _ _ (legKappa_transparent M s pc t hpc)
    (longStrPass_unitary (shoreKindCharts M) s t [true]).2
  unfold strIns
  rw [kapInsW_conj _ _ _ _ _ _ _ _ hY um.1 uU.1, longOut_legKappa M s pc t hpc,
    strIns_tilde_abs _ _ _ _ _ _ _ _ hκ (fun ra n n₂ y z => longPhi_leftProductLaw (shoreFamily M) s t
      ((shoreKindCharts M).strCarrier [true]) ra n n₂ y z)
      (fun r a b t' => (shoreFamily M).frameMul_assoc t r a b t') (frameMul_frobeniusLaw_all (shoreFamily M) t)
      ((shoreFamily M).frame_mul_unit t)]
  rw [Matrix.smul_mul, smul_kronecker, Matrix.smul_mul, Matrix.mul_smul, padConc, Matrix.mul_assoc]

/-- The contraction through `T⁺` over the longer lists, adjoint form, read through `Γ`. -/
theorem strInsL_long (hpc : IsPlace M s pc) (T : List Bool) :
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]) ⊗ₖ longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T))) *
        strInsL M (n := P + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c T *
        (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T) ⊗ₖ longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))ᴴ =
      (longMul ((shoreFamily M).Tup s × strType q [false]) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T))) ((shoreFamily M).frameMul t))ᴴ *
        ((strInsL M s pc c T ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
          longMul ((shoreFamily M).Tup s × strType q T) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])) ((shoreFamily M).frameMul t)) := by
  have hY := longOut_padConc M s pc t hpc T
  have uh := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])
  have uU := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)
  unfold strInsL
  rw [kapInsL_conj _ _ _ _ _ _ _ _ hY uU.1 uh.1, longOut_legKappa M s pc t hpc,
    strInsL_tilde_abs _ _ _ _ _ _ _ _ _ (padRet_adjoint M s pc t hpc T)
      (longPhi_rightProductLaw (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
      (longStrPass_unitary (shoreKindCharts M) s t [false]).1 (longPhi_counit M s t [false])
      (longPhi_rightProductLaw (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
      (longStrPass_unitary (shoreKindCharts M) s t T).1 (longPhi_counit M s t T)
      (fun r a b t' => (shoreFamily M).frameMul_assoc t r a b t') (frameMul_frobeniusLaw_all (shoreFamily M) t)
      ((shoreFamily M).frame_unit_mul t)]
  rw [Matrix.smul_mul, smul_kronecker, Matrix.smul_mul, Matrix.mul_smul, padConc, Matrix.mul_assoc]

/-- **The contraction through `T⁺` over the longer lists, read through `Γ`, is the contraction beside `ℛ`.** -/
theorem strCon_long (hpc : IsPlace M s pc) (T : List Bool) :
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T) ⊗ₖ longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])) *
        strCon M (n := P + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c T *
        (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]) ⊗ₖ longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))ᴴ =
      (longMul ((shoreFamily M).Tup s × strType q T) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])) ((shoreFamily M).frameMul t))ᴴ *
        ((strCon M s pc c T ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
          longMul ((shoreFamily M).Tup s × strType q [false]) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T))) ((shoreFamily M).frameMul t)) := by
  have h := congrArg conjTranspose (strInsL_long M s pc c t hpc T)
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one] at h
  unfold strCon
  simp only [Matrix.mul_assoc, conjTranspose_kronecker] at h ⊢
  exact h

theorem kapInsW_eq_assoc {Z Gh Gm : Type} [Fintype Z] [DecidableEq Z] [Fintype Gh] [DecidableEq Gh] [Fintype Gm]
    [DecidableEq Gm] (κ : Gh × Gm → ℂ) :
    kapInsW (Z := Z) κ = Carrier.assocMat Z Gh Gm * vecInsR (X := Z) κ := by
  ext ⟨⟨z, h⟩, mm⟩ z'
  rw [Carrier.assocMat_mul_apply]
  simp only [kapInsW, vecInsR, of_apply, ite_mul, one_mul, zero_mul]

/-- **The insertion through `T⁺` commutes with the passages of the further lists**, at a place. -/
theorem strIns_natural (hpc : IsPlace M s pc) (T : List Bool) :
    CommutesPass (successiveCarrierPassage (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
        (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)))
      (successiveCarrierPassage (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
        (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))) (strIns M s pc c T) := by
  have nv := commutesPass_vecInsR (c := successiveCarrierPassage
    (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
    (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))) (legKappa_transparent M s pc t hpc)
  have na := commutesPass_assoc (successiveCarrierPassage
    (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
    (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)))
    (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
    (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
  have np := ((padRet_natural M s pc t hpc T).passKron
    (CommutesPass.passOne (cX := longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))).passSmul
      ((((Real.sqrt c)⁻¹ : ℝ) : ℂ))
  have k := (nv.passComp na).passComp np
  unfold strIns
  rw [kapInsW_eq_assoc]
  exact k

end Shores

end SymPlGH.Paper.Section15Steps
