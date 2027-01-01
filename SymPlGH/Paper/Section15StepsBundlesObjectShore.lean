module

public import SymPlGH.Paper.Section15StepsBundlesObject
public import SymPlGH.Paper.Section15StepsAssemblyConcrete

/-!
# Section 15.11, Lemma 15.56 (iv): the passages of the fine classes over the longer lists

At a place `p_c` of `𝒩`, read as the place `p_c ⊗ 1` of `𝒩' = 𝒩 ⊗ ℛ`, the passages of the fine classes of rows and of
columns through the strings returning to the place over `𝒩'` (Lemma 15.39) are, carried by `Γ`, the passages over `𝒩`
followed by the passages of the fine classes through the further lists:

* `rowsPass_appended`, `colsPass_appended`: the two passages of Lemma 15.39;
* `finePassOf_appended`: the same for the passages `bothSidesFP` of a side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  {N Pt : ℕ} (s : Fin N → Bool) (t : Fin Pt → Bool) {pc : (shoreFamily M).Tup s → ℂ}

namespace Corner

include xfer roots conj keep positive d in
/-- **The passage of the fine classes of rows over the longer lists** (Lemma 15.56, (iv)): carried by `Γ_T`, the
passage through the string returning to the place over `𝒩'` is the passage over `𝒩` followed by the passage of the
fine classes of rows through the further lists by `ρ`. -/
theorem rowsPass_appended (hpc : IsPlace M s pc) (T : List Bool) :
    PassBeside (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
      (rowsPass M (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) T) (rowsPass M s pc T)
      (listRhoPass (shoreFamily M) t M.DL) := by
  have hfin := transfer_finitePowerRays M xfer roots conj keep positive 0 0
  have hpc' := isPlace_appended M s t hpc
  have hS := stripPass_hom M xfer roots conj keep positive hfin d T
  have h1 := longOut_returning M s t hpc T
  have h2 : longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T) *
      (returning (shoreKindCharts M) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) T)ᴴ =
      ((returning (shoreKindCharts M) s pc T)ᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T) := by
    rw [returning_herm M hpc' T, returning_herm M hpc T, h1]
  exact (listPass_appended (shoreFamily M) s t M.DL ((shoreKindCharts M).strCarrier T) hS).theta 1 h1 h2

include xfer roots conj keep positive d in
/-- **The passage of the fine classes of columns over the longer lists** (Lemma 15.56, (iv)). -/
theorem colsPass_appended (hpc : IsPlace M s pc) (T : List Bool) :
    PassBeside (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
      (colsPass M (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) T) (colsPass M s pc T)
      (listRhoPass (shoreFamily M) t M.DR) := by
  have hfinC := transfer_finitePowerRaysC M xfer roots conj keep positive 0 0
  have hpc' := isPlace_appended M s t hpc
  have hS := stripPassC_hom M xfer roots conj keep positive d hfinC T
  have h1 := longOut_returning M s t hpc T
  have h2 : longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T) *
      (returning (shoreKindCharts M) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) T)ᴴ =
      ((returning (shoreKindCharts M) s pc T)ᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T) := by
    rw [returning_herm M hpc' T, returning_herm M hpc T, h1]
  exact (listPass_appended (shoreFamily M) s t M.DR ((shoreKindCharts M).strCarrier T) hS).theta 1 h1 h2

include xfer roots conj keep positive d in
/-- **The passages `bothSidesFP` of a side over the longer lists** (Lemma 15.56, (iv)): carried by `Γ_T`, the passage of
the fine classes of the side `b` through the string returning to the place over `𝒩'` is the passage over `𝒩` followed
by the passage of the fine classes through the further lists. -/
theorem finePassOf_appended {s : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup s → ℂ} (hpc : IsPlace M s pc)
    (T : List Bool) (b : Bool) :
    PassBeside (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier T))
      (finePassOf (bothSidesFP (N := Pt + N) M xfer roots conj keep positive d (CodeFamily.appendSort t s)
        (isPlace_appended M s t hpc) T) b)
      (finePassOf (bothSidesFP M xfer roots conj keep positive d s hpc T) b)
      (listRhoPass (shoreFamily M) t (fineCarrier M d b)) := by
  cases b
  · exact rowsPass_appended M xfer roots conj keep positive d s t hpc T
  · exact colsPass_appended M xfer roots conj keep positive d s t hpc T

end Corner


section Compress

variable {X R U Z : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U]
  [Fintype Z] [DecidableEq Z]

/-- **The successive passage compressed to a subspace**: if the first passage carries the subspace `ι` of the passing
wire into its range `ι ιᴴ`, the compression of the successive passage is the successive passage of the compressions. -/
theorem successive_compress (c : Matrix (X × U) (U × X) ℂ) (B : Matrix (R × U) (U × R) ℂ) (I : Matrix U Z ℂ)
    (hk : ((1 : Matrix X X ℂ) ⊗ₖ (I * Iᴴ)) * (c * (I ⊗ₖ (1 : Matrix X X ℂ))) = c * (I ⊗ₖ (1 : Matrix X X ℂ))) :
    ((1 : Matrix (X × R) (X × R) ℂ) ⊗ₖ Iᴴ) * successiveCarrierPassage c B * (I ⊗ₖ (1 : Matrix (X × R) (X × R) ℂ)) =
      successiveCarrierPassage (((1 : Matrix X X ℂ) ⊗ₖ Iᴴ) * c * (I ⊗ₖ (1 : Matrix X X ℂ)))
        (((1 : Matrix R R ℂ) ⊗ₖ Iᴴ) * B * (I ⊗ₖ (1 : Matrix R R ℂ))) := by
  ext ⟨⟨x, r⟩, z⟩ ⟨z', ⟨x', r'⟩⟩
  have hk' : ∀ h', ∑ h, (I * Iᴴ) h' h * ∑ b, c (x, h) (b, x') * I b z' = ∑ b, c (x, h') (b, x') * I b z' := by
    intro h'
    have e := congrFun (congrFun hk (x, h')) (z', x')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at e
    simpa only [Matrix.mul_apply] using e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, successiveCarrierPassage_apply,
    conjTranspose_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.mk.injEq, ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  have p5 : ∀ g : Z → U → U → U → U → ℂ, (∑ k, ∑ h', ∑ a, ∑ b, ∑ h, g k h' a b h) =
      ∑ a, ∑ h', ∑ h, ∑ b, ∑ k, g k h' a b h := by
    intro g
    have h1 : (∑ k, ∑ h', ∑ a, ∑ b, ∑ h, g k h' a b h) =
        ∑ p : Z × U × U × U × U, g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
      simp only [Fintype.sum_prod_type]
    have h2 : (∑ a, ∑ h', ∑ h, ∑ b, ∑ k, g k h' a b h) =
        ∑ p : U × U × U × U × Z, g p.2.2.2.2 p.2.1 p.1 p.2.2.2.1 p.2.2.1 := by
      simp only [Fintype.sum_prod_type]
    rw [h1, h2]
    exact Fintype.sum_equiv
      { toFun := fun p => (p.2.2.1, p.2.1, p.2.2.2.2, p.2.2.2.1, p.1)
        invFun := fun p => (p.2.2.2.2, p.2.1, p.1, p.2.2.2.1, p.2.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun _ => rfl
  calc (∑ b, (∑ a, star (I a z) * ∑ h, c (x, h) (b, x') * B (r, a) (h, r')) * I b z')
      = ∑ a, ∑ h', star (I a z) * B (r, a) (h', r') * ∑ b, c (x, h') (b, x') * I b z' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, ∑ h', star (I a z) * B (r, a) (h', r') * ∑ h, (I * Iᴴ) h' h * ∑ b, c (x, h) (b, x') * I b z' := by
        simp only [hk']
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_apply, conjTranspose_apply]
        conv_rhs => rw [p5]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The relation compressed to a subspace of the passing wire** that the passage through `W` keeps. -/
theorem PassBeside.compress {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    {Γ : Matrix (W × R) W' ℂ} {c' : Matrix (W' × U) (U × W') ℂ} {c : Matrix (W × U) (U × W) ℂ}
    {B : Matrix (R × U) (U × R) ℂ} (h : PassBeside Γ c' c B) (I : Matrix U Z ℂ)
    (hk : ((1 : Matrix W W ℂ) ⊗ₖ (I * Iᴴ)) * (c * (I ⊗ₖ (1 : Matrix W W ℂ))) = c * (I ⊗ₖ (1 : Matrix W W ℂ))) :
    PassBeside Γ (((1 : Matrix W' W' ℂ) ⊗ₖ Iᴴ) * c' * (I ⊗ₖ (1 : Matrix W' W' ℂ)))
      (((1 : Matrix W W ℂ) ⊗ₖ Iᴴ) * c * (I ⊗ₖ (1 : Matrix W W ℂ)))
      (((1 : Matrix R R ℂ) ⊗ₖ Iᴴ) * B * (I ⊗ₖ (1 : Matrix R R ℂ))) := by
  unfold PassBeside at h ⊢
  have e1 : (Γ ⊗ₖ (1 : Matrix Z Z ℂ)) * ((1 : Matrix W' W' ℂ) ⊗ₖ Iᴴ) =
      ((1 : Matrix (W × R) (W × R) ℂ) ⊗ₖ Iᴴ) * (Γ ⊗ₖ (1 : Matrix U U ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have e2 : ((1 : Matrix U U ℂ) ⊗ₖ Γ) * (I ⊗ₖ (1 : Matrix W' W' ℂ)) =
      (I ⊗ₖ (1 : Matrix (W × R) (W × R) ℂ)) * ((1 : Matrix Z Z ℂ) ⊗ₖ Γ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  rw [← successive_compress c B I hk]
  calc (Γ ⊗ₖ (1 : Matrix Z Z ℂ)) * (((1 : Matrix W' W' ℂ) ⊗ₖ Iᴴ) * c' * (I ⊗ₖ (1 : Matrix W' W' ℂ)))
      = ((1 : Matrix (W × R) (W × R) ℂ) ⊗ₖ Iᴴ) * ((Γ ⊗ₖ (1 : Matrix U U ℂ)) * c') *
          (I ⊗ₖ (1 : Matrix W' W' ℂ)) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1]; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (W × R) (W × R) ℂ) ⊗ₖ Iᴴ) * successiveCarrierPassage c B *
          (((1 : Matrix U U ℂ) ⊗ₖ Γ) * (I ⊗ₖ (1 : Matrix W' W' ℂ))) := by
        rw [h]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [e2]; simp only [Matrix.mul_assoc]

/-- **A transparent vector separates the second passage**: if `Q` on the passing wire commutes with the successive
passage through `W` and `R`, and `W` has a nonzero vector transparent for the first passage, `Q` commutes with the
passage through `R`. -/
theorem comm_of_transparent {W : Type} [Fintype W] [DecidableEq W] (Cm : Matrix (W × U) (U × W) ℂ)
    (B : Matrix (R × U) (U × R) ℂ) (Q : Matrix U U ℂ) {w : W → ℂ} (hw : w ≠ 0) (ht : Transparent Cm w)
    (hK : ((1 : Matrix (W × R) (W × R) ℂ) ⊗ₖ Q) * successiveCarrierPassage Cm B =
      successiveCarrierPassage Cm B * (Q ⊗ₖ (1 : Matrix (W × R) (W × R) ℂ))) :
    ((1 : Matrix R R ℂ) ⊗ₖ Q) * B = B * (Q ⊗ₖ (1 : Matrix R R ℂ)) := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hw
  have htr : ∀ h b, ∑ v', Cm (v, h) (b, v') * w v' = if h = b then w v else 0 := by
    intro h b
    have := congrFun (ht h b) v
    simp only [Matrix.mulVec, dotProduct, passageBlock] at this
    rw [this]
    split_ifs <;> simp
  ext ⟨r, a₀⟩ ⟨b, r'⟩
  have key : w v * (∑ a, Q a₀ a * B (r, a) (b, r')) = w v * (∑ b', B (r, a₀) (b', r') * Q b' b) := by
    have e : ∀ v', (((1 : Matrix (W × R) (W × R) ℂ) ⊗ₖ Q) * successiveCarrierPassage Cm B) ((v, r), a₀) (b, (v', r')) =
        (successiveCarrierPassage Cm B * (Q ⊗ₖ (1 : Matrix (W × R) (W × R) ℂ))) ((v, r), a₀) (b, (v', r')) :=
      fun v' => by rw [hK]
    have e2 : ∑ v', (((1 : Matrix (W × R) (W × R) ℂ) ⊗ₖ Q) * successiveCarrierPassage Cm B) ((v, r), a₀) (b, (v', r')) *
        w v' = ∑ v', (successiveCarrierPassage Cm B * (Q ⊗ₖ (1 : Matrix (W × R) (W × R) ℂ))) ((v, r), a₀) (b, (v', r')) *
        w v' := Finset.sum_congr rfl fun v' _ => by rw [e v']
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, successiveCarrierPassage_apply,
      Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e2
    simp only [Finset.sum_mul] at e2
    have l1 : ∀ a, ∑ v', ∑ h, Q a₀ a * Cm (v, h) (b, v') * B (r, a) (h, r') * w v' = Q a₀ a * w v * B (r, a) (b, r') := by
      intro a
      rw [Finset.sum_comm]
      have : ∀ h, ∑ v', Q a₀ a * Cm (v, h) (b, v') * B (r, a) (h, r') * w v' =
          Q a₀ a * B (r, a) (h, r') * ∑ v', Cm (v, h) (b, v') * w v' := fun h => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [this, htr, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have l2 : ∀ b', ∑ v', ∑ h, Cm (v, h) (b', v') * B (r, a₀) (h, r') * Q b' b * w v' =
        w v * B (r, a₀) (b', r') * Q b' b := by
      intro b'
      rw [Finset.sum_comm]
      have : ∀ h, ∑ v', Cm (v, h) (b', v') * B (r, a₀) (h, r') * Q b' b * w v' =
          B (r, a₀) (h, r') * Q b' b * ∑ v', Cm (v, h) (b', v') * w v' := fun h => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [this, htr, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hL : (∑ x, ∑ i, (Q a₀ i * ∑ h, Cm (v, h) (b, x) * B (r, i) (h, r')) * w x) =
        w v * ∑ a, Q a₀ a * B (r, a) (b, r') := by
      calc _ = ∑ a, ∑ v', ∑ h, Q a₀ a * Cm (v, h) (b, v') * B (r, a) (h, r') * w v' := by
            rw [Finset.sum_comm]
            simp only [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              ring
        _ = _ := by
            simp only [l1, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
    have hR : (∑ x, ∑ x_1, ∑ i, Cm (v, i) (x_1, x) * B (r, a₀) (i, r') * Q x_1 b * w x) =
        w v * ∑ b', B (r, a₀) (b', r') * Q b' b := by
      rw [Finset.sum_comm]
      simp only [l2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [← hL, ← hR]
    exact e2
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_eq_single r (fun x hx => by simp [Ne.symm hx])]
  simp only [ite_true]
  exact mul_left_cancel₀ hv key

/-- **The passage of the further lists through a subspace kept by it is unitary.** -/
theorem objCompress_unitary (B : Matrix (R × U) (U × R) ℂ) (I : Matrix U Z ℂ) (hI : Iᴴ * I = 1)
    (hB : Bᴴ * B = 1 ∧ B * Bᴴ = 1)
    (hQ : ((1 : Matrix R R ℂ) ⊗ₖ (I * Iᴴ)) * B = B * ((I * Iᴴ) ⊗ₖ (1 : Matrix R R ℂ))) :
    (((1 : Matrix R R ℂ) ⊗ₖ Iᴴ) * B * (I ⊗ₖ (1 : Matrix R R ℂ)))ᴴ *
        (((1 : Matrix R R ℂ) ⊗ₖ Iᴴ) * B * (I ⊗ₖ (1 : Matrix R R ℂ))) = 1 ∧
      (((1 : Matrix R R ℂ) ⊗ₖ Iᴴ) * B * (I ⊗ₖ (1 : Matrix R R ℂ))) *
        (((1 : Matrix R R ℂ) ⊗ₖ Iᴴ) * B * (I ⊗ₖ (1 : Matrix R R ℂ)))ᴴ = 1 := by
  have hIQ : Iᴴ * (I * Iᴴ) * I = 1 := by rw [← Matrix.mul_assoc, hI, Matrix.one_mul, hI]
  have k1 : ((1 : Matrix R R ℂ) ⊗ₖ I) * ((1 : Matrix R R ℂ) ⊗ₖ Iᴴ) = (1 : Matrix R R ℂ) ⊗ₖ (I * Iᴴ) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have k2 : (I ⊗ₖ (1 : Matrix R R ℂ)) * (Iᴴ ⊗ₖ (1 : Matrix R R ℂ)) = (I * Iᴴ) ⊗ₖ (1 : Matrix R R ℂ) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have k3 : (Iᴴ ⊗ₖ (1 : Matrix R R ℂ)) * ((I * Iᴴ) ⊗ₖ (1 : Matrix R R ℂ)) * (I ⊗ₖ (1 : Matrix R R ℂ)) = 1 := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hIQ,
      one_kronecker_one]
  have k4 : ((1 : Matrix R R ℂ) ⊗ₖ Iᴴ) * ((1 : Matrix R R ℂ) ⊗ₖ (I * Iᴴ)) * ((1 : Matrix R R ℂ) ⊗ₖ I) = 1 := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hIQ,
      one_kronecker_one]
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose]
  constructor
  · calc _ = (Iᴴ ⊗ₖ (1 : Matrix R R ℂ)) * Bᴴ * (((1 : Matrix R R ℂ) ⊗ₖ I) * ((1 : Matrix R R ℂ) ⊗ₖ Iᴴ) * B) *
            (I ⊗ₖ (1 : Matrix R R ℂ)) := by simp only [Matrix.mul_assoc]
      _ = (Iᴴ ⊗ₖ (1 : Matrix R R ℂ)) * (Bᴴ * B) * ((I * Iᴴ) ⊗ₖ (1 : Matrix R R ℂ)) * (I ⊗ₖ (1 : Matrix R R ℂ)) := by
          rw [k1, hQ]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hB.1, Matrix.mul_one, k3]
  · calc _ = ((1 : Matrix R R ℂ) ⊗ₖ Iᴴ) * (B * ((I ⊗ₖ (1 : Matrix R R ℂ)) * (Iᴴ ⊗ₖ (1 : Matrix R R ℂ)))) * Bᴴ *
            ((1 : Matrix R R ℂ) ⊗ₖ I) := by simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix R R ℂ) ⊗ₖ Iᴴ) * ((1 : Matrix R R ℂ) ⊗ₖ (I * Iᴴ)) * (B * Bᴴ) * ((1 : Matrix R R ℂ) ⊗ₖ I) := by
          rw [k2, ← hQ]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hB.2, Matrix.mul_one, k4]

end Compress

/-! ### Strings of fine classes and objects of grade zero -/

/-- **The carrier of a letter**: the fine wire of its side, or its dual (Lemma 13.10). -/
def objLetterCarrier (l : FineLetter) : (shoreFamily M).Carrier (fineWire d l.1) :=
  if l.2 then StepsDualCarrier.dualCarrier (fineCarrier M d l.1) else fineCarrier M d l.1

/-- **The carrier of a string of fine classes**: the coarse codes pass it letter by letter. -/
def wordCarrier : (L : List FineLetter) → (shoreFamily M).Carrier (stringWire d L)
  | [] => CodeFamily.Carrier.unitC (shoreFamily M)
  | l :: L => (objLetterCarrier M d l).tensor (wordCarrier L)

theorem passBeside_unit {W W' R : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] [Fintype R]
    [DecidableEq R] (Γ : Matrix (W × R) W' ℂ) :
    PassBeside Γ (Matrix.of fun (p : W' × Unit) (r : Unit × W') => if p.1 = r.2 then (1 : ℂ) else 0)
      (Matrix.of fun (p : W × Unit) (r : Unit × W) => if p.1 = r.2 then (1 : ℂ) else 0)
      (Matrix.of fun (p : R × Unit) (r : Unit × R) => if p.1 = r.2 then (1 : ℂ) else 0) := by
  unfold PassBeside
  ext ⟨⟨w, r⟩, u⟩ ⟨u', w'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, successiveCarrierPassage_apply, of_apply,
    Fintype.sum_unique, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  simp

/-- **A string of fine classes over the longer lists** (Lemma 15.56, (iv), letter by letter): if the fine classes of
both sides pass `W' ≅ W ⊗ ℛ` as their passages through `W` followed by those through the further lists, so does every
string, the further lists passing it through its carrier. -/
theorem stringPass_appended {Pt' : ℕ} {t₀ : Fin Pt' → Bool} {W W' : Type} [Fintype W]
    [DecidableEq W] [Fintype W'] [DecidableEq W']
    (Γ : Matrix (W × (shoreFamily M).Tup t₀) W' ℂ) (hu : Γ * Γᴴ = 1 ∧ Γᴴ * Γ = 1)
    {c' : ∀ b : Bool, Matrix (W' × fineWire d b) (fineWire d b × W') ℂ}
    {c : ∀ b : Bool, Matrix (W × fineWire d b) (fineWire d b × W) ℂ}
    (h : ∀ b, PassBeside Γ (c' b) (c b) (listRhoPass (shoreFamily M) t₀ (fineCarrier M d b))) :
    ∀ L : List FineLetter, PassBeside Γ (stringPass d c' L) (stringPass d c L)
      (listRhoPass (shoreFamily M) t₀ (wordCarrier M d L))
  | [] => by
    have e : listRhoPass (shoreFamily M) t₀ (wordCarrier M d []) =
        Matrix.of fun (p : (shoreFamily M).Tup t₀ × Unit) (r : Unit × (shoreFamily M).Tup t₀) =>
          if p.1 = r.2 then (1 : ℂ) else 0 := by
      ext ⟨r, x⟩ ⟨x', r'⟩
      exact congrFun (congrFun (listRhoPass_unitC (shoreFamily M) t₀) (r, x)) (x', r')
    rw [e]
    exact passBeside_unit Γ
  | ⟨b, du⟩ :: L => by
    have ih := stringPass_appended Γ hu h L
    have e : listRhoPass (shoreFamily M) t₀ (wordCarrier M d ((b, du) :: L)) =
        successiveCablePassage (listRhoPass (shoreFamily M) t₀ (objLetterCarrier M d (b, du)))
          (listRhoPass (shoreFamily M) t₀ (wordCarrier M d L)) := by
      ext ⟨r, x⟩ ⟨x', r'⟩
      exact congrFun (congrFun (listRhoPass_tensor (shoreFamily M) t₀ (objLetterCarrier M d (b, du))
        (wordCarrier M d L)) (r, x)) (x', r')
    rw [e]
    have hl : PassBeside Γ (letterPass d c' (b, du)) (letterPass d c (b, du))
        (listRhoPass (shoreFamily M) t₀ (objLetterCarrier M d (b, du))) := by
      cases du
      · exact h b
      · have := (h b).dual hu
        rwa [letterPassDual_listRhoPass] at this
    exact hl.cable ih

/-- **The passage of the further lists through an object** `X ⊂ X_L` (Lemma 15.56, (v)): the passage through the string
`L` of its letters, compressed by the inclusion `ι`. -/
def objRhoOf (L : List FineLetter) {Xo : Type} [Fintype Xo] [DecidableEq Xo] (incl : Matrix (stringWire d L) Xo ℂ)
    {Pt' : ℕ} (t₀ : Fin Pt' → Bool) : Matrix ((shoreFamily M).Tup t₀ × Xo) (Xo × (shoreFamily M).Tup t₀) ℂ :=
  ((1 : Matrix ((shoreFamily M).Tup t₀) ((shoreFamily M).Tup t₀) ℂ) ⊗ₖ inclᴴ) *
    listRhoPass (shoreFamily M) t₀ (wordCarrier M d L) * (incl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t₀) _ ℂ))

section Objects

variable {s : Fin N → Bool} {pc : (shoreFamily M).Tup s → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) s (shoreFineWires M d) pc (padded T)}
  {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) (CodeFamily.appendSort t s) (shoreFineWires M d)
    ((shoreFamily M).appendedConst t s pc) (padded T)}

/-- **The passage of an object over the longer lists**: the passage of its string through the padded strings over
`𝒩'`, compressed to the object, `ιᴴ c' ι (1 ⊗ T⁺)`. -/
abbrev objPassAppended (FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) (CodeFamily.appendSort t s)
      (shoreFineWires M d) ((shoreFamily M).appendedConst t s pc) (padded T)) (X : GradeZeroRange M d s pc FP) (T : List Bool) :
    Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded T)) × X.Xo)
      (X.Xo × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded T))) ℂ :=
  ((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded T)) _ ℂ) ⊗ₖ X.inclᴴ) *
    stringThrough M d (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) FP' T X.word *
    (X.incl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded T)) _ ℂ)) *
    ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) (CodeFamily.appendSort t s)
      ((shoreFamily M).appendedConst t s pc) (padded T))

theorem incl_kron_returning {Y Xo V : Type} [Fintype Y] [DecidableEq Y] [Fintype Xo] [DecidableEq Xo] [Fintype V]
    [DecidableEq V] (I : Matrix Y Xo ℂ) (Rm : Matrix V V ℂ) :
    (I ⊗ₖ (1 : Matrix V V ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Rm) = ((1 : Matrix Y Y ℂ) ⊗ₖ Rm) * (I ⊗ₖ (1 : Matrix V V ℂ)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

/-- **The cut passage of a string over the longer lists**, carried by `Γ`. -/
theorem cutString_appended (hpc : IsPlace M s pc)
    (hFP : ∀ (T : List Bool) (b : Bool), PassBeside (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
      (finePassOf (FP' T) b) (finePassOf (FP T) b) (listRhoPass (shoreFamily M) t (fineCarrier M d b)))
    (T : List Bool) (L : List FineLetter) :
    PassBeside (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
      (stringThrough M d (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) FP' T L *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ returning (shoreKindCharts M) (CodeFamily.appendSort t s)
          ((shoreFamily M).appendedConst t s pc) (padded T)))
      (stringThrough M d s pc FP T L *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ returning (shoreKindCharts M) s pc (padded T)))
      (listRhoPass (shoreFamily M) t (wordCarrier M d L)) :=
  (stringPass_appended M d (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
    (longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
    (c' := fun b => finePassOf (FP' T) b) (c := fun b => finePassOf (FP T) b) (hFP T) L).cutRight
    (longOut_returning M s t hpc (padded T))

/-- **The object over the longer lists** (Lemma 15.56, (iv) for the objects of grade zero): if the fine classes pass
the padded strings over `𝒩'` as over `𝒩` followed by the further lists, the passage of an object of grade zero through
`T⁺` over `𝒩'`, carried by `Γ`, is its passage over `𝒩` followed by the passage of the further lists through the
object. -/
theorem objectPass_appended (hpc : IsPlace M s pc)
    (hFP : ∀ (T : List Bool) (b : Bool), PassBeside (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
      (finePassOf (FP' T) b) (finePassOf (FP T) b) (listRhoPass (shoreFamily M) t (fineCarrier M d b)))
    (X : GradeZeroRange M d s pc FP) (hk : X.KeepsAll) (T : List Bool) :
    PassBeside (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
      (objPassAppended M d t FP' X T) (X.pass T) (objRhoOf M d X.word X.incl t) := by
  have hcut := cutString_appended M d t hpc hFP T X.word
  have hkeep : ((1 : Matrix ((shoreFamily M).Tup s × strType q (padded T)) ((shoreFamily M).Tup s × strType q (padded T)) ℂ) ⊗ₖ (X.incl * X.inclᴴ)) *
      ((stringThrough M d s pc FP T X.word *
        ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ returning (shoreKindCharts M) s pc (padded T))) *
        (X.incl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup s × strType q (padded T)) ((shoreFamily M).Tup s × strType q (padded T)) ℂ))) =
      (stringThrough M d s pc FP T X.word *
        ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ returning (shoreKindCharts M) s pc (padded T))) *
        (X.incl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup s × strType q (padded T)) ((shoreFamily M).Tup s × strType q (padded T)) ℂ)) := by
    rw [← Matrix.mul_assoc, hk T, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_assoc X.incl, X.iso,
      Matrix.mul_one, Matrix.one_mul]
  have hc := hcut.compress X.incl hkeep
  unfold objPassAppended GradeZeroRange.pass
  rw [Matrix.mul_assoc _ (X.incl ⊗ₖ _), incl_kron_returning, Matrix.mul_assoc _ (X.incl ⊗ₖ _), incl_kron_returning]
  simp only [← Matrix.mul_assoc] at hc ⊢
  exact hc

/-- **An object of grade zero read over the longer lists**: the same string, inclusion and part of grade zero; it is
admitted over `𝒩'` as over `𝒩`, (O1) and (O2) not depending on the list algebra. -/
def GradeZeroRange.longer (X : GradeZeroRange M d s pc FP)
    (FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) (CodeFamily.appendSort t s) (shoreFineWires M d)
      ((shoreFamily M).appendedConst t s pc) (padded T)) :
    GradeZeroRange M d (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) FP' :=
  X.reindex FP'

theorem GradeZeroRange.longer_pass (X : GradeZeroRange M d s pc FP) (T : List Bool) :
    (GradeZeroRange.longer M d t X FP').pass T = objPassAppended M d t FP' X T := rfl

/-- **The further lists pass the object**: the projection onto an object of grade zero commutes with the passage of
the further lists through its string, when the object is kept by its passages over `𝒩'`. -/
theorem objRho_comm (hpc : IsPlace M s pc)
    (hFP : ∀ (T : List Bool) (b : Bool), PassBeside (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
      (finePassOf (FP' T) b) (finePassOf (FP T) b) (listRhoPass (shoreFamily M) t (fineCarrier M d b)))
    (X : GradeZeroRange M d s pc FP) (hk' : (GradeZeroRange.longer M d t X FP').KeepsAll) :
    ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ (X.incl * X.inclᴴ)) *
        listRhoPass (shoreFamily M) t (wordCarrier M d X.word) =
      listRhoPass (shoreFamily M) t (wordCarrier M d X.word) *
        ((X.incl * X.inclᴴ) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) := by
  have hcut := cutString_appended M d t hpc hFP [] X.word
  unfold PassBeside at hcut
  set Γ := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded []))
  set Q := X.incl * X.inclᴴ
  set C' := stringThrough M d (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) FP' [] X.word *
    ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ returning (shoreKindCharts M)
      (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) (padded []))
  set Cm := stringThrough M d s pc FP [] X.word *
    ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ returning (shoreKindCharts M) s pc (padded []))
  set B := listRhoPass (shoreFamily M) t (wordCarrier M d X.word)
  have hu := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded []))
  have hkC : ((1 : Matrix _ _ ℂ) ⊗ₖ Q) * C' = C' * (Q ⊗ₖ (1 : Matrix _ _ ℂ)) := hk' []
  have hK : ((1 : Matrix (((shoreFamily M).Tup s × strType q (padded [])) × (shoreFamily M).Tup t)
      (((shoreFamily M).Tup s × strType q (padded [])) × (shoreFamily M).Tup t) ℂ) ⊗ₖ Q) *
        successiveCarrierPassage Cm B = successiveCarrierPassage Cm B * (Q ⊗ₖ (1 : Matrix _ _ ℂ)) := by
    have e1 : successiveCarrierPassage Cm B = (Γ ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) *
        C' * ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ Γᴴ) := by
      rw [hcut, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hu.1, one_kronecker_one, Matrix.mul_one]
    have k1 : ((1 : Matrix (((shoreFamily M).Tup s × strType q (padded [])) × (shoreFamily M).Tup t)
        (((shoreFamily M).Tup s × strType q (padded [])) × (shoreFamily M).Tup t) ℂ) ⊗ₖ Q) *
        (Γ ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) =
        (Γ ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) * ((1 : Matrix _ _ ℂ) ⊗ₖ Q) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    have k2 : (Q ⊗ₖ (1 : Matrix _ _ ℂ)) * ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ Γᴴ) =
        ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ Γᴴ) * (Q ⊗ₖ (1 : Matrix _ _ ℂ)) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    rw [e1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, k1, Matrix.mul_assoc _ _ C', hkC, Matrix.mul_assoc,
      Matrix.mul_assoc, k2]
    simp only [Matrix.mul_assoc]
  have hh : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (finePassOf (FP []) b) a a')ᴴ =
      passageBlock (finePassOf (FP []) b) a a' := by
    intro b; cases b
    · exact (FP []).blocks_hermL
    · exact (FP []).blocks_hermR
  have htw : ∀ b, Transparent (finePassOf (FP []) b) (FP []).seed := by
    intro b; cases b
    · exact (FP []).seed_transparentL
    · exact (FP []).seed_transparentR
  have hts := stringPass_transparent_of d (fun b => finePassOf (FP []) b) hh htw X.word
  have htC : Transparent Cm (FP []).seed := by
    intro a b
    rw [passageBlock_mul_cut, ← Matrix.mulVec_mulVec, (FP []).seed_mem]
    exact hts a b
  exact comm_of_transparent Cm B Q (FP []).seed_ne htC hK

/-- **The passage of the further lists through an object of grade zero is unitary.** -/
theorem objRho_unitary (hpc : IsPlace M s pc)
    (hFP : ∀ (T : List Bool) (b : Bool), PassBeside (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
      (finePassOf (FP' T) b) (finePassOf (FP T) b) (listRhoPass (shoreFamily M) t (fineCarrier M d b)))
    (X : GradeZeroRange M d s pc FP) (hk' : (GradeZeroRange.longer M d t X FP').KeepsAll) :
    (objRhoOf M d X.word X.incl t)ᴴ * objRhoOf M d X.word X.incl t = 1 ∧
      objRhoOf M d X.word X.incl t * (objRhoOf M d X.word X.incl t)ᴴ = 1 :=
  objCompress_unitary _ X.incl X.iso
    ⟨by rw [conjTranspose_conjTranspose]; exact (framePassage_unitary (shoreFamily M) t (wordCarrier M d X.word)).1,
      by rw [conjTranspose_conjTranspose]; exact (framePassage_unitary (shoreFamily M) t (wordCarrier M d X.word)).2⟩
    (objRho_comm M d t hpc hFP X hk')

end Objects

end SymPlGH.Paper.Section15Steps
