module

public import SymPlGH.Paper.Section15StepsBundlesFineRho

/-!
# Section 15.11, Lemma 15.56: the maps of `𝔉₀` over the longer lists are the maps of `𝔉₀` over `𝒩`

Over the longer lists `𝒩' = 𝒩 ⊗ ℛ`, carried by `Γ`, the passage of a string through `T⁺` is its passage over `𝒩`
followed by the passage of the further lists through the string (Lemma 15.56, (iv)), and the vector `𝟙` of `ℛ` is
transparent for the latter. So a vector of a string that passes every padded string over `𝒩'` unchanged passes every
padded string over `𝒩` unchanged. The maps of `𝔉₁` and of `𝔉₀` are the same over `𝒩'` and over `𝒩`, their tests
running over every wire that the fine classes pass (`FineMap.transfer`, `F0Map.reindex_iff`):

* `succ_mulVec_transparent`, `passesUnchanged_of_beside`: the passage over `𝒩'` passing a vector unchanged;
* `passesUnchanged_of_longer`, `QMap.of_longer`, `AnchorVector.of_longer`, `Anchored.of_longer`, `FineMap.of_longer`,
  `F0Map.of_longer`, `F0Map.to_longer`.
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

section Beside

variable {W W' R U : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] [Fintype R]
  [DecidableEq R] [Fintype U] [DecidableEq U]

/-- **The successive passage on `x ⊗ t ⊗ u`, for `u` transparent for the second passage**: the first passage on
`x ⊗ t`, beside `u`. -/
theorem succ_mulVec_transparent (cc : Matrix (W × U) (U × W) ℂ) (B : Matrix (R × U) (U × R) ℂ) {u : R → ℂ}
    (htu : Transparent B u) (x : U → ℂ) (t : W → ℂ) :
    successiveCarrierPassage cc B *ᵥ Evaluation.Frames.tensorVec x (Evaluation.Frames.tensorVec t u) =
      fun p => (cc *ᵥ Evaluation.Frames.tensorVec x t) (p.1.1, p.2) * u p.1.2 := by
  funext ⟨⟨v, r⟩, a⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, successiveCarrierPassage_apply,
    Evaluation.Frames.tensorVec]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v' _ => ?_
  calc ∑ r', (∑ h, cc (v, h) (b, v') * B (r, a) (h, r')) * (x b * (t v' * u r'))
      = ∑ h, cc (v, h) (b, v') * (x b * t v') * ∑ r', B (r, a) (h, r') * u r' := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = cc (v, a) (b, v') * (x b * t v') * u r := by
        simp only [transparent_row B htu r a, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]

/-- **A vector passing the wire over the longer lists unchanged passes the wire over `𝒩` unchanged**: if `Γ` carries
the cut passage over `𝒩'` to the cut passage over `𝒩` followed by a passage `B` with a nonzero transparent vector, and
carries the cut `Q'` to `Q ⊗ 1`, a vector that the passage over `𝒩'` passes unchanged on the range of `Q'` is passed
unchanged on the range of `Q`. -/
theorem passesUnchanged_of_beside {Γ : Matrix (W × R) W' ℂ} (hu : Γ * Γᴴ = 1 ∧ Γᴴ * Γ = 1) {Q : Matrix W W ℂ}
    {Q' : Matrix W' W' ℂ} (hΓQ : Γ * Q' = (Q ⊗ₖ (1 : Matrix R R ℂ)) * Γ) {c' : Matrix (W' × U) (U × W') ℂ}
    {c : Matrix (W × U) (U × W) ℂ} {B : Matrix (R × U) (U × R) ℂ}
    (h : PassBeside Γ (c' * ((1 : Matrix U U ℂ) ⊗ₖ Q')) (c * ((1 : Matrix U U ℂ) ⊗ₖ Q)) B) {u : R → ℂ}
    (hu0 : u ≠ 0) (htu : Transparent B u) {x₀ : U → ℂ} (hx : PassesUnchanged c' Q' x₀) :
    PassesUnchanged c Q x₀ := by
  intro t ht
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hu0
  set t' : W' → ℂ := Γᴴ *ᵥ Evaluation.Frames.tensorVec t u
  have hΓt' : Γ *ᵥ t' = Evaluation.Frames.tensorVec t u := by
    simp only [t', Matrix.mulVec_mulVec, hu.1, Matrix.one_mulVec]
  have hQ' : Q' = Γᴴ * (Q ⊗ₖ (1 : Matrix R R ℂ)) * Γ := by
    rw [Matrix.mul_assoc, ← hΓQ, ← Matrix.mul_assoc, hu.2, Matrix.one_mul]
  have ht' : Q' *ᵥ t' = t' := by
    rw [hQ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hΓt', kronecker_mulVec_tensorVec', ht,
      Matrix.one_mulVec]
  have hx' := hx t' ht'
  change c' *ᵥ Evaluation.Frames.tensorVec x₀ t' = Evaluation.Frames.tensorVec t' x₀ at hx'
  unfold PassBeside at h
  have key := congrArg (fun A => A *ᵥ Evaluation.Frames.tensorVec x₀ t') h
  simp only [← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec, ht', hΓt'] at key
  rw [hx', kronecker_mulVec_tensorVec', hΓt', Matrix.one_mulVec, succ_mulVec_transparent _ B htu,
    ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec, ht] at key
  change c *ᵥ Evaluation.Frames.tensorVec x₀ t = Evaluation.Frames.tensorVec t x₀
  funext ⟨v, a⟩
  have e := congrFun key ((v, r₀), a)
  simp only [Evaluation.Frames.tensorVec] at e ⊢
  have e' : (c *ᵥ Evaluation.Frames.tensorVec x₀ t) (v, a) * u r₀ = t v * x₀ a * u r₀ := by
    rw [← e]; ring
  exact mul_right_cancel₀ hr₀ e'

end Beside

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
  {N Pt : ℕ} (t : Fin Pt → Bool) {s : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup s → ℂ} (hpc : IsPlace M s pc)

namespace Corner

local notation "FPs" => fun T : List Bool => bothSidesFP M xfer roots conj keep positive d s hpc (padded T)
local notation "FPl" => fun T : List Bool => bothSidesFP (N := Pt + N) M xfer roots conj keep positive d
  (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)

/-- **A vector passing every padded string over the longer lists unchanged passes it over `𝒩` unchanged.** -/
theorem passesUnchanged_of_longer (L : List FineLetter) (x₀ : stringWire d L → ℂ) (T : List Bool)
    (hx : PassesUnchanged (stringThrough M d (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc)
      (fun T : List Bool => bothSidesFP (N := Pt + N) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) T L)
      (returning (shoreKindCharts M) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) (padded T))
      x₀) :
    PassesUnchanged (stringThrough M d s pc
      (fun T : List Bool => bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) T L)
      (returning (shoreKindCharts M) s pc (padded T)) x₀ := by
  have hFP : ∀ (T : List Bool) (b : Bool),
      PassBeside (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
        (finePassOf (bothSidesFP (N := Pt + N) M xfer roots conj keep positive d (CodeFamily.appendSort t s)
          (isPlace_appended M s t hpc) (padded T)) b)
        (finePassOf (bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) b)
        (listRhoPass (shoreFamily M) t (fineCarrier M d b)) :=
    fun T b => finePassOf_appended M xfer roots conj keep positive d t hpc (padded T) b
  have h := cutString_appended M d t hpc hFP T L
  have htu : Transparent (listRhoPass (shoreFamily M) t (wordCarrier M d L)) (fun _ => if True then 1 else 0) :=
    rhoPass_transparent_ind (wordCarrier M d L) (fun _ => True) (fun _ _ _ h => absurd trivial h)
      (fun _ _ _ h => absurd trivial h)
  have hu0 : (fun _ : (shoreFamily M).Tup t => if True then (1 : ℂ) else 0) ≠ 0 := by
    intro h0
    have := congrFun h0 (fun i => M.pt (t i))
    simp at this
  exact passesUnchanged_of_beside
    (longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
    (longOut_returning M s t hpc (padded T)) h hu0 htu hx

/-- **A map of the kinds (PS1) to (PS3) over the longer lists is one over `𝒩`.** -/
theorem QMap.of_longer {L L' : List FineLetter} {f : Matrix (stringWire d L') (stringWire d L) ℂ}
    (hf : QMap M d (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) FPl L L' f) :
    QMap M d s pc FPs L L' f :=
  hf.transfer

/-- **A vector of an anchor over the longer lists is one over `𝒩`.** -/
theorem AnchorVector.of_longer {L : List FineLetter} {x : stringWire d L → ℂ}
    (hx : AnchorVector M d (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) FPl L x) :
    AnchorVector M d s pc FPs L x :=
  hx.transfer

/-- **An anchored projection over the longer lists is one over `𝒩`.** -/
theorem Anchored.of_longer {L : List FineLetter} {e : Matrix (stringWire d L) (stringWire d L) ℂ}
    (he : Anchored M d (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) FPl L e) :
    Anchored M d s pc FPs L e :=
  he.transfer

/-- **A map of `𝔉₁` over the longer lists is one over `𝒩`.** -/
theorem FineMap.of_longer {L L' : List FineLetter} {g : Matrix (stringWire d L') (stringWire d L) ℂ}
    (hg : FineMap M d (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) FPl L L' g) :
    FineMap M d s pc FPs L L' g :=
  hg.transfer

/-- **A map of `𝔉₀` between objects of grade zero read over the longer lists is a map of `𝔉₀` over `𝒩`.** -/
theorem F0Map.of_longer {X X₂ : GradeZeroRange M d s pc FPs} {f : Matrix X₂.Xo X.Xo ℂ}
    (hf : F0Map (GradeZeroRange.longer M d t X FPl) (GradeZeroRange.longer M d t X₂ FPl) f) :
    F0Map X X₂ f :=
  (F0Map.reindex_iff _).1 hf

/-- **A map of `𝔉₀` over `𝒩` is a map of `𝔉₀` between the objects read over the longer lists.** -/
theorem F0Map.to_longer {X X₂ : GradeZeroRange M d s pc FPs} {f : Matrix X₂.Xo X.Xo ℂ} (hf : F0Map X X₂ f) :
    F0Map (GradeZeroRange.longer M d t X FPl) (GradeZeroRange.longer M d t X₂ FPl) f :=
  (F0Map.reindex_iff _).2 hf

end Corner

end SymPlGH.Paper.Section15Steps
