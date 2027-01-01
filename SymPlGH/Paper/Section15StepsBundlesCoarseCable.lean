module

public import SymPlGH.Paper.Section15StepsBundlesWireLemma
public import SymPlGH.Paper.Section15StepsBundlesBraidBlock
public import SymPlGH.Paper.Section15StepsLiftsTraces
public import SymPlGH.Paper.Section15StepsBundlesTauRealIntertwinePlace
public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsConcrete
public import SymPlGH.Paper.Section15StepsAssemblyConcreteRealisations
public import SymPlGH.Paper.Section15StepsLiftsInverseConcreteAssembly
public import SymPlGH.Paper.Section15StepsLiftsInverseConcrete

/-!
# Section 15.11, Lemma 15.57: the passage of any further list through a bundle is the cable of the coarse passages

For an object `X` of grade zero at a place of `𝒩` and its lift on the range of an isometry `i`, let `P_X` be the carrier
of the codes on the lift (`bundleCarrierOf`: the code `b` passes by the passage `τ` of the further list `![b]`).
Then for every further list `ℛ` on the kinds `t`, the passage `τ_t : ℛ ⊗ X^♮ → X^♮ ⊗ ℛ` of Lemma 15.56 is the cable of
the code passages, `τ_t = framePassage P_X t` (proof of Lemma 15.57):

* `longPhi_eq_framePassage`: the passage of `ℛ` through `𝒩 ⊗ T` is the cable through the carrier
  `𝒪_𝒩 ⊗ Q_T` of the tuples and the string;
* `carrierHom_of_one_intertwine`: a map carrying the passage of every code `![b]` is a map of carriers;
* `framePassage_eq_of_intertwine`: a passage carried by a map of carriers with `ρ^* ρ = ν ≠ 0` to the cable is the
  cable;
* `Corner.placeRealisation_gram`: the realisation read out of the string satisfies `ρ^* ρ = ν > 0`;
* `bundleReal_hom`: the realisation of the lift is a map of carriers from `P_X` to `𝒪_𝒩 ⊗ Q_{T_X}`;
* `longTau_eq_framePassage`: **`τ_t = framePassage P_X t`** for every `t`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Paper.Section15 (tupCarrier)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} {N Pt : ℕ} (s : Fin N → Bool) (t : Fin Pt → Bool) {Y : Type} [Fintype Y]
  [DecidableEq Y]

/-- **The passage of the further lists through `𝒩 ⊗ Y` is the cable through the tensor carrier** of the tuples of `𝒩`
and of `Y`: `Φ = framePassage (𝒪_s ⊗ Q) t`. -/
theorem longPhi_eq_framePassage (Q : F.Carrier Y) :
    longPhi F s t Q = F.framePassage ((tupCarrier F s).tensor Q) t := by
  ext ⟨⟨b, y⟩, r⟩ ⟨ra, ⟨b₂, y₀⟩⟩
  rw [longPhi_apply, framePassage_tensor_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [tailCross_swap_eq_blockPass F t s b b₂ h ra]
  rfl

end Generic

section Hom

variable {F : CodeFamily Bool} {L Z : Type} [Fintype L] [DecidableEq L] [Fintype Z] [DecidableEq Z]

/-- **A map carrying the passage of every code is a map of carriers**: if `(ρ ⊗ 1) P_b = Q_{![b]} (1 ⊗ ρ)` for the
passage `P_b` of each code `b` (relabelled to the lists `![b]`), then `ρ` is natural for the codes. -/
theorem carrierHom_of_one_intertwine {P : F.Carrier L} {Q : F.Carrier Z} (ρ : Matrix Z L ℂ)
    (h : ∀ b : Bool, (ρ ⊗ₖ (1 : Matrix (F.Tup ![b]) (F.Tup ![b]) ℂ)) *
        (P.pass b).submatrix (Prod.map id (oneTupEquiv b)) (Prod.map (oneTupEquiv b) id) =
      F.framePassage Q ![b] * ((1 : Matrix (F.Tup ![b]) (F.Tup ![b]) ℂ) ⊗ₖ ρ)) :
    CodeFamily.Carrier.Hom P Q ρ := by
  intro b a c
  have hb := h b
  rw [framePassage_one] at hb
  ext y l
  have e := congrFun (congrFun hb (y, (oneTupEquiv b).symm a)) ((oneTupEquiv b).symm c, l)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Prod.map_apply, id, Equiv.apply_symm_apply, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  rw [Finset.sum_comm] at e
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Equiv.apply_symm_apply] at e
  simp only [Matrix.mul_apply, passageBlock]
  exact e.symm

/-- **A passage carried by a map of carriers to the cable is the cable**: if `ρ : L → Z` is natural for the codes,
`ρ^* ρ = ν` with `ν ≠ 0`, and `(ρ ⊗ 1) τ = framePassage Q t (1 ⊗ ρ)`, then `τ = framePassage P t`. -/
theorem framePassage_eq_of_intertwine {P : F.Carrier L} {Q : F.Carrier Z} {ρ : Matrix Z L ℂ}
    (hρ : CodeFamily.Carrier.Hom P Q ρ) {ν : ℂ} (hν : ν ≠ 0) (hg : ρᴴ * ρ = ν • 1) {Pt : ℕ} (t : Fin Pt → Bool)
    (τ : Matrix (L × F.Tup t) (F.Tup t × L) ℂ)
    (h : (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * τ =
      F.framePassage Q t * ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ ρ)) :
    τ = F.framePassage P t := by
  have hc : (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * F.framePassage P t =
      F.framePassage Q t * ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ ρ) := by
    ext ⟨z, a⟩ ⟨c, l⟩
    have e := congrFun (congrFun (cableBlocks_hom hρ t a c) z) l
    simp only [Matrix.mul_apply] at e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, CodeFamily.framePassage, cablePass]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact e.symm
  have hcan : ∀ A : Matrix (L × F.Tup t) (F.Tup t × L) ℂ,
      A = ν⁻¹ • ((ρᴴ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * ((ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * A)) := by
    intro A
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, hg, Matrix.mul_one, smul_kronecker, Matrix.smul_mul,
      one_kronecker_one, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hν, one_smul]
  rw [hcan τ, hcan (F.framePassage P t), h, hc]

end Hom

section Bundle

open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped ComplexOrder

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
  {n : ℕ} (s : Fin (n + 2) → Bool) {pc : (shoreFamily M).Tup s → ℂ}

include xfer roots conj keep positive in
/-- **The realisation read out of the string of an object is a realisation of its lift** (Lemma 15.46): in particular
`ρ^* ρ = ν` with `ν > 0`. -/
theorem Corner.placeRealisation_of (hp : IsPlace M s pc)
    {X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hp (padded T))}
    (Y : Lifted X) :
    IsRealisation Y (wordLen X.word)
      (realOf (placeReadout M d s pc (Corner.bothSidesFP M xfer roots conj keep positive d s hp)) Y)
      (placeScale pair X.word) := by
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  have hex := Corner.bothSides_lifts_exist M xfer roots conj keep positive d hR hC hp
  obtain ⟨Yw⟩ := hex.2 X.word
  obtain ⟨il, hil⟩ := isLiftOf_incl_exists xfer conj keep hp Y Yw
  have hrd := Corner.bothSides_stringReadout M xfer roots conj keep positive d hp hex.2
  have hrng := Corner.bothSides_realisation_range M xfer roots conj keep positive d hp hR hC Y Yw il hp hrd hil
  exact hrng.2.1.1

variable (hpc : IsPlace M s pc)
  (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
  {L : Type} [Fintype L] [DecidableEq L]
  (i : Matrix (X.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L ℂ)
  (hi : iᴴ * i = 1)
  (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass []))

/-- The realisation of the lift on the range of `i`, read out of the string of the object. -/
abbrev liftReal : Matrix ((shoreFamily M).Tup s × strType q (realPow (wordLen X.word))) L ℂ :=
  realOf (placeReadout M d s pc (Corner.bothSidesFP M xfer roots conj keep positive d s hpc))
    (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii)

/-- The carrier of the codes on the lift on the range of `i` (`bundleCarrierOf`). -/
abbrev liftCarrier : (shoreFamily M).Carrier L :=
  bundleCarrierOf M xfer roots conj keep positive d s hpc X
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) i hi hii

include roots positive in
/-- **The realisation of the lift is a map of carriers** (proof of Lemma 15.57): from the carrier `P_X` of the codes on
the lift to the carrier `𝒪_𝒩 ⊗ Q_{T_X}` of the tuples and of the string of the object. -/
theorem liftReal_hom :
    CodeFamily.Carrier.Hom (liftCarrier M xfer roots conj keep positive d s hpc X i hi hii)
      ((tupCarrier (shoreFamily M) s).tensor ((shoreKindCharts M).strCarrier (realPow (wordLen X.word))))
      (liftReal M xfer roots conj keep positive d s hpc X i hi hii) := by
  refine carrierHom_of_one_intertwine _ fun b => ?_
  rw [← bundleCarrierOf_pass, ← longPhi_eq_framePassage]
  exact longTau_intertwines M xfer roots conj keep positive d s ![b] hpc X
    (longerHostHyps M xfer roots conj keep positive d s hpc X)
    (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii) i hi hii rfl

/-- **Lemma 15.57, the passage of every further list through the lift is the cable of the coarse passages**: for every
further list `ℛ` on the kinds `t`, the passage `τ_t` of Lemma 15.56 is `framePassage P_X t`, `P_X` the carrier of the
codes on the lift (whose code `b` passes by `τ_{![b]}`). -/
theorem longTau_eq_framePassage {Pt : ℕ} (t : Fin (Pt + 1) → Bool) :
    longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i =
      (shoreFamily M).framePassage (liftCarrier M xfer roots conj keep positive d s hpc X i hi hii) t := by
  obtain ⟨hν, hg, -⟩ := Corner.placeRealisation_of M xfer roots conj keep positive d s hpc
    (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii)
  refine framePassage_eq_of_intertwine (liftReal_hom M xfer roots conj keep positive d s hpc X i hi hii)
    (Complex.ofReal_ne_zero.mpr hν.ne') hg t _ ?_
  rw [← longPhi_eq_framePassage]
  exact longTau_intertwines M xfer roots conj keep positive d s t hpc X
    (longerHostHyps M xfer roots conj keep positive d s hpc X)
    (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii) i hi hii rfl

end Bundle

end SymPlGH.Paper.Section15Steps
