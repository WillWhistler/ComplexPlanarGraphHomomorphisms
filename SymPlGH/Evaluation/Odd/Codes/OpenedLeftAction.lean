module

public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces

/-!
# The left action of a code through the coordinates of its opened word (Lemmas 15.17 and 13.19)

Lemma 15.17 (the centre point acts on the pair word by the host product, `λ_C(p_h)`),
Lemmas 15.17 and 13.19.

For a code on an isometry `emb` into coordinates `X` and actions `Act_w` of the coordinates on a strand `Y`, the slice
at a vector `h` of the code is `A_h = Σ_w emb_(w h) Act_w`, beside the identity on a second factor
(`openedLeftAction`, `placeSlice_openedLeftAction`). It is an action by places when `A` is multiplicative, unital and
carries the adjoint to the star of the code (`openedLeftAction_placeAction`). Multiplicativity and the unit come from
the coordinates: when the coordinates act through the range of the code, multiplicatively for a product `μ` of the
coordinates with `embᴴ μ (emb ⊗ emb) = m` and unitally for a unit `u` with `embᴴ u = η`
(`openedVec_mul`, `openedVec_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker

variable {K : FrobCode} {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z]

/-- **The action of a vector of the code through the coordinates**: `A_h = Σ_w emb_(w h) Act_w`. -/
def openedVec (emb : Matrix X K.H ℂ) (Act : X → Matrix Y Y ℂ) (h : K.H) : Matrix Y Y ℂ :=
  ∑ w, emb w h • Act w

/-- **The left action of a code through the coordinates of its opened word, beside a second factor**: the slice at
`h` is `A_h ⊗ 1`. -/
def openedLeftAction (emb : Matrix X K.H ℂ) (Act : X → Matrix Y Y ℂ) (Z : Type) [Fintype Z] [DecidableEq Z] :
    Matrix (Y × Z) (K.H × (Y × Z)) ℂ :=
  fun y hy => (openedVec emb Act hy.1 ⊗ₖ (1 : Matrix Z Z ℂ)) y hy.2

/-- The placed slice of the opened left action at `h` is the opened vector at `h` tensored with the
    identity. -/
theorem placeSlice_openedLeftAction (emb : Matrix X K.H ℂ) (Act : X → Matrix Y Y ℂ) (h : K.H) :
    placeSlice (openedLeftAction emb Act Z) h = openedVec emb Act h ⊗ₖ (1 : Matrix Z Z ℂ) := by
  ext a b
  rfl

/-- **The left action through the coordinates is an action by places** when the actions of the vectors are
multiplicative, unital and carry the adjoint to the star of the code. -/
theorem openedLeftAction_placeAction {emb : Matrix X K.H ℂ} {Act : X → Matrix Y Y ℂ}
    (hmul : ∀ h h', openedVec emb Act h * openedVec emb Act h' = ∑ g, K.m g (h, h') • openedVec emb Act g)
    (hunit : ∑ h, K.η h () • openedVec emb Act h = 1)
    (hdag : ∀ h, (openedVec emb Act h)ᴴ = ∑ c, K.cup h c • openedVec emb Act c) :
    K.PlaceAction (openedLeftAction emb Act Z) := by
  refine ⟨fun h h' => ?_, ?_, fun h => ?_⟩
  · simp only [placeSlice_openedLeftAction]
    rw [← mul_kronecker_mul, Matrix.one_mul, hmul, sum_kronecker_place]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [smul_kronecker]
  · simp only [placeSlice_openedLeftAction, ← smul_kronecker]
    rw [← sum_kronecker_place, hunit, Matrix.one_kronecker_one]
  · simp only [placeSlice_openedLeftAction]
    rw [conjTranspose_kronecker, conjTranspose_one, hdag, sum_kronecker_place]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_kronecker]

/-- The combination `Σ_w c_w Act_w` of the actions of the coordinates. -/
def combAct (Act : X → Matrix Y Y ℂ) (c : X → ℂ) : Matrix Y Y ℂ := ∑ w, c w • Act w

/-- Coordinates acting through the range of the code: the combination of a column cut by the range is the
combination of the column. -/
theorem combAct_range {emb : Matrix X K.H ℂ} {Act : X → Matrix Y Y ℂ}
    (hrange : ∀ v, ∑ w, (emb * embᴴ) w v • Act w = Act v) {I : Type} [Fintype I] (M : Matrix X I ℂ) (i : I) :
    combAct Act (fun v => (emb * embᴴ * M) v i) = combAct Act (fun v => M v i) := by
  unfold combAct
  simp only [Matrix.mul_apply (M := emb * embᴴ), Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← hrange w, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [smul_smul, mul_comm]

/-- **The actions of the vectors are multiplicative** when the coordinates act through the range of the code and
multiplicatively for a product `μ` of the coordinates restricting to the product of the code. -/
theorem openedVec_mul {emb : Matrix X K.H ℂ} {Act : X → Matrix Y Y ℂ} {μ : Matrix X (X × X) ℂ}
    (hrange : ∀ v, ∑ w, (emb * embᴴ) w v • Act w = Act v)
    (hact : ∀ w w', Act w * Act w' = ∑ v, μ v (w, w') • Act v)
    (hm : embᴴ * μ * (emb ⊗ₖ emb) = K.m) (h h' : K.H) :
    openedVec emb Act h * openedVec emb Act h' = ∑ g, K.m g (h, h') • openedVec emb Act g := by
  have lhs : openedVec emb Act h * openedVec emb Act h' = combAct Act (fun v => (μ * (emb ⊗ₖ emb)) v (h, h')) := by
    unfold openedVec combAct
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hact, Finset.smul_sum, smul_smul,
      Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Finset.sum_smul]
    symm
    rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    ring
  have rhs : ∑ g, K.m g (h, h') • openedVec emb Act g =
      combAct Act (fun v => (emb * embᴴ * (μ * (emb ⊗ₖ emb))) v (h, h')) := by
    rw [← hm]
    unfold openedVec combAct
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_smul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    simp only [Matrix.mul_assoc, Matrix.mul_apply (M := emb)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mul_comm]
  rw [lhs, rhs, combAct_range hrange]

/-- **The actions of the vectors are unital** when the coordinates act through the range of the code and unitally for
a unit `u` of the coordinates restricting to the unit of the code. -/
theorem openedVec_unit {emb : Matrix X K.H ℂ} {Act : X → Matrix Y Y ℂ} {u : Matrix X Unit ℂ}
    (hrange : ∀ v, ∑ w, (emb * embᴴ) w v • Act w = Act v) (hact : ∑ w, u w () • Act w = 1)
    (hu : embᴴ * u = K.η) :
    ∑ h, K.η h () • openedVec emb Act h = 1 := by
  have e : ∑ h, K.η h () • openedVec emb Act h = combAct Act (fun v => (emb * embᴴ * u) v ()) := by
    rw [← hu]
    unfold openedVec combAct
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_smul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    simp only [Matrix.mul_assoc, Matrix.mul_apply (M := emb)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mul_comm]
  rw [e, combAct_range hrange]
  exact hact

/-- **The actions of the vectors carry the adjoint to the star of the code** when the coordinates act through the
range of the code and their adjoints are the combinations `Act_wᴴ = Σ_v S_(v w) Act_v` of a star `S` of the
coordinates restricting to the cup of the code, `(embᴴ S emb̄)_(c h) = cup(h, c)`. -/
theorem openedVec_dagger {emb : Matrix X K.H ℂ} {Act : X → Matrix Y Y ℂ} {S : Matrix X X ℂ}
    (hrange : ∀ v, ∑ w, (emb * embᴴ) w v • Act w = Act v) (hstar : ∀ w, (Act w)ᴴ = ∑ v, S v w • Act v)
    (hS : ∀ c h, (embᴴ * S * emb.map (starRingEnd ℂ)) c h = K.cup h c) (h : K.H) :
    (openedVec emb Act h)ᴴ = ∑ c, K.cup h c • openedVec emb Act c := by
  have lhs : (openedVec emb Act h)ᴴ = combAct Act (fun v => (S * emb.map (starRingEnd ℂ)) v h) := by
    unfold openedVec combAct
    simp only [conjTranspose_sum, conjTranspose_smul, hstar, Finset.smul_sum, smul_smul, Matrix.mul_apply,
      Finset.sum_smul, Matrix.map_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    rw [mul_comm]
    rfl
  have rhs : ∑ c, K.cup h c • openedVec emb Act c =
      combAct Act (fun v => (emb * embᴴ * (S * emb.map (starRingEnd ℂ))) v h) := by
    simp only [← hS]
    unfold openedVec combAct
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_smul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    simp only [Matrix.mul_assoc, Matrix.mul_apply (M := emb)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mul_comm]
  rw [lhs, rhs, combAct_range hrange]

end SymPlGH.Evaluation.Odd.Codes
