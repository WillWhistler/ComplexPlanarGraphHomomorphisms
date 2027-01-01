module

public import SymPlGH.Evaluation.Odd.Record.HeadPositionSupports
public import SymPlGH.Evaluation.Odd.Codes.PlaceImageFactors

/-!
# The support of a head piece is a `0/1` block mask from idempotent head columns and centrality (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

At the head slots the products `O_(p, p') = R(γ(p)) R(γ(p'))` of the multiplications by the points of the two old
codes are orthogonal idempotents summing to `1` (COPY in each slot and the literal crossing of the two old sorts);
they need not be central. The support of a head piece with joint weights `W` is `X = Σ_(p, p') O_(p, p') A_(p, p')`,
`A_(p, p')` the multiplication by the slot image of the head column `h ↦ W(p, p', h)`
(`openedSuppW₃_heads`, `carriedSuppW₃_heads`). If every `A_t` is idempotent and `X` commutes with every `O_t`, then
`X² = X` (`sum_mul_idem_of_heads`): `O_t X = O_t A_t`, so `O_t X² = X O_t X = X O_t A_t = O_t X A_t = O_t A_t`. The
support is the multiplication by one vector (`openedSuppW₃_eq_rightMulM`); when it commutes with every
multiplication of its side, that vector is central, so `X` is a `0/1` block sum
(`ResolvedChargedData.openedSuppW₃_blockMask_of_comm`, `ResolvedChargedData.carriedSuppW₃_blockMask_of_comm`);
an idempotent head column in the Frobenius product suffices for `A_t² = A_t` (`vecProd_slotImg_self`). No mask of the
individual heads or positions is needed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open SymPlGH.Even.Record

/-- **A sum of head projections times idempotents is idempotent when it commutes with the
heads**: for orthogonal idempotents `O_t` summing to `1`, idempotents `A_t`, and `X = Σ_t O_t A_t` commuting with
every `O_t`, `X X = X`. -/
theorem sum_mul_idem_of_heads {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (O A : ι → Matrix n n ℂ) (hO : ∀ t u, O t * O u = if t = u then O t else 0) (hOs : ∑ t, O t = 1)
    (hA : ∀ t, A t * A t = A t) (hc : ∀ t, O t * (∑ u, O u * A u) = (∑ u, O u * A u) * O t) :
    (∑ u, O u * A u) * (∑ u, O u * A u) = ∑ u, O u * A u := by
  set X := ∑ u, O u * A u with hX
  clear_value X
  have hOX : ∀ t, O t * X = O t * A t := fun t => by
    rw [hX, Finset.mul_sum]
    simp only [← Matrix.mul_assoc, hO, ite_mul, Matrix.zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have key : ∀ t, O t * (X * X) = O t * X := fun t => by
    calc O t * (X * X) = X * (O t * X) := by
          rw [← Matrix.mul_assoc]; exact (congrArg (· * X) (hc t)).trans (Matrix.mul_assoc _ _ _)
      _ = X * O t * A t := by rw [hOX t, Matrix.mul_assoc]
      _ = O t * X * A t := by rw [hc t]
      _ = O t * A t * A t := by rw [hOX t]
      _ = O t * X := by rw [Matrix.mul_assoc, hA t, hOX t]
  calc X * X = (∑ t, O t) * (X * X) := by rw [hOs, Matrix.one_mul]
    _ = ∑ t, O t * (X * X) := Finset.sum_mul _ _ _
    _ = ∑ t, O t * X := Finset.sum_congr rfl fun t _ => key t
    _ = (∑ t, O t) * X := (Finset.sum_mul _ _ _).symm
    _ = X := by rw [hOs, Matrix.one_mul]

section Heads

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {s₁ s₂ s₃ : σ}

/-- **The support of a head piece as a sum over the heads** (right multiplications):
`openedSuppW₃ W = Σ_(p, p') R(γ(p)) R(γ(p')) R(γ_(i₃)(W(p, p', ·)))`. -/
theorem openedSuppW₃_heads (W : (F.code s₁).H × (F.code s₂).H × (F.code s₃).H → ℂ)
    (i₁ : Fin (Fintype.card (C.X s₁))) (i₂ : Fin (Fintype.card (C.X s₂))) (i₃ : Fin (Fintype.card (C.X s₃))) :
    openedSuppW₃ R W i₁ i₂ i₃ = ∑ t : (F.code s₁).H × (F.code s₂).H,
      (rightMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ t.1) * rightMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ t.2)) *
        rightMulM R.toSlotFrame.mul (slotImg R s₃ i₃ (fun h => W (t.1, t.2, h))) := by
  unfold openedSuppW₃ slotImg
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
  rw [rightMulM_sum_smul_pos, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p₃ _ => by rw [Matrix.mul_smul]

/-- **The carried support of a head piece as a sum over the heads** (left multiplications). -/
theorem carriedSuppW₃_heads (W : (F.code s₁).H × (F.code s₂).H × (F.code s₃).H → ℂ)
    (i₁ : Fin (Fintype.card (C.X s₁))) (i₂ : Fin (Fintype.card (C.X s₂))) (i₃ : Fin (Fintype.card (C.X s₃))) :
    carriedSuppW₃ R W i₁ i₂ i₃ = ∑ t : (F.code s₁).H × (F.code s₂).H,
      (leftMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ t.1) * leftMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ t.2)) *
        leftMulM R.toSlotFrame.mul (slotImg R s₃ i₃ (fun h => W (t.1, t.2, h))) := by
  unfold carriedSuppW₃ slotImg
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
  rw [leftMulM_sum_smul_pos, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p₃ _ => by rw [Matrix.mul_smul]

/-- **The right multiplication by the slot image of an idempotent column is idempotent.** -/
theorem rightMulM_slotImg_idem (v : (F.code s₃).H → ℂ) (i₃ : Fin (Fintype.card (C.X s₃)))
    (hv : ∀ j, ∑ h, ∑ h₂, (F.code s₃).m j (h, h₂) * v h * v h₂ = v j) :
    rightMulM R.toSlotFrame.mul (slotImg R s₃ i₃ v) * rightMulM R.toSlotFrame.mul (slotImg R s₃ i₃ v) =
      rightMulM R.toSlotFrame.mul (slotImg R s₃ i₃ v) := by
  exact (SymPlGH.Evaluation.Odd.Structure.rightMulM_mul R.toSlotFrame.mul R.toSlotFrame.mul_assoc _ _).trans
    (congrArg (rightMulM R.toSlotFrame.mul) (vecProd_slotImg_self R s₃ i₃ v hv))

/-- **The left multiplication by the slot image of an idempotent column is idempotent.** -/
theorem leftMulM_slotImg_idem (v : (F.code s₃).H → ℂ) (i₃ : Fin (Fintype.card (C.X s₃)))
    (hv : ∀ j, ∑ h, ∑ h₂, (F.code s₃).m j (h, h₂) * v h * v h₂ = v j) :
    leftMulM R.toSlotFrame.mul (slotImg R s₃ i₃ v) * leftMulM R.toSlotFrame.mul (slotImg R s₃ i₃ v) =
      leftMulM R.toSlotFrame.mul (slotImg R s₃ i₃ v) := by
  rw [← leftMulM_vecProd_of R.toSlotFrame.mul_assoc]
  exact congrArg (leftMulM R.toSlotFrame.mul) (vecProd_slotImg_self R s₃ i₃ v hv)

/-- **A right multiplication commuting with every right multiplication is by a central vector.** -/
theorem central_of_rightMulM_comm (z : Fin k → ℂ)
    (h : ∀ w, rightMulM R.toSlotFrame.mul z * rightMulM R.toSlotFrame.mul w =
      rightMulM R.toSlotFrame.mul w * rightMulM R.toSlotFrame.mul z) :
    leftMulM R.toSlotFrame.mul z = rightMulM R.toSlotFrame.mul z := by
  have hu : ∀ v, rightMulM R.toSlotFrame.mul v *ᵥ R.toSlotFrame.unit = v := fun v => by
    rw [← vecProd_eq_rightMulM_mulVec]
    funext i
    have e : ∀ y, ∑ x, R.toSlotFrame.mul i (x, y) * R.toSlotFrame.unit x * v y =
        (if i = y then 1 else 0) * v y := fun y => by
      rw [← R.toSlotFrame.unit_mul i y, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp only [vecProd]
    rw [Finset.sum_comm]
    simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine leftMulM_eq_rightMulM_of_comm _ fun w => ?_
  have e := congrArg (· *ᵥ R.toSlotFrame.unit) (h w)
  simp only [SymPlGH.Evaluation.Odd.Structure.rightMulM_mul R.toSlotFrame.mul R.toSlotFrame.mul_assoc] at e
  rw [hu, hu] at e
  exact e.symm

/-- **A left multiplication commuting with every left multiplication is by a central vector.** -/
theorem central_of_leftMulM_comm (z : Fin k → ℂ)
    (h : ∀ w, leftMulM R.toSlotFrame.mul z * leftMulM R.toSlotFrame.mul w =
      leftMulM R.toSlotFrame.mul w * leftMulM R.toSlotFrame.mul z) :
    leftMulM R.toSlotFrame.mul z = rightMulM R.toSlotFrame.mul z := by
  have hu : ∀ v, leftMulM R.toSlotFrame.mul v *ᵥ R.toSlotFrame.unit = v := fun v => by
    rw [← vecProd_eq_leftMulM_mulVec]
    funext i
    have e : ∀ x, ∑ y, R.toSlotFrame.mul i (x, y) * v x * R.toSlotFrame.unit y =
        (if i = x then 1 else 0) * v x := fun x => by
      rw [← R.toSlotFrame.mul_unit i x, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by ring
    simp only [vecProd, e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine leftMulM_eq_rightMulM_of_comm _ fun w => ?_
  have e := congrArg (· *ᵥ R.toSlotFrame.unit) (h w)
  simp only [← leftMulM_vecProd_of R.toSlotFrame.mul_assoc] at e
  rw [hu, hu] at e
  exact e

/-- **The support as a right multiplication**: `openedSuppW₃ W = R(Σ W(p) γ(p₃)γ(p₂)γ(p₁))`. -/
theorem openedSuppW₃_eq_rightMulM (W : (F.code s₁).H × (F.code s₂).H × (F.code s₃).H → ℂ)
    (i₁ : Fin (Fintype.card (C.X s₁))) (i₂ : Fin (Fintype.card (C.X s₂))) (i₃ : Fin (Fintype.card (C.X s₃))) :
    openedSuppW₃ R W i₁ i₂ i₃ = rightMulM R.toSlotFrame.mul (∑ x : (F.code s₁).H × (F.code s₂).H × (F.code s₃).H,
      W x • vecProd R.toSlotFrame.mul (R.copyImage s₃ i₃ x.2.2)
        (vecProd R.toSlotFrame.mul (R.copyImage s₂ i₂ x.2.1) (R.copyImage s₁ i₁ x.1))) := by
  rw [rightMulM_sum_smul_pos]
  unfold openedSuppW₃
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun p₃ _ => ?_
  rw [SymPlGH.Evaluation.Odd.Structure.rightMulM_mul R.toSlotFrame.mul R.toSlotFrame.mul_assoc,
    SymPlGH.Evaluation.Odd.Structure.rightMulM_mul R.toSlotFrame.mul R.toSlotFrame.mul_assoc]
  rfl

/-- **The carried support as a left multiplication**: `carriedSuppW₃ W = L(Σ W(p) γ(p₁)γ(p₂)γ(p₃))`. -/
theorem carriedSuppW₃_eq_leftMulM (W : (F.code s₁).H × (F.code s₂).H × (F.code s₃).H → ℂ)
    (i₁ : Fin (Fintype.card (C.X s₁))) (i₂ : Fin (Fintype.card (C.X s₂))) (i₃ : Fin (Fintype.card (C.X s₃))) :
    carriedSuppW₃ R W i₁ i₂ i₃ = leftMulM R.toSlotFrame.mul (∑ x : (F.code s₁).H × (F.code s₂).H × (F.code s₃).H,
      W x • vecProd R.toSlotFrame.mul
        (vecProd R.toSlotFrame.mul (R.copyImage s₁ i₁ x.1) (R.copyImage s₂ i₂ x.2.1)) (R.copyImage s₃ i₃ x.2.2)) := by
  rw [leftMulM_sum_smul_pos]
  unfold carriedSuppW₃
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun p₃ _ => ?_
  rw [leftMulM_vecProd_of R.toSlotFrame.mul_assoc, leftMulM_vecProd_of R.toSlotFrame.mul_assoc]

/-- The right multiplication by `v` sends the unit to `v`. -/
theorem rightMulM_mulVec_unit (v : Fin k → ℂ) : rightMulM R.toSlotFrame.mul v *ᵥ R.toSlotFrame.unit = v := by
  rw [← vecProd_eq_rightMulM_mulVec]
  funext i
  have e : ∀ y, ∑ x, R.toSlotFrame.mul i (x, y) * R.toSlotFrame.unit x * v y =
      (if i = y then 1 else 0) * v y := fun y => by
    rw [← R.toSlotFrame.unit_mul i y, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [vecProd]
  rw [Finset.sum_comm]
  simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **The point images of a COPY code at a place multiply as orthogonal idempotents** (in the frame product). -/
theorem vecProd_copyImage_same {s : σ} (hs : (F.code s).IsCopy) (i : Fin (Fintype.card (C.X s)))
    (h h' : (F.code s).H) :
    vecProd R.toSlotFrame.mul (R.copyImage s i h) (R.copyImage s i h') =
      if h = h' then R.copyImage s i h else 0 := by
  have e := congrArg (· *ᵥ R.toSlotFrame.unit) (R.rightMulM_copyImage_mul_same hs i h' h)
  simp only [SymPlGH.Evaluation.Odd.Structure.rightMulM_mul R.toSlotFrame.mul R.toSlotFrame.mul_assoc] at e
  rw [rightMulM_mulVec_unit] at e
  refine e.trans ?_
  by_cases hh : h = h'
  · subst hh
    simp only [↓reduceIte]
    exact rightMulM_mulVec_unit R _
  · simp only [hh, Ne.symm hh, ↓reduceIte, Matrix.zero_mulVec]

/-- **The left multiplications by the point images of a COPY code at a place are orthogonal idempotents.** -/
theorem leftMulM_copyImage_mul_same {s : σ} (hs : (F.code s).IsCopy) (i : Fin (Fintype.card (C.X s)))
    (h h' : (F.code s).H) :
    leftMulM R.toSlotFrame.mul (R.copyImage s i h) * leftMulM R.toSlotFrame.mul (R.copyImage s i h') =
      if h = h' then leftMulM R.toSlotFrame.mul (R.copyImage s i h) else 0 := by
  rw [← leftMulM_vecProd_of R.toSlotFrame.mul_assoc, vecProd_copyImage_same R hs i h h']
  by_cases hh : h = h'
  · simp only [hh, ↓reduceIte]
  · simp only [hh, ↓reduceIte]
    ext a b
    simp [leftMulM]

/-- **Products of commuting orthogonal idempotent families are orthogonal idempotents.** -/
theorem headProj_orth_of_comm {ι₁ ι₂ n : Type} [DecidableEq ι₁] [DecidableEq ι₂] [Fintype n] [DecidableEq n]
    (A : ι₁ → Matrix n n ℂ) (B : ι₂ → Matrix n n ℂ) (hA : ∀ a a', A a * A a' = if a = a' then A a else 0)
    (hB : ∀ b b', B b * B b' = if b = b' then B b else 0) (hx : ∀ a b, B b * A a = A a * B b)
    (t u : ι₁ × ι₂) : (A t.1 * B t.2) * (A u.1 * B u.2) = if t = u then A t.1 * B t.2 else 0 := by
  have e : (A t.1 * B t.2) * (A u.1 * B u.2) = (A t.1 * A u.1) * (B t.2 * B u.2) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B t.2), hx, Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [e, hA, hB]
  obtain ⟨t₁, t₂⟩ := t
  obtain ⟨u₁, u₂⟩ := u
  by_cases h1 : t₁ = u₁ <;> by_cases h2 : t₂ = u₂ <;> simp [h1, h2]

/-- **The head projections at the head slots on the right are orthogonal idempotents** (COPY in each slot and the
literal crossing of the two old sorts). -/
theorem headProjR_orth {s₁ s₂ : σ} (hs₁ : (F.code s₁).IsCopy) (hs₂ : (F.code s₂).IsCopy)
    (i₁ : Fin (Fintype.card (C.X s₁))) (i₂ : Fin (Fintype.card (C.X s₂)))
    (hx : ∀ p q, rightMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ q) * rightMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ p) =
      rightMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ p) * rightMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ q))
    (t u : (F.code s₁).H × (F.code s₂).H) :
    (rightMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ t.1) * rightMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ t.2)) *
        (rightMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ u.1) * rightMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ u.2)) =
      if t = u then
        rightMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ t.1) * rightMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ t.2)
      else 0 :=
  headProj_orth_of_comm _ _ (R.rightMulM_copyImage_mul_same hs₁ i₁) (R.rightMulM_copyImage_mul_same hs₂ i₂) hx t u

/-- **The head projections at the head slots on the left are orthogonal idempotents.** -/
theorem headProjL_orth {s₁ s₂ : σ} (hs₁ : (F.code s₁).IsCopy) (hs₂ : (F.code s₂).IsCopy)
    (i₁ : Fin (Fintype.card (C.X s₁))) (i₂ : Fin (Fintype.card (C.X s₂)))
    (hx : ∀ p q, leftMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ q) * leftMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ p) =
      leftMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ p) * leftMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ q))
    (t u : (F.code s₁).H × (F.code s₂).H) :
    (leftMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ t.1) * leftMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ t.2)) *
        (leftMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ u.1) * leftMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ u.2)) =
      if t = u then
        leftMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ t.1) * leftMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ t.2)
      else 0 :=
  headProj_orth_of_comm _ _ (leftMulM_copyImage_mul_same R hs₁ i₁) (leftMulM_copyImage_mul_same R hs₂ i₂) hx t u

/-- **The point images of a COPY code at a place sum to `1`** (right multiplications). -/
theorem sum_rightMulM_copyImage_copy {s : σ} (hs : (F.code s).IsCopy) (i : Fin (Fintype.card (C.X s))) :
    ∑ h, rightMulM R.toSlotFrame.mul (R.copyImage s i h) = 1 := by
  have e := sum_unit_smul_rightMulM_copyImage R s i
  rw [hs.2.2] at e
  simpa [SymPlGH.Record.Direct.unitColumn] using e

/-- **The point images of a COPY code at a place sum to `1`** (left multiplications). -/
theorem sum_leftMulM_copyImage_copy {s : σ} (hs : (F.code s).IsCopy) (i : Fin (Fintype.card (C.X s))) :
    ∑ h, leftMulM R.toSlotFrame.mul (R.copyImage s i h) = 1 := by
  have e := sum_unit_smul_leftMulM_copyImage R s i
  rw [hs.2.2] at e
  simpa [SymPlGH.Record.Direct.unitColumn] using e

/-- **The head projections sum to `1`** (right multiplications, COPY in each slot). -/
theorem headProjR_sum {s₁ s₂ : σ} (hs₁ : (F.code s₁).IsCopy) (hs₂ : (F.code s₂).IsCopy)
    (i₁ : Fin (Fintype.card (C.X s₁))) (i₂ : Fin (Fintype.card (C.X s₂))) :
    ∑ t : (F.code s₁).H × (F.code s₂).H,
      rightMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ t.1) * rightMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ t.2) =
        1 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_rightMulM_copyImage_copy R hs₁,
    sum_rightMulM_copyImage_copy R hs₂, Matrix.one_mul]

/-- **The head projections sum to `1`** (left multiplications, COPY in each slot). -/
theorem headProjL_sum {s₁ s₂ : σ} (hs₁ : (F.code s₁).IsCopy) (hs₂ : (F.code s₂).IsCopy)
    (i₁ : Fin (Fintype.card (C.X s₁))) (i₂ : Fin (Fintype.card (C.X s₂))) :
    ∑ t : (F.code s₁).H × (F.code s₂).H,
      leftMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ t.1) * leftMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ t.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_leftMulM_copyImage_copy R hs₁, sum_leftMulM_copyImage_copy R hs₂,
    Matrix.one_mul]

end Heads

section Mask

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  {R : C.FrameResolution k} {Lt : ResolvedLetters R.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (C.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame Lt letterSort lrd)

namespace ResolvedChargedData

/-- **An idempotent block sum is a `0/1` block mask.** -/
theorem blockSum_mem01_of_idem (c : Fin X.refUnits.blocks → ℂ)
    (h : (∑ α, c α • X.blockE α) * (∑ α, c α • X.blockE α) = ∑ α, c α • X.blockE α) (α : Fin X.refUnits.blocks) :
    c α = 0 ∨ c α = 1 := by
  have e := congrArg (· * X.blockE α) h
  simp only [Matrix.mul_assoc, X.blockSum_mul_blockE, Matrix.mul_smul] at e
  rw [smul_smul, ← sub_eq_zero, ← sub_smul] at e
  rcases smul_eq_zero.1 e with h1 | h1
  · have h2 : c α * (c α - 1) = 0 := by rw [mul_sub, mul_one]; exact h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (sub_eq_zero.1 h3)
  · exact absurd h1 (X.blockE_ne_zero α)

variable {s₁ s₂ s₃ : σ}

/-- **The support of a head piece is a `0/1` block mask** (Lemma 15.17): when the products of the
point multiplications of the two old codes at the head slots are orthogonal idempotents summing to `1`, every head
column `W(p, p', ·)` is idempotent in the Frobenius product, and the support commutes with every right multiplication
(`openedSuppW₃_comm_rightMulM`). -/
theorem openedSuppW₃_blockMask_of_comm (W : (F.code s₁).H × (F.code s₂).H × (F.code s₃).H → ℂ)
    (i₁ : Fin (Fintype.card (C.X s₁))) (i₂ : Fin (Fintype.card (C.X s₂))) (i₃ : Fin (Fintype.card (C.X s₃)))
    (hO : ∀ t u : (F.code s₁).H × (F.code s₂).H,
      (rightMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ t.1) * rightMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ t.2)) *
        (rightMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ u.1) * rightMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ u.2)) =
      if t = u then
        rightMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ t.1) * rightMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ t.2)
      else 0)
    (hOs : ∑ t : (F.code s₁).H × (F.code s₂).H,
      rightMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ t.1) * rightMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ t.2) = 1)
    (hW : ∀ p₁ p₂ j, ∑ h, ∑ h₂, (F.code s₃).m j (h, h₂) * W (p₁, p₂, h) * W (p₁, p₂, h₂) = W (p₁, p₂, j))
    (hcomm : ∀ w : Fin k → ℂ, openedSuppW₃ R W i₁ i₂ i₃ * rightMulM R.toSlotFrame.mul w =
      rightMulM R.toSlotFrame.mul w * openedSuppW₃ R W i₁ i₂ i₃) :
    ∃ c : Fin X.refUnits.blocks → ℂ, (∀ α, c α = 0 ∨ c α = 1) ∧ openedSuppW₃ R W i₁ i₂ i₃ = ∑ α, c α • X.blockE α := by
  have hXz := openedSuppW₃_eq_rightMulM R W i₁ i₂ i₃
  have hz := central_of_rightMulM_comm R _ fun w => by rw [← hXz]; exact hcomm w
  obtain ⟨c, hc⟩ := X.rightMulM_eq_blockSum_of_central _ hz
  have hidem : openedSuppW₃ R W i₁ i₂ i₃ * openedSuppW₃ R W i₁ i₂ i₃ = openedSuppW₃ R W i₁ i₂ i₃ := by
    rw [openedSuppW₃_heads R W i₁ i₂ i₃]
    refine sum_mul_idem_of_heads _ _ hO hOs (fun t => rightMulM_slotImg_idem R _ i₃ (hW t.1 t.2)) (fun t => ?_)
    rw [← openedSuppW₃_heads R W i₁ i₂ i₃, Matrix.mul_assoc, ← hcomm (R.copyImage s₂ i₂ t.2), ← Matrix.mul_assoc,
      ← hcomm (R.copyImage s₁ i₁ t.1), Matrix.mul_assoc]
  have hc' : openedSuppW₃ R W i₁ i₂ i₃ = ∑ α, c α • X.blockE α := hXz.trans hc
  refine ⟨c, X.blockSum_mem01_of_idem c ?_, hc'⟩
  rw [← hc']
  exact hidem

/-- **The carried support of a head piece is a `0/1` block mask**: as
`openedSuppW₃_blockMask_of_comm` with the left multiplications and the commutation with every left multiplication
(`carriedSuppW₃_comm_leftMulM`). -/
theorem carriedSuppW₃_blockMask_of_comm (W : (F.code s₁).H × (F.code s₂).H × (F.code s₃).H → ℂ)
    (i₁ : Fin (Fintype.card (C.X s₁))) (i₂ : Fin (Fintype.card (C.X s₂))) (i₃ : Fin (Fintype.card (C.X s₃)))
    (hO : ∀ t u : (F.code s₁).H × (F.code s₂).H,
      (leftMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ t.1) * leftMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ t.2)) *
        (leftMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ u.1) * leftMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ u.2)) =
      if t = u then
        leftMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ t.1) * leftMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ t.2)
      else 0)
    (hOs : ∑ t : (F.code s₁).H × (F.code s₂).H,
      leftMulM R.toSlotFrame.mul (R.copyImage s₁ i₁ t.1) * leftMulM R.toSlotFrame.mul (R.copyImage s₂ i₂ t.2) = 1)
    (hW : ∀ p₁ p₂ j, ∑ h, ∑ h₂, (F.code s₃).m j (h, h₂) * W (p₁, p₂, h) * W (p₁, p₂, h₂) = W (p₁, p₂, j))
    (hcomm : ∀ w : Fin k → ℂ, carriedSuppW₃ R W i₁ i₂ i₃ * leftMulM R.toSlotFrame.mul w =
      leftMulM R.toSlotFrame.mul w * carriedSuppW₃ R W i₁ i₂ i₃) :
    ∃ c : Fin X.refUnits.blocks → ℂ, (∀ α, c α = 0 ∨ c α = 1) ∧
      carriedSuppW₃ R W i₁ i₂ i₃ = ∑ α, c α • X.blockE α := by
  have hXz := carriedSuppW₃_eq_leftMulM R W i₁ i₂ i₃
  have hz := central_of_leftMulM_comm R _ fun w => by rw [← hXz]; exact hcomm w
  obtain ⟨c, hc⟩ := X.rightMulM_eq_blockSum_of_central _ hz
  have hidem : carriedSuppW₃ R W i₁ i₂ i₃ * carriedSuppW₃ R W i₁ i₂ i₃ = carriedSuppW₃ R W i₁ i₂ i₃ := by
    rw [carriedSuppW₃_heads R W i₁ i₂ i₃]
    refine sum_mul_idem_of_heads _ _ hO hOs (fun t => leftMulM_slotImg_idem R _ i₃ (hW t.1 t.2)) (fun t => ?_)
    rw [← carriedSuppW₃_heads R W i₁ i₂ i₃, Matrix.mul_assoc, ← hcomm (R.copyImage s₂ i₂ t.2), ← Matrix.mul_assoc,
      ← hcomm (R.copyImage s₁ i₁ t.1), Matrix.mul_assoc]
  have hc' : carriedSuppW₃ R W i₁ i₂ i₃ = ∑ α, c α • X.blockE α := (hXz.trans hz).trans hc
  refine ⟨c, X.blockSum_mem01_of_idem c ?_, hc'⟩
  rw [← hc']
  exact hidem

end ResolvedChargedData

end Mask

end SymPlGH.Evaluation.Odd.Record
