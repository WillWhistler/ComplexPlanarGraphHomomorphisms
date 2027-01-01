module

public import SymPlGH.Evaluation.Odd.Record.TensorRow
public import SymPlGH.Evaluation.Odd.Record.MoritaAppend
public import SymPlGH.Evaluation.Odd.Record.Consistency

/-!
# The tensor rule on word lines, with the twist of the input

Lemmas 13.25 and 13.27 (the tensor rule; the slot permutations act on the reference factor and
the cables intertwine them), Section 14 (a tensor `f ⊗ f'`
reads the second child at `c` and the first at `w(c)`, the input word of `f` being read at the
positions moved by the list of the second branch).

* The relative tensor product is balanced: `(v · z) ⊗ w = v ⊗ (z w)` (`relTensorP_balanced`), and
  bilinear.
* Two word lines multiply through it as matrix units: `v_(j',k') ⊗ w_(j₂,k₂)` vanishes off the
  common block and off `k' = j₂`, and otherwise moves the common index (`relTensorP_lines`,
  `relTensorP_lines_off`).
* Through a passage intertwining the slot permutations, the action of `α_h` carried through the
  passage is `α_h ⊗ I` (`carried_slot`), and `α_h ⊗ I` passes into both factors of a relative
  tensor product (`slot_relTensorP`).
* Hence the value at the unit of a tensor node, applied after `α_h ⊗ I`, sends a relative tensor
  product of two lines to the relative tensor product of the first child after `α_(h') α_h` and the
  second after `α_h` (`tensorConj_slot`); in expansions in word lines the coefficient of the tensor
  node is the contraction of the right index of the first child with the left index of the second
  (`relTensorP_expansions`, for any two families of lines multiplying as matrix units;
  `tensorConj_slot_lines`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

section Generic

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- The relative tensor product commutes with finite sums on the left. -/
theorem relTensorP_sum_left (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) {ι : Type} (s : Finset ι)
    (f : ι → Λ × Y → 𝕜) (w : Λ × W → 𝕜) :
    relTensorP A P (∑ i ∈ s, f i) w = ∑ i ∈ s, relTensorP A P (f i) w := by
  funext q
  simp only [relTensorP, Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

omit [Fintype W] [DecidableEq W] in
/-- The relative tensor product commutes with finite sums on the right. -/
theorem relTensorP_sum_right (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) {ι : Type} (s : Finset ι)
    (v : Λ × Y → 𝕜) (f : ι → Λ × W → 𝕜) :
    relTensorP A P v (∑ i ∈ s, f i) = ∑ i ∈ s, relTensorP A P v (f i) := by
  funext q
  simp only [relTensorP, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype W] [DecidableEq W] in
/-- The relative tensor product is linear on the left under scalars. -/
theorem relTensorP_smul_left (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (g : 𝕜) (v : Λ × Y → 𝕜)
    (w : Λ × W → 𝕜) : relTensorP A P (g • v) w = g • relTensorP A P v w := by
  funext q
  simp only [relTensorP, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype W] [DecidableEq W] in
/-- The relative tensor product is linear on the right under scalars. -/
theorem relTensorP_smul_right (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (g : 𝕜) (v : Λ × Y → 𝕜)
    (w : Λ × W → 𝕜) : relTensorP A P v (g • w) = g • relTensorP A P v w := by
  funext q
  simp only [relTensorP, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype W] [DecidableEq W] in
/-- The relative tensor product with zero on the right is zero. -/
theorem relTensorP_zero_right (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (v : Λ × Y → 𝕜) :
    relTensorP A P v (0 : Λ × W → 𝕜) = 0 := by
  funext q
  simp [relTensorP]

/-- **The relative tensor product is balanced** (Section 13): `(v · z) ⊗ w = v ⊗ (z w)`. -/
theorem relTensorP_balanced (A : RegAlgebra Λ 𝕜) (hA : A.Assoc) (P : RefPassage Λ Y 𝕜) (z : Λ → 𝕜)
    (v : Λ × Y → 𝕜) (w : Λ × W → 𝕜) :
    relTensorP A P (passRightAct A P z *ᵥ v) w =
      relTensorP A P v ((leftMulR A z ⊗ₖ (1 : Matrix W W 𝕜)) *ᵥ w) := by
  have key : ∀ r s' b q, ∑ s, A.mul s (s',b) * A.mul r (s,q) = ∑ t, A.mul r (s',t) * A.mul t (b,q) := by
    intro r s' b q
    rw [← hA r s' b q]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have inner : ∀ (s' r : Λ) (x : W), ∑ s, rightMulR A z s s' *
      ((leftMulR A (Pi.single s 1) ⊗ₖ (1 : Matrix W W 𝕜)) *ᵥ w) (r,x) =
      ((leftMulR A (Pi.single s' 1) ⊗ₖ (1 : Matrix W W 𝕜)) *ᵥ
        ((leftMulR A z ⊗ₖ (1 : Matrix W W 𝕜)) *ᵥ w)) (r,x) := by
    intro s' r x
    simp only [kron_one_right_mulVec, leftMulR_single_apply]
    simp only [rightMulR, leftMulR, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    have lhs : ∑ s, ∑ q, ∑ b, A.mul s (s',b) * z b * (A.mul r (s,q) * w (q,x)) =
        ∑ q, ∑ b, (∑ s, A.mul s (s',b) * A.mul r (s,q)) * (z b * w (q,x)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have rhs : ∑ c, ∑ q, ∑ a, A.mul r (s',c) * (A.mul c (a,q) * z a * w (q,x)) =
        ∑ q, ∑ b, (∑ t, A.mul r (s',t) * A.mul t (b,q)) * (z b * w (q,x)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [lhs, rhs]
    simp only [key]
  rw [relTensorP_eq, relTensorP_eq]
  congr 1
  funext q
  have hc : P.c *ᵥ (passRightAct A P z *ᵥ v) = ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A z) *ᵥ (P.c *ᵥ v) := by
    rw [passRightAct, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, P.c_cinv,
      Matrix.one_mul, ← Matrix.mulVec_mulVec]
  unfold relSplit
  rw [hc]
  simp only [kron_one_left_mulVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [← inner s' q.2.1 q.2.2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Right multiplication by `α` applied to a basis column is the combination of right
multiplications by basis vectors. -/
theorem rightMulR_mulVec_single (A : RegAlgebra Λ 𝕜) (α : Matrix Λ Λ 𝕜) (t : Λ) :
    rightMulR A (α *ᵥ Pi.single t 1) = ∑ s, α s t • rightMulR A (Pi.single s 1) := by
  ext i b
  simp only [rightMulR, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The right action is linear in the element of the reference. -/
theorem passRightAct_mulVec_single (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (α : Matrix Λ Λ 𝕜)
    (t : Λ) : passRightAct A P (α *ᵥ Pi.single t 1) = ∑ s, α s t • passRightAct A P (Pi.single s 1) := by
  simp only [passRightAct, rightMulR_mulVec_single, kronecker_sum', Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]

end Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
variable {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

/-- **A matrix passing a passage moves the inverse passage**: from `c_2 (φ ⊗ I) = (I ⊗ φ) c_1`,
`(φ ⊗ I) c_1^{-1} = c_2^{-1} (I ⊗ φ)`. -/
theorem twist_cinv {P₁ P₂ : RefPassage R.Reg Y L.K} {φ : Matrix R.Reg R.Reg L.K}
    (hP : P₂.c * (φ ⊗ₖ (1 : Matrix Y Y L.K)) = ((1 : Matrix Y Y L.K) ⊗ₖ φ) * P₁.c) :
    (φ ⊗ₖ (1 : Matrix Y Y L.K)) * P₁.cinv = P₂.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ φ) := by
  calc (φ ⊗ₖ (1 : Matrix Y Y L.K)) * P₁.cinv
        = P₂.cinv * (P₂.c * (φ ⊗ₖ (1 : Matrix Y Y L.K))) * P₁.cinv := by
          rw [← Matrix.mul_assoc P₂.cinv, P₂.cinv_c, Matrix.one_mul]
    _ = P₂.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ φ) := by
          rw [hP, Matrix.mul_assoc, Matrix.mul_assoc, P₁.c_cinv, Matrix.mul_one]

/-- **A multiplicative matrix passing a passage intertwines the right actions** (the right action at one lift and at
the other, Lemma 13.19 in the labelled frame). -/
theorem twist_passRightAct {P₁ P₂ : RefPassage R.Reg Y L.K} {φ : Matrix R.Reg R.Reg L.K}
    (hP : P₂.c * (φ ⊗ₖ (1 : Matrix Y Y L.K)) = ((1 : Matrix Y Y L.K) ⊗ₖ φ) * P₁.c)
    (hφ : φ * R.mul = R.mul * (φ ⊗ₖ φ)) (z : R.Reg → L.K) :
    (φ ⊗ₖ (1 : Matrix Y Y L.K)) * passRightAct (R.regAlgebra laws) P₁ z =
      passRightAct (R.regAlgebra laws) P₂ (φ *ᵥ z) * (φ ⊗ₖ (1 : Matrix Y Y L.K)) := by
  unfold passRightAct
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, twist_cinv hP, Matrix.mul_assoc P₂.cinv, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, R.rightMul_of_mul_eq laws hφ, Matrix.mul_assoc, Matrix.mul_assoc, hP,
    Matrix.mul_assoc P₂.cinv ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) (φ *ᵥ z)),
    ← Matrix.mul_assoc ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) (φ *ᵥ z)),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- `α_h` intertwines the right actions through a slot-natural passage. -/
theorem slot_passRightAct {P : RefPassage R.Reg Y L.K} (hP : R.SlotNatural P) (h : R.Perms) (z : R.Reg → L.K) :
    (R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) * passRightAct (R.regAlgebra laws) P z =
      passRightAct (R.regAlgebra laws) P (R.slotAction h *ᵥ z) * (R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) :=
  twist_passRightAct (hP h) (R.slotAction_mul_eq laws h) z

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **A multiplicative matrix passing a passage passes into both factors of a relative tensor product** (Lemma 13.27 in
the labelled frame: the relative tensor product at one lift goes to the one at the other). -/
theorem twist_relTensorP {P₁ P₂ : RefPassage R.Reg Y L.K} {φ : Matrix R.Reg R.Reg L.K}
    (hP : P₂.c * (φ ⊗ₖ (1 : Matrix Y Y L.K)) = ((1 : Matrix Y Y L.K) ⊗ₖ φ) * P₁.c)
    (hφ : φ * R.mul = R.mul * (φ ⊗ₖ φ)) (v : R.Reg × Y → L.K) (v' : R.Reg × W → L.K) :
    (φ ⊗ₖ (1 : Matrix (Y × W) (Y × W) L.K)) *ᵥ relTensorP (R.regAlgebra laws) P₁ v v' =
      relTensorP (R.regAlgebra laws) P₂ ((φ ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ v)
        ((φ ⊗ₖ (1 : Matrix W W L.K)) *ᵥ v') := by
  funext ⟨p,y,w⟩
  rw [kron_one_right_mulVec]
  have step : ∀ t, ((φ ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ
      (passRightAct (R.regAlgebra laws) P₁ (Pi.single t 1) *ᵥ v)) =
      ∑ s, φ s t • (passRightAct (R.regAlgebra laws) P₂ (Pi.single s 1) *ᵥ
        ((φ ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ v)) := by
    intro t
    rw [Matrix.mulVec_mulVec, twist_passRightAct hP hφ, ← Matrix.mulVec_mulVec,
      passRightAct_mulVec_single, Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec]
  have stepAt : ∀ t, ∑ p', φ p p' * (passRightAct (R.regAlgebra laws) P₁ (Pi.single t 1) *ᵥ v) (p',y) =
      ∑ s, φ s t * (passRightAct (R.regAlgebra laws) P₂ (Pi.single s 1) *ᵥ
        ((φ ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ v)) (p,y) := by
    intro t
    have := congrFun (step t) (p,y)
    rw [kron_one_right_mulVec] at this
    rw [this]
    simp [Finset.sum_apply]
  simp only [relTensorP, kron_one_right_mulVec, Finset.mul_sum]
  calc ∑ p', ∑ t, φ p p' * ((passRightAct (R.regAlgebra laws) P₁ (Pi.single t 1) *ᵥ v) (p',y) * v' (t,w))
      = ∑ t, (∑ p', φ p p' * (passRightAct (R.regAlgebra laws) P₁ (Pi.single t 1) *ᵥ v) (p',y)) * v' (t,w) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, ∑ s, φ s t * (passRightAct (R.regAlgebra laws) P₂ (Pi.single s 1) *ᵥ
          ((φ ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ v)) (p,y) * v' (t,w) := by
        simp only [stepAt, Finset.sum_mul]
    _ = ∑ s, ∑ t, (passRightAct (R.regAlgebra laws) P₂ (Pi.single s 1) *ᵥ
          ((φ ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ v)) (p,y) * (φ s t * v' (t,w)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The tensor rule at two lifts after a twist of the input** (Lemmas 13.25 and 13.27 and Section 14): the input
read at the lift of its lines is moved by `φ` to the input lift of the tensor product; the first child reads its
factor after the further list `φ'` of the second child, which the left word passes between its two lifts, and the
second child reads its factor after `φ`. -/
theorem tensorConjAt_twist {P₁ PF PB : RefPassage R.Reg Y L.K} (PV : RefPassage R.Reg V L.K)
    {φ φ' : Matrix R.Reg R.Reg L.K}
    (hP : PF.c * (φ ⊗ₖ (1 : Matrix Y Y L.K)) = ((1 : Matrix Y Y L.K) ⊗ₖ φ) * P₁.c)
    (hφ : φ * R.mul = R.mul * (φ ⊗ₖ φ))
    (hrel : PB.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ φ') * PF.c = φ' ⊗ₖ (1 : Matrix Y Y L.K))
    (Z : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) (X : Matrix (R.Reg × V') ((R.Reg × R.Reg) × Y') L.K)
    (twist : R.TwistedBy laws φ' (atUnit (R.regAlgebra laws) X))
    (right : RightLin (R.regAlgebra laws) PB PV (atUnit (R.regAlgebra laws) Z))
    (v : R.Reg × Y → L.K) (v' : R.Reg × Y' → L.K) :
    tensorConjAt (R.regAlgebra laws) PF PB Z X *ᵥ
        ((φ ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') L.K)) *ᵥ relTensorP (R.regAlgebra laws) P₁ v v') =
      relTensorP (R.regAlgebra laws) PV
        (atUnit (R.regAlgebra laws) Z *ᵥ ((φ' ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ ((φ ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ v)))
        (atUnit (R.regAlgebra laws) X *ᵥ ((φ ⊗ₖ (1 : Matrix Y' Y' L.K)) *ᵥ v')) := by
  rw [twist_relTensorP hP hφ, tensorConjAt_relTensorP (R.regAlgebra laws) PF PB PV Z X φ' twist right,
    carriedAt_eq PB PF φ' hrel]

/-- **The tensor rule after a twist of the input** (Lemmas 13.25 and 13.27 and Section 14): the first child reads
its factor after the twist of the second child and the twist of the input, the second child after
the twist of the input. -/
theorem tensorConj_slot {PY : RefPassage R.Reg Y L.K} (PV : RefPassage R.Reg V L.K) (hPY : R.SlotNatural PY)
    (Z : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) (X : Matrix (R.Reg × V') ((R.Reg × R.Reg) × Y') L.K)
    (h h' : R.Perms) (twist : R.Twisted laws h' (atUnit (R.regAlgebra laws) X))
    (right : RightLin (R.regAlgebra laws) PY PV (atUnit (R.regAlgebra laws) Z))
    (v : R.Reg × Y → L.K) (v' : R.Reg × Y' → L.K) :
    tensorConj (R.regAlgebra laws) PY Z X *ᵥ
        ((R.slotAction h ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') L.K)) *ᵥ relTensorP (R.regAlgebra laws) PY v v') =
      relTensorP (R.regAlgebra laws) PV
        (atUnit (R.regAlgebra laws) Z *ᵥ ((R.slotAction h' ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ
          ((R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ v)))
        (atUnit (R.regAlgebra laws) X *ᵥ ((R.slotAction h ⊗ₖ (1 : Matrix Y' Y' L.K)) *ᵥ v')) :=
  tensorConjAt_twist PV (hPY h) (R.slotAction_mul_eq laws h)
    (by rw [← hPY.cinv h', Matrix.mul_assoc, PY.cinv_c, Matrix.mul_one]) Z X twist right v v'

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)

/-- **Lines on different common blocks multiply to zero.** -/
theorem relTensorP_lines_off (sw sw' : SelWord R) (b c₁ : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c₁))
    (b₂ c₂ : Fin M.blocks) (j₂ : Fin (M.size b₂)) (k₂ : Fin (M.size c₂)) (hb : b₂ ≠ c₁) :
    relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) sw.letters) (W.line sw b c₁ j k)
      (W.line sw' b₂ c₂ j₂ k₂) = 0 := by
  have e : W.line sw b c₁ j k = passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sw.letters)
      (M.unit c₁ k k) *ᵥ W.line sw b c₁ j k := by
    rw [W.line_right]; simp
  rw [e, relTensorP_balanced _ (R.regAlgebra_assoc laws), W.line_left]
  simp only [show ¬ (c₁ = b₂) from fun h => hb h.symm, ↓reduceDIte]
  exact relTensorP_zero_right _ _ _

/-- **Lines on the common block multiply as matrix units**: the right index of the first meets the
left index of the second, and the common index moves to any `m`. -/
theorem relTensorP_lines (sw sw' : SelWord R) (b c₁ c₂ : Fin M.blocks) (j : Fin (M.size b))
    (k j₂ m : Fin (M.size c₁)) (k₂ : Fin (M.size c₂)) :
    relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) sw.letters) (W.line sw b c₁ j k)
        (W.line sw' c₁ c₂ j₂ k₂) =
      if k = j₂ then relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) sw.letters)
        (W.line sw b c₁ j m) (W.line sw' c₁ c₂ m k₂) else 0 := by
  have e : W.line sw' c₁ c₂ j₂ k₂ = (leftMulR (R.regAlgebra laws) (M.unit c₁ j₂ m) ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim sw'.letters) (WordIdx R.letterDim sw'.letters) L.K)) *ᵥ
        W.line sw' c₁ c₂ m k₂ := by
    rw [W.line_left]; simp
  rw [e, ← relTensorP_balanced _ (R.regAlgebra_assoc laws), W.line_right]
  by_cases hk : k = j₂
  · subst hk; simp
  · simp only [↓reduceDIte, show ¬ (j₂ = k) from fun h => hk h.symm, ↓reduceIte, hk]
    funext q
    simp [relTensorP]

omit [Fintype V'] [DecidableEq V'] in
/-- **The product of two expansions in lines** (Section 13): for two families of lines multiplying as matrix units
through the relative tensor product (as `relTensorP_lines`, `relTensorP_lines_off`), the product of two expansions is
the expansion in products of lines, with the contraction of the right index of the first and the left index of the
second at the common block. -/
theorem relTensorP_expansions (hsize : ∀ b, 0 < M.size b) (PV : RefPassage R.Reg V L.K)
    (ℓ₁ : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → R.Reg × V → L.K)
    (ℓ₂ : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → R.Reg × V' → L.K)
    (hon : ∀ b c₁ c₂ (j : Fin (M.size b)) (k j₂ m : Fin (M.size c₁)) (k₂ : Fin (M.size c₂)),
      relTensorP (R.regAlgebra laws) PV (ℓ₁ b c₁ j k) (ℓ₂ c₁ c₂ j₂ k₂) =
        if k = j₂ then relTensorP (R.regAlgebra laws) PV (ℓ₁ b c₁ j m) (ℓ₂ c₁ c₂ m k₂) else 0)
    (hoff : ∀ b c₁ (j : Fin (M.size b)) (k : Fin (M.size c₁)) b₂ c₂ (j₂ : Fin (M.size b₂)) (k₂ : Fin (M.size c₂)),
      b₂ ≠ c₁ → relTensorP (R.regAlgebra laws) PV (ℓ₁ b c₁ j k) (ℓ₂ b₂ c₂ j₂ k₂) = 0)
    (D₁ D₂ : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K) :
    relTensorP (R.regAlgebra laws) PV (∑ b, ∑ c, ∑ j, ∑ k, D₁ b c j k • ℓ₁ b c j k)
        (∑ b, ∑ c, ∑ j, ∑ k, D₂ b c j k • ℓ₂ b c j k) =
      ∑ b, ∑ c₁, ∑ c, ∑ j, ∑ k, (∑ m, D₁ b c₁ j m * D₂ c₁ c m k) •
        relTensorP (R.regAlgebra laws) PV (ℓ₁ b c₁ j ⟨0, hsize c₁⟩) (ℓ₂ c₁ c ⟨0, hsize c₁⟩ k) := by
  simp only [relTensorP_sum_left, relTensorP_smul_left]
  simp only [relTensorP_sum_right, relTensorP_smul_right]
  have inner : ∀ b c₁ (j : Fin (M.size b)) (m : Fin (M.size c₁)),
      (∑ b₂, ∑ c, ∑ j₂, ∑ k, D₂ b₂ c j₂ k • relTensorP (R.regAlgebra laws) PV (ℓ₁ b c₁ j m) (ℓ₂ b₂ c j₂ k)) =
      ∑ c, ∑ k, D₂ c₁ c m k •
        relTensorP (R.regAlgebra laws) PV (ℓ₁ b c₁ j ⟨0, hsize c₁⟩) (ℓ₂ c₁ c ⟨0, hsize c₁⟩ k) := by
    intro b c₁ j m
    rw [Finset.sum_eq_single c₁]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single m]
      · rw [hon b c₁ c j m m ⟨0, hsize c₁⟩ k]
        simp
      · intro j₂ _ hj
        rw [hon b c₁ c j m j₂ ⟨0, hsize c₁⟩ k]
        simp [Ne.symm hj]
      · simp
    · intro b₂ _ hb₂
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j₂ _ => Finset.sum_eq_zero fun k _ => ?_
      rw [hoff b c₁ j m b₂ c j₂ k hb₂, smul_zero]
    · simp
  simp only [inner]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c₁ _ => ?_
  simp only [Finset.smul_sum, smul_smul]
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  conv_lhs => enter [2, j, 2, c]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  simp only [Finset.sum_smul]

end WordLines

end SymPlGH.Evaluation.Odd.Record
