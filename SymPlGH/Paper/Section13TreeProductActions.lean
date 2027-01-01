module

public import SymPlGH.Paper.Section13CompletionActions

/-!
# Lemma 13.25(e): the product `⊗_𝒩` respects the two actions

The algebra `𝒩` of numberings has coordinates `Λ` (`RegAlgebra`), and a wire `Y` carries the passage
`c_Y : 𝒩 ⊗ Y → Y ⊗ 𝒩` (`RefPassage`). The right action of `η ∈ 𝒩` on `𝒩 ⊗ Y` is `c_Y^{-1}(1 ⊗ R_η) c_Y`
(`passRightAct`; it is `numberedRightAct` under the product and unit laws, `passRightAct_eq_numbered`), and on
`𝒩 ⊗ Y ⊗ X` it is formed with the passage of `𝒩` through `Y ⊗ X`, one wire after the other (`RefPassage.cable`).
For `w ∈ 𝒩 ⊗ Y` and `η ⊗ x ∈ 𝒩 ⊗ X`, `w ⊗_𝒩 (η ⊗ x) := (w · η) ⊗ x`, extended linearly (`tensorOverN`).

* `tensorN_rightAct`: `(w ⊗_𝒩 v) · η = w ⊗_𝒩 (v · η)`;
* `tensorN_leftAct`: `(η w) ⊗_𝒩 v = η (w ⊗_𝒩 v)`;
* `tensorN_actions`: Lemma 13.25(e), both, also with the right actions in the form `numberedRightAct`.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Kronecker BigOperators

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable {Y X : Type} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]

/-- **The product `⊗_𝒩`**: `w ⊗_𝒩 (η ⊗ x) = (w · η) ⊗ x`, extended linearly in the second factor. -/
def tensorOverN (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (w : Λ × Y → 𝕜) (v : Λ × X → 𝕜) :
    Λ × (Y × X) → 𝕜 :=
  fun p => ∑ t, v (t, p.2.2) * (passRightAct A PY (Pi.single t 1) *ᵥ w) (p.1, p.2.1)

theorem sum_in2' {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (G : α → β → γ → 𝕜) :
    ∑ a, ∑ b, ∑ c, G a b c = ∑ b, ∑ c, ∑ a, G a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem sum_in3' {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (G : α → β → γ → δ → 𝕜) :
    ∑ a, ∑ b, ∑ c, ∑ d, G a b c d = ∑ b, ∑ c, ∑ d, ∑ a, G a b c d := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => sum_in2' (fun a c d => G a b c d)

theorem sum_in4' {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    (G : α → β → γ → δ → ε → 𝕜) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, G a b c d e = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, G a b c d e := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => sum_in3' (fun a c d e => G a b c d e)

theorem sum_in5' {α β γ δ ε ζ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ]
    (G : α → β → γ → δ → ε → ζ → 𝕜) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, G a b c d e f = ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ a, G a b c d e f := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => sum_in4' (fun a c d e f => G a b c d e f)

theorem sum_in6' {α β γ δ ε ζ θ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ]
    [Fintype θ] (G : α → β → γ → δ → ε → ζ → θ → 𝕜) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ g, G a b c d e f g =
      ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ g, ∑ a, G a b c d e f g := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => sum_in5' (fun a c d e f g => G a b c d e f g)

/-- The right action of `e_t` read through the passage: `(w · e_t)_{(i, y)} = ∑ c^{-1}_{(i,y),(y₁,s)} (W_{y₁} e_t)_s`,
with `W = c_Y w`. -/
theorem passRightAct_single_mulVec (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (w : Λ × Y → 𝕜) (t : Λ)
    (i : Λ) (y : Y) :
    (passRightAct A PY (Pi.single t 1) *ᵥ w) (i, y) =
      ∑ y₁, ∑ s, PY.cinv (i, y) (y₁, s) * leftMulR A (fun a => (PY.c *ᵥ w) (y₁, a)) s t := by
  rw [passRightAct, ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, rightMulR,
    leftMulR, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single y₁ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]

/-- `c_Y (w · e_t) = (1 ⊗ R_{e_t}) c_Y w`, in entries. -/
theorem c_passRightAct_single (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (w : Λ × Y → 𝕜) (t : Λ)
    (y₁ : Y) (s' : Λ) :
    ∑ b, ∑ y₂, PY.c (y₁, s') (b, y₂) * (passRightAct A PY (Pi.single t 1) *ᵥ w) (b, y₂) =
      leftMulR A (fun a => (PY.c *ᵥ w) (y₁, a)) s' t := by
  have h : PY.c * passRightAct A PY (Pi.single t 1) =
      ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A (Pi.single t 1)) * PY.c := by
    rw [passRightAct, ← Matrix.mul_assoc, ← Matrix.mul_assoc, PY.c_cinv, Matrix.one_mul]
  have e := congrFun (congrArg (fun M => M *ᵥ w) h) (y₁, s')
  simp only [← mulVec_mulVec] at e
  have l : (PY.c *ᵥ (passRightAct A PY (Pi.single t 1) *ᵥ w)) (y₁, s') =
      ∑ b, ∑ y₂, PY.c (y₁, s') (b, y₂) * (passRightAct A PY (Pi.single t 1) *ᵥ w) (b, y₂) := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type]
  rw [← l, e]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, rightMulR,
    leftMulR, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single y₁ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]

/-- **`(w ⊗_𝒩 v) · η = w ⊗_𝒩 (v · η)`** (Lemma 13.25(e), the right action), under the product law of `X`. -/
theorem tensorN_rightAct (A : RegAlgebra Λ 𝕜) (hA : A.Assoc) (PY : RefPassage Λ Y 𝕜) (PX : RefPassage Λ X 𝕜)
    (hPX : PX.PassLeft A) (w : Λ × Y → 𝕜) (v : Λ × X → 𝕜) (η : Λ → 𝕜) :
    passRightAct A (PY.cable PX) η *ᵥ tensorOverN A PY w v = tensorOverN A PY w (passRightAct A PX η *ᵥ v) := by
  funext ⟨i, y, x⟩
  have comm : ∀ y₁, (leftMulR A (fun a => (PY.c *ᵥ w) (y₁, a)) ⊗ₖ (1 : Matrix X X 𝕜)) * passRightAct A PX η =
      passRightAct A PX η * (leftMulR A (fun a => (PY.c *ᵥ w) (y₁, a)) ⊗ₖ (1 : Matrix X X 𝕜)) :=
    fun y₁ => leftMul_comm_rightAct A hA PX hPX _ η
  -- the left side
  have lhs : (passRightAct A (PY.cable PX) η *ᵥ tensorOverN A PY w v) (i, (y, x)) =
      ∑ y₁, ∑ s, PY.cinv (i, y) (y₁, s) *
        ((passRightAct A PX η * (leftMulR A (fun a => (PY.c *ᵥ w) (y₁, a)) ⊗ₖ (1 : Matrix X X 𝕜))) *ᵥ v)
          (s, x) := by
    show ∑ q, passRightAct A (PY.cable PX) η (i, (y, x)) q * tensorOverN A PY w v q = _
    simp only [Fintype.sum_prod_type, rightAct_cable_apply, tensorOverN]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine (sum_in6' _).trans ?_
    refine (sum_in6' _).trans ?_
    refine (sum_in3' _).trans ?_
    refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun s _ => ?_
    have inner : ∀ s' x₂ t, ∑ b, ∑ y₂, PY.cinv (i, y) (y₁, s) * passRightAct A PX η (s, x) (s', x₂) *
        PY.c (y₁, s') (b, y₂) * (v (t, x₂) * (passRightAct A PY (Pi.single t 1) *ᵥ w) (b, y₂)) =
        PY.cinv (i, y) (y₁, s) * passRightAct A PX η (s, x) (s', x₂) * v (t, x₂) *
          leftMulR A (fun a => (PY.c *ᵥ w) (y₁, a)) s' t := by
      intro s' x₂ t
      rw [← c_passRightAct_single A PY w t y₁ s', Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y₂ _ => by ring
    simp only [inner]
    rw [← Matrix.mulVec_mulVec]
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun t _ => by ring
  -- the right side
  have rhs : tensorOverN A PY w (passRightAct A PX η *ᵥ v) (i, (y, x)) =
      ∑ y₁, ∑ s, PY.cinv (i, y) (y₁, s) *
        (((leftMulR A (fun a => (PY.c *ᵥ w) (y₁, a)) ⊗ₖ (1 : Matrix X X 𝕜)) * passRightAct A PX η) *ᵥ v)
          (s, x) := by
    simp only [tensorOverN, passRightAct_single_mulVec]
    simp only [Finset.mul_sum]
    rw [sum_in2' (fun t y₁ s => (passRightAct A PX η *ᵥ v) (t, x) *
      (PY.cinv (i, y) (y₁, s) * leftMulR A (fun a => (PY.c *ᵥ w) (y₁, a)) s t))]
    refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun s _ => ?_
    rw [← Matrix.mulVec_mulVec]
    conv_rhs => rw [mulVec, dotProduct]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hb])
      (by simp)]
    simp only [kroneckerMap_apply, Matrix.one_apply, ite_true, mul_one]
    ring
  rw [lhs, rhs]
  simp only [comm]

/-- **`(η w) ⊗_𝒩 v = η (w ⊗_𝒩 v)`** (Lemma 13.25(e), the left action), under the product law of `Y`. -/
theorem tensorN_leftAct (A : RegAlgebra Λ 𝕜) (hA : A.Assoc) (PY : RefPassage Λ Y 𝕜) (hPY : PY.PassLeft A)
    (w : Λ × Y → 𝕜) (v : Λ × X → 𝕜) (z : Λ → 𝕜) :
    tensorOverN A PY ((leftMulR A z ⊗ₖ (1 : Matrix Y Y 𝕜)) *ᵥ w) v =
      (leftMulR A z ⊗ₖ (1 : Matrix (Y × X) (Y × X) 𝕜)) *ᵥ tensorOverN A PY w v := by
  funext ⟨i, y, x⟩
  have comm : ∀ t, passRightAct A PY (Pi.single t 1) * (leftMulR A z ⊗ₖ (1 : Matrix Y Y 𝕜)) =
      (leftMulR A z ⊗ₖ (1 : Matrix Y Y 𝕜)) * passRightAct A PY (Pi.single t 1) :=
    fun t => (leftMul_comm_rightAct A hA PY hPY z _).symm
  simp only [tensorOverN, mulVec_mulVec, comm]
  simp only [← mulVec_mulVec]
  conv_rhs => rw [mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  conv_lhs => enter [2, t]; rw [mulVec, dotProduct]
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, ite_and, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, tensorOverN]
  simp only [Finset.mul_sum]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- **Lemma 13.25(e)**: the product `⊗_𝒩` respects the two actions, `(w ⊗_𝒩 v) · η = w ⊗_𝒩 (v · η)` and
`(η w) ⊗_𝒩 v = η (w ⊗_𝒩 v)`, for `w ∈ 𝒩 ⊗ Y`, `v ∈ 𝒩 ⊗ X` and `η ∈ 𝒩`, the passages satisfying the product law
and, for the right actions in the form `(η ⊗ y) · η' = ∑_j η η'_j ⊗ y_j`, the unit law. -/
theorem tensorN_actions (A : RegAlgebra Λ 𝕜) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (PY : RefPassage Λ Y 𝕜) (PX : RefPassage Λ X 𝕜) (hPY : PY.PassLeft A) (hPX : PX.PassLeft A)
    (hUY : PY.PassUnit A) (hUX : PX.PassUnit A) (w : Λ × Y → 𝕜) (v : Λ × X → 𝕜) (η : Λ → 𝕜) :
    passRightAct A (PY.cable PX) η *ᵥ tensorOverN A PY w v = tensorOverN A PY w (passRightAct A PX η *ᵥ v) ∧
      numberedRightAct A (PY.cable PX) η *ᵥ tensorOverN A PY w v =
        tensorOverN A PY w (numberedRightAct A PX η *ᵥ v) ∧
      tensorOverN A PY ((leftMulR A η ⊗ₖ (1 : Matrix Y Y 𝕜)) *ᵥ w) v =
        (leftMulR A η ⊗ₖ (1 : Matrix (Y × X) (Y × X) 𝕜)) *ᵥ tensorOverN A PY w v := by
  have e1 := tensorN_rightAct A hA PY PX hPX w v η
  refine ⟨e1, ?_, tensorN_leftAct A hA PY hPY w v η⟩
  rw [← passRightAct_eq_numbered A hA hmu PX hPX hUX,
    ← passRightAct_eq_numbered A hA hmu (PY.cable PX) (passLeft_cable A PY PX hPY hPX) (passUnit_cable A PY PX hUY hUX)]
  exact e1


end SymPlGH.Paper
