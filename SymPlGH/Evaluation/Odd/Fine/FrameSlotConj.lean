module

public import SymPlGH.Evaluation.Odd.Fine.FrameBaseChange
public import SymPlGH.Evaluation.Odd.Fine.HostFlatCut
public import SymPlGH.Evaluation.Frames.SlotResolutionPassage
public import SymPlGH.Evaluation.Frames.SlotPointed
public import SymPlGH.Evaluation.Frames.PaletteFrameCorollaries
public import SymPlGH.Evaluation.Odd.Chains.BimTwist

@[expose] public section

attribute [local simp] Function.swap

/-!
# The slot exchanges on the opened words (Lemmas 15.17 and 13.27)

Lemma 15.17 (`F_R(X_)` is the sum over `c` of `X^c`, the summand at `c` being the whole transported `X^c` over `R`
with its passage), Lemma 13.27 (`α_g`, moving factor `i` to `g_s(i)`, is a unitary algebra automorphism, and
the passages of the frame intertwine it).

An automorphism `α` of a Frobenius product `m` (unitary, `α m = m (α ⊗ α)`, `α η = η`) carries the left
multiplications to the left multiplications, `α L_a αᴴ = L_(α a)` (`leftAction_conj`), and conjugates the right
multiplications as `αᴴ R_b α = R_(αᴴ b)` (`frobRight_conj`); when it moves through a passage `c`
(`c (α ⊗ 1) = (1 ⊗ α) c`), it conjugates the right action through `c` as `(α ⊗ 1)ᴴ ρ(T) (α ⊗ 1) = ρ(αᴴ T α)`
(`openedRight_conj`). So the conjugate `kronConj α G = (α ⊗ 1) G (α ⊗ 1)ᴴ` of a bimodule matrix is a bimodule matrix
(`isBimMat_conj`). The conjugation is multiplicative, commutes with adjoints and with the two tensor rules, the second
through every passage the automorphism moves through, and fixes the openings `1 ⊗ g` (`kronConj_mul`,
`kronConj_adjoint`, `kronConj_one`, `kronConj_opening`, `kronConj_rtensor`, `kronConj_ltensor`).

At a slot resolution the compressed slot action `α_g = ιᴴ S_g ι` is such an automorphism (`slotAct_adj_mul`,
`slotAct_mul_hom`, `slotAct_unit`), moves through the compressed passage of every carrier (`slotAct_pass`) and moves
the positions of the points, `α_g L_(e_c,i) α_gᴴ = L_(e_c,g(i))` (`slotAct_position`). For a bank of frame matrices:

* `regular_slotConj`, `cmp_slotConj`: for a regular frame matrix `M` the slot conjugate `(S_g ⊗ 1) M (S_g ⊗ 1)ᴴ` is
  regular and compresses to the conjugate of the compression by `α_g`;
* `slotConjHom`, `frameAct_slotConj`: when the bank contains the slot exchanges beside the words, the conjugate by
  `α_g` of the transport of an actual map is the transport of an actual map: the realization at the cell `g(c)` of a
  map realized at the cell `c`;
* `PaletteFrameData.bank_slotExchange`, `frameAct_slotConj_bank`: the slot exchanges beside a word are members of the
  exact bank of the palette when the crossings of the codes are, so the slot conjugates are actual there.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section Generic

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {α : Matrix X X ℂ} (hu : αᴴ * α = 1) (hu' : α * αᴴ = 1) (hmul : α * m = m * (α ⊗ₖ α))

include hu hu' hmul in
/-- The adjoint of a unitary automorphism of the product is an automorphism: `αᴴ m = m (αᴴ ⊗ αᴴ)`. -/
theorem adj_mul_of_mul : αᴴ * m = m * (αᴴ ⊗ₖ αᴴ) := by
  calc αᴴ * m = αᴴ * m * ((α ⊗ₖ α) * (αᴴ ⊗ₖ αᴴ)) := by
        rw [← mul_kronecker_mul, hu', one_kronecker_one, Matrix.mul_one]
    _ = αᴴ * (m * (α ⊗ₖ α)) * (αᴴ ⊗ₖ αᴴ) := by simp only [Matrix.mul_assoc]
    _ = αᴴ * (α * m) * (αᴴ ⊗ₖ αᴴ) := by rw [hmul]
    _ = m * (αᴴ ⊗ₖ αᴴ) := by rw [← Matrix.mul_assoc αᴴ α, hu, Matrix.one_mul]

include hu hu' hmul in
/-- **An automorphism conjugates the left multiplications into themselves**: if `T m = m (T ⊗ 1)` then
`(αᴴ T α) m = m ((αᴴ T α) ⊗ 1)`. -/
theorem conj_intertwines {T : Matrix X X ℂ} (hT : T * m = m * (T ⊗ₖ (1 : Matrix X X ℂ))) :
    αᴴ * T * α * m = m * ((αᴴ * T * α) ⊗ₖ (1 : Matrix X X ℂ)) := by
  calc αᴴ * T * α * m = αᴴ * T * (α * m) := by simp only [Matrix.mul_assoc]
    _ = αᴴ * T * (m * (α ⊗ₖ α)) := by rw [hmul]
    _ = αᴴ * (T * m) * (α ⊗ₖ α) := by simp only [Matrix.mul_assoc]
    _ = αᴴ * (m * (T ⊗ₖ (1 : Matrix X X ℂ))) * (α ⊗ₖ α) := by rw [hT]
    _ = αᴴ * m * ((T ⊗ₖ (1 : Matrix X X ℂ)) * (α ⊗ₖ α)) := by simp only [Matrix.mul_assoc]
    _ = m * (αᴴ ⊗ₖ αᴴ) * ((T * α) ⊗ₖ α) := by
        rw [adj_mul_of_mul hu hu' hmul, ← mul_kronecker_mul, Matrix.one_mul]
    _ = m * ((αᴴ * T * α) ⊗ₖ (1 : Matrix X X ℂ)) := by
        rw [Matrix.mul_assoc m, ← mul_kronecker_mul, hu, Matrix.mul_assoc αᴴ T α]

include hu hu' hmul in
/-- **An automorphism conjugates the right multiplications**: `αᴴ R_b α = R_(αᴴ b)`. -/
theorem frobRight_conj (b : Matrix X Unit ℂ) : αᴴ * frobRight m b * α = frobRight m (αᴴ * b) := by
  rw [frobRight_eq_mul_insertRightUnit, frobRight_eq_mul_insertRightUnit, ← Matrix.mul_assoc αᴴ m,
    adj_mul_of_mul hu hu' hmul, Matrix.mul_assoc m, CodeFamily.kron_self_mul_insertRightUnit, Matrix.mul_assoc m,
    Matrix.mul_assoc _ αᴴ, hu, Matrix.mul_one]

include hu' hmul in
/-- **An automorphism carries the left multiplications to the left multiplications**: `α L_a αᴴ = L_(α a)`. -/
theorem leftAction_conj (a : Matrix X Unit ℂ) :
    α * frobeniusLeftAction m a * αᴴ = frobeniusLeftAction m (α * a) := by
  unfold frobeniusLeftAction
  rw [← Matrix.mul_assoc α m, hmul, Matrix.mul_assoc m, CodeFamily.kron_self_mul_insertLeftUnit, Matrix.mul_assoc m,
    Matrix.mul_assoc _ α, hu', Matrix.mul_one]

variable (hunit : α * η = η) {Y : Type} [Fintype Y] [DecidableEq Y] {c : Matrix (Y × X) (X × Y) ℂ}
  (hc : c * (α ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ α) * c)

include hu hu' hmul hunit hc in
/-- **The right action through a passage the automorphism moves through is conjugated by it**:
`(α ⊗ 1)ᴴ ρ(T) (α ⊗ 1) = ρ(αᴴ T α)`. -/
theorem openedRight_conj (T : Matrix X X ℂ) :
    (α ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * openedRight m η c T * (α ⊗ₖ (1 : Matrix Y Y ℂ)) =
      openedRight m η c (αᴴ * T * α) := by
  unfold openedRight
  have hcα : (c * (α ⊗ₖ (1 : Matrix Y Y ℂ)))ᴴ = cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ α)ᴴ := by
    rw [hc, conjTranspose_mul]
  have e1 : (α ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight m (T * η)) * c) *
      (α ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (c * (α ⊗ₖ (1 : Matrix Y Y ℂ)))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight m (T * η)) *
        (c * (α ⊗ₖ (1 : Matrix Y Y ℂ))) := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [e1, hcα, hc]
  have e2 : ((1 : Matrix Y Y ℂ) ⊗ₖ α)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight m (T * η)) *
      ((1 : Matrix Y Y ℂ) ⊗ₖ α) = (1 : Matrix Y Y ℂ) ⊗ₖ frobRight m ((αᴴ * T * α) * η) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul, frobRight_conj hu hu' hmul,
      show αᴴ * T * α * η = αᴴ * (T * η) by rw [Matrix.mul_assoc (αᴴ * T) α η, hunit, Matrix.mul_assoc]]
  calc cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ α)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight m (T * η)) *
        (((1 : Matrix Y Y ℂ) ⊗ₖ α) * c)
      = cᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ α)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight m (T * η)) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ α)) * c := by simp only [Matrix.mul_assoc]
    _ = cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight m ((αᴴ * T * α) * η)) * c := by rw [e2]

end Generic

section KronConj

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The conjugate** `(α ⊗ 1) G (α ⊗ 1)ᴴ` of a matrix on `X ⊗ Y` by a matrix on `X`. -/
abbrev kronConj {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
    (α : Matrix X X ℂ) (G : Matrix (X × Yb) (X × Ya) ℂ) : Matrix (X × Yb) (X × Ya) ℂ :=
  (α ⊗ₖ (1 : Matrix Yb Yb ℂ)) * G * (α ⊗ₖ (1 : Matrix Ya Ya ℂ))ᴴ

variable {α : Matrix X X ℂ} {Ya Yb Yc : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
  [Fintype Yc] [DecidableEq Yc]

/-- An isometry tensored with the identity is an isometry. -/
theorem kron_adj_mul (hu : αᴴ * α = 1) :
    (α ⊗ₖ (1 : Matrix Ya Ya ℂ))ᴴ * (α ⊗ₖ (1 : Matrix Ya Ya ℂ)) = 1 :=
  Chains.bim_kron_adj_mul hu (by simp)

/-- A coisometry tensored with the identity is a coisometry. -/
theorem kron_mul_adj (hu' : α * αᴴ = 1) :
    (α ⊗ₖ (1 : Matrix Ya Ya ℂ)) * (α ⊗ₖ (1 : Matrix Ya Ya ℂ))ᴴ = 1 :=
  Chains.bim_kron_mul_adj hu' (by simp)

/-- **The conjugation by a unitary is multiplicative.** -/
theorem kronConj_mul (hu : αᴴ * α = 1) (G : Matrix (X × Yb) (X × Ya) ℂ) (H : Matrix (X × Yc) (X × Yb) ℂ) :
    kronConj α (H * G) = kronConj α H * kronConj α G := by
  unfold kronConj
  calc (α ⊗ₖ (1 : Matrix Yc Yc ℂ)) * (H * G) * (α ⊗ₖ (1 : Matrix Ya Ya ℂ))ᴴ
      = (α ⊗ₖ (1 : Matrix Yc Yc ℂ)) * H * ((α ⊗ₖ (1 : Matrix Yb Yb ℂ))ᴴ * (α ⊗ₖ (1 : Matrix Yb Yb ℂ))) * G *
          (α ⊗ₖ (1 : Matrix Ya Ya ℂ))ᴴ := by
        rw [kron_adj_mul hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **The conjugation commutes with adjoints.** -/
theorem kronConj_adjoint (G : Matrix (X × Yb) (X × Ya) ℂ) : (kronConj α G)ᴴ = kronConj α Gᴴ := by
  unfold kronConj
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **The conjugation by a unitary fixes the identity.** -/
theorem kronConj_one (hu' : α * αᴴ = 1) : kronConj α (1 : Matrix (X × Ya) (X × Ya) ℂ) = 1 := by
  unfold kronConj
  rw [Matrix.mul_one, kron_mul_adj hu']

/-- **The conjugation by a unitary fixes the openings** `1 ⊗ g`. -/
theorem kronConj_opening (hu' : α * αᴴ = 1) (g : Matrix Yb Ya ℂ) :
    kronConj α ((1 : Matrix X X ℂ) ⊗ₖ g) = (1 : Matrix X X ℂ) ⊗ₖ g := by
  unfold kronConj
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hu',
    Matrix.one_mul, Matrix.mul_one]

/-- **The conjugation commutes with the right tensor rule.** -/
theorem kronConj_rtensor (G : Matrix (X × Yb) (X × Ya) ℂ) (Z : Type) [Fintype Z] [DecidableEq Z] :
    rtensorMat (kronConj α G) Z = kronConj α (rtensorMat G Z) := by
  unfold kronConj
  rw [rtensorMat_mul, rtensorMat_mul, rtensorMat_kron, conjTranspose_kronecker, conjTranspose_one, rtensorMat_kron,
    conjTranspose_kronecker, conjTranspose_one]

/-- A matrix moving through a passage moves through the passage on the frame beside a word. -/
theorem passInMat_kron {Z : Type} [Fintype Z] [DecidableEq Z] {c : Matrix (Z × X) (X × Z) ℂ} {β : Matrix X X ℂ}
    (hc : c * (β ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ β) * c) (Y : Type) [Fintype Y] [DecidableEq Y] :
    passInMat c Y * (β ⊗ₖ (1 : Matrix (Z × Y) (Z × Y) ℂ)) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ (β ⊗ₖ (1 : Matrix Y Y ℂ))) * passInMat c Y := by
  rw [passInMat_eq, passInR_mul_kron, hc, ← kron_mul_passInR]

/-- **The conjugation commutes with the left tensor rule** through a passage that the adjoint of the conjugating
matrix moves through. -/
theorem kronConj_ltensor {Z : Type} [Fintype Z] [DecidableEq Z] {c : Matrix (Z × X) (X × Z) ℂ}
    (hc' : c * (αᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ αᴴ) * c) (G : Matrix (X × Yb) (X × Ya) ℂ) :
    ltensorMat c (kronConj α G) = kronConj α (ltensorMat c G) := by
  have h₁ := passInMat_kron hc' Ya
  have h₂ := passInMat_kron hc' Yb
  have h₂' : (α ⊗ₖ (1 : Matrix (Z × Yb) (Z × Yb) ℂ)) * (passInMat c Yb)ᴴ =
      (passInMat c Yb)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ (α ⊗ₖ (1 : Matrix Yb Yb ℂ))) := by
    have e := congrArg conjTranspose h₂
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose] at e
    exact e
  have split : (1 : Matrix Z Z ℂ) ⊗ₖ ((α ⊗ₖ (1 : Matrix Yb Yb ℂ)) * G * (α ⊗ₖ (1 : Matrix Ya Ya ℂ))ᴴ) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ (α ⊗ₖ (1 : Matrix Yb Yb ℂ))) * ((1 : Matrix Z Z ℂ) ⊗ₖ G) *
        ((1 : Matrix Z Z ℂ) ⊗ₖ (αᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, conjTranspose_kronecker,
      conjTranspose_one]
  unfold kronConj ltensorMat
  rw [split]
  calc (passInMat c Yb)ᴴ * (((1 : Matrix Z Z ℂ) ⊗ₖ (α ⊗ₖ (1 : Matrix Yb Yb ℂ))) * ((1 : Matrix Z Z ℂ) ⊗ₖ G) *
        ((1 : Matrix Z Z ℂ) ⊗ₖ (αᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)))) * passInMat c Ya
      = ((passInMat c Yb)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ (α ⊗ₖ (1 : Matrix Yb Yb ℂ)))) * ((1 : Matrix Z Z ℂ) ⊗ₖ G) *
          (((1 : Matrix Z Z ℂ) ⊗ₖ (αᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) * passInMat c Ya) := by
        simp only [Matrix.mul_assoc]
    _ = (α ⊗ₖ (1 : Matrix (Z × Yb) (Z × Yb) ℂ)) * ((passInMat c Yb)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ G) *
          passInMat c Ya) * (α ⊗ₖ (1 : Matrix (Z × Ya) (Z × Ya) ℂ))ᴴ := by
        rw [← h₂', ← h₁, conjTranspose_kronecker, conjTranspose_one]; simp only [Matrix.mul_assoc]

end KronConj

section Bim

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}
  {D₁ D₂ : OpenedCarrierData laws std hV hp}
  {α : Matrix X X ℂ} (hu : αᴴ * α = 1) (hu' : α * αᴴ = 1) (hmul : α * m = m * (α ⊗ₖ α)) (hunit : α * η = η)
  (hc₁ : D₁.c * (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) = ((1 : Matrix D₁.Y D₁.Y ℂ) ⊗ₖ α) * D₁.c)
  (hc₂ : D₂.c * (α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) = ((1 : Matrix D₂.Y D₂.Y ℂ) ⊗ₖ α) * D₂.c)

include hu hu' hmul hunit hc₁ hc₂ in
/-- **The conjugate of a bimodule matrix by a unital automorphism moving through the passages is a bimodule
matrix.** -/
theorem isBimMat_conj {g : Matrix (X × D₂.Y) (X × D₁.Y) ℂ} (hg : OpenedCarrierData.IsBimMat D₁ D₂ g) :
    OpenedCarrierData.IsBimMat D₁ D₂ (kronConj α g) := by
  have u₂ : (α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * (α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))ᴴ = 1 := kron_mul_adj hu'
  have u₁' : (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) * (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))ᴴ = 1 := kron_mul_adj hu'
  refine ⟨fun A hA => ?_, fun T hT => ?_⟩
  · have hA' : αᴴ * A * α ∈ regularAlg m laws := conj_intertwines (T := A) hu hu' hmul hA
    have e₁ : (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))ᴴ * (A ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) * (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) =
        (αᴴ * A * α) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ) := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
        Matrix.one_mul]
    have e₂ : (α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))ᴴ * (A ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * (α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) =
        (αᴴ * A * α) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ) := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
        Matrix.one_mul]
    calc (α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * g * (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))ᴴ * (A ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))
        = (α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * g * ((α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))ᴴ *
            (A ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) * (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))) *
              (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))ᴴ := by
          simp only [Matrix.mul_assoc]; rw [u₁', Matrix.mul_one]
      _ = (α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * (g * ((αᴴ * A * α) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))) *
            (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))ᴴ := by rw [e₁]; simp only [Matrix.mul_assoc]
      _ = (α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * (((αᴴ * A * α) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * g) *
            (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))ᴴ := by rw [hg.1 _ hA']
      _ = ((α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * ((α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))ᴴ *
            (A ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * (α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)))) * g *
              (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))ᴴ := by rw [e₂]; simp only [Matrix.mul_assoc]
      _ = (A ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * ((α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * g *
            (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))ᴴ) := by
          simp only [← Matrix.mul_assoc]; rw [u₂, Matrix.one_mul]
  · have hT' : αᴴ * T * α ∈ regularAlg m laws := conj_intertwines (T := T) hu hu' hmul hT
    have r₁ := openedRight_conj hu hu' hmul hunit hc₁ T
    have r₂ := openedRight_conj hu hu' hmul hunit hc₂ T
    calc (α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * g * (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))ᴴ * openedRight m η D₁.c T
        = (α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * g * ((α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))ᴴ * openedRight m η D₁.c T *
            (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))) * (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))ᴴ := by
          simp only [Matrix.mul_assoc]; rw [u₁', Matrix.mul_one]
      _ = (α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * (g * openedRight m η D₁.c (αᴴ * T * α)) *
            (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))ᴴ := by rw [r₁]; simp only [Matrix.mul_assoc]
      _ = (α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * (openedRight m η D₂.c (αᴴ * T * α) * g) *
            (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))ᴴ := by rw [hg.2 _ hT']
      _ = ((α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * ((α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))ᴴ * openedRight m η D₂.c T *
            (α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)))) * g * (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))ᴴ := by
          rw [r₂]; simp only [Matrix.mul_assoc]
      _ = openedRight m η D₂.c T * ((α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * g *
            (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))ᴴ) := by
          simp only [← Matrix.mul_assoc]; rw [u₂, Matrix.one_mul]

end Bim

section Slot

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- The compressed slot action is unitary on both sides. -/
theorem slotAct_adj_mul (g : SlotPerm (F.slotCount sort)) : (R.α g)ᴴ * R.α g = 1 :=
  mul_eq_one_comm.mp (R.α_unitary g)

/-- **The compressed slot action is an automorphism of the compressed product** (Lemma 13.27). -/
theorem slotAct_mul_hom (g : SlotPerm (F.slotCount sort)) :
    R.α g * F.compMulOf sort R.ι = F.compMulOf sort R.ι * (R.α g ⊗ₖ R.α g) := by
  ext p ⟨a, b⟩
  have h := R.α_mul_hom g p a b
  rw [F.compMul_eq_compMulOf sort R.ι] at h
  rw [Matrix.mul_apply, h, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- **The compressed slot action fixes the unit.** -/
theorem slotAct_unit (g : SlotPerm (F.slotCount sort)) : R.α g * R.unitCol = R.unitCol := by
  ext i u
  have h := congrFun (R.α_unit g) i
  simp only [mulVec, dotProduct, CodeFamily.compUnit] at h
  simpa only [Matrix.mul_apply, CodeFamily.SlotResolution.unitCol, of_apply, mulVec, dotProduct] using h

/-- The slot exchange commutes with the projection onto the regular coordinates. -/
theorem slotExchange_range (g : SlotPerm (F.slotCount sort)) :
    F.slotExchange sort g * (R.ι * R.ιᴴ) = (R.ι * R.ιᴴ) * F.slotExchange sort g := by
  rw [R.range]; exact F.slotExchange_regular sort g

/-- The adjoint of the slot exchange commutes with the projection onto the regular coordinates. -/
theorem slotExchange_adj_range (g : SlotPerm (F.slotCount sort)) :
    (F.slotExchange sort g)ᴴ * (R.ι * R.ιᴴ) = (R.ι * R.ιᴴ) * (F.slotExchange sort g)ᴴ := by
  have h := congrArg conjTranspose (slotExchange_range R g)
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] at h
  simpa only [Matrix.mul_assoc] using h.symm

/-- **The compressed passages intertwine the slot action** (Lemma 13.27): `c (α_g ⊗ 1) = (1 ⊗ α_g) c`. -/
theorem slotAct_pass {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (g : SlotPerm (F.slotCount sort)) :
    F.compPass P sort R.ι * (R.α g ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ R.α g) * F.compPass P sort R.ι := by
  have key := CodeFamily.compress_passNatural (F.framePassage P sort) R.ι (F.slotExchange sort g) R.iso
    (F.slotExchange_cable P sort g) (slotExchange_range R g)
  rw [← R.α_def g] at key
  exact key

/-- **The slot action moves the positions of the points** (Lemma 13.27: `α_g` moves factor `i` to `g_s(i)`):
`α_g L_(e_c,i) α_gᴴ = L_(e_c,g(i))`. -/
theorem slotAct_position (g : SlotPerm (F.slotCount sort)) (c : F.Pt) (i : Fin (n + 2)) :
    R.α g * frobeniusLeftAction (F.compMulOf sort R.ι) (F.compSlotImage sort R c i) * (R.α g)ᴴ =
      frobeniusLeftAction (F.compMulOf sort R.ι) (F.compSlotImage sort R c (slotPerm sort g i)) := by
  rw [leftAction_conj (R.α_unitary g) (slotAct_mul_hom R g), R.compSlotImage_moves]

end Slot

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))

/-- **The slot conjugate** `(S_g ⊗ 1) M (S_g ⊗ 1)ᴴ` of a frame matrix. -/
abbrev slotConj (g : SlotPerm (F.slotCount sort)) {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb]
    [DecidableEq Yb] (M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ) :
    Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ :=
  (F.slotExchange sort g ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M * (F.slotExchange sort g ⊗ₖ (1 : Matrix Ya Ya ℂ))ᴴ

/-- **The compression of a slot conjugate is the conjugate of the compression by the slot action**:
`ιᴴ S_g M S_gᴴ ι = α_g (ιᴴ M ι) α_gᴴ`. -/
theorem cmp_slotConj (g : SlotPerm (F.slotCount sort)) {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya]
    [Fintype Yb] [DecidableEq Yb] (M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ) :
    FrameBank.cmp (R := R) (slotConj g M) = kronConj (R.α g) (FrameBank.cmp (R := R) M) := by
  have hl : R.ιᴴ * F.slotExchange sort g = R.α g * R.ιᴴ := by
    rw [R.α_def, Matrix.mul_assoc, Matrix.mul_assoc, slotExchange_range R g, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, R.iso, Matrix.one_mul]
  have hr : (F.slotExchange sort g)ᴴ * R.ι = R.ι * (R.α g)ᴴ := by
    have h := congrArg conjTranspose hl
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using h
  have hl' : R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) * (F.slotExchange sort g ⊗ₖ (1 : Matrix Yb Yb ℂ)) =
      (R.α g ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hl]
  have hr' : (F.slotExchange sort g ⊗ₖ (1 : Matrix Ya Ya ℂ))ᴴ * (R.ι ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
      (R.ι ⊗ₖ (1 : Matrix Ya Ya ℂ)) * (R.α g ⊗ₖ (1 : Matrix Ya Ya ℂ))ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, hr]
  unfold slotConj kronConj FrameBank.cmp
  calc R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) * ((F.slotExchange sort g ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M *
        (F.slotExchange sort g ⊗ₖ (1 : Matrix Ya Ya ℂ))ᴴ) * (R.ι ⊗ₖ (1 : Matrix Ya Ya ℂ))
      = (R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) * (F.slotExchange sort g ⊗ₖ (1 : Matrix Yb Yb ℂ))) * M *
          ((F.slotExchange sort g ⊗ₖ (1 : Matrix Ya Ya ℂ))ᴴ * (R.ι ⊗ₖ (1 : Matrix Ya Ya ℂ))) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hl', hr']; simp only [Matrix.mul_assoc]

variable {R}

/-- **The slot conjugate of a regular frame matrix is regular.** -/
theorem regular_slotConj (g : SlotPerm (F.slotCount sort)) {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya]
    [Fintype Yb] [DecidableEq Yb] {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    (hM : FrameBank.Regular (R := R) M) : FrameBank.Regular (R := R) (slotConj g M) := by
  unfold FrameBank.Regular at *
  have e1 : (F.slotExchange sort g ⊗ₖ (1 : Matrix Ya Ya ℂ))ᴴ * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
      ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ)) * (F.slotExchange sort g ⊗ₖ (1 : Matrix Ya Ya ℂ))ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      slotExchange_adj_range R g]
  have e2 : ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (F.slotExchange sort g ⊗ₖ (1 : Matrix Yb Yb ℂ)) =
      (F.slotExchange sort g ⊗ₖ (1 : Matrix Yb Yb ℂ)) * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, slotExchange_range R g]
  unfold slotConj
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ M, hM, ← Matrix.mul_assoc, ← e2]
  simp only [Matrix.mul_assoc]

/-- **The slot conjugate of a transport**: the map of opened words whose transport is the conjugate by `α_g` of a
bimodule matrix. -/
def slotConjHom (g : SlotPerm (F.slotCount sort)) {u v : Word L}
    {G : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ}
    (hG : OpenedCarrierData.IsBimMat (wordData R hV hp P pass u) (wordData R hV hp P pass v) G) :
    @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v :=
  InducedCategory.homMk ((wordIso R hV hp P pass u).hom ≫
    OpenedCarrierData.cmpHom (kronConj (R.α g) G)
      (isBimMat_conj (D₁ := wordData R hV hp P pass u) (D₂ := wordData R hV hp P pass v) (slotAct_adj_mul R g)
        (R.α_unitary g) (slotAct_mul_hom R g) (slotAct_unit R g) (slotAct_pass R (wordCar P u) g)
        (slotAct_pass R (wordCar P v) g) hG) ≫
    (wordIso R hV hp P pass v).inv)

/-- **The slot conjugate of an actual map is actual** (Lemmas 13.27 and 15.17): for a frame bank containing the slot
exchanges beside the words, the slot conjugate of the transport of an actual map is the transport of an actual map,
with the witness `(S_g ⊗ 1) M (S_g ⊗ 1)ᴴ`. -/
theorem frameAct_slotConj (B : FrameBank (sort := sort) (Y := Y) P) (g : SlotPerm (F.slotCount sort))
    (hS : ∀ u, (F.slotExchange sort g ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) ∈ B.mem u u)
    {u v : Word L} {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ} (hM : M ∈ B.mem u v)
    (rM : FrameBank.Regular (R := R) M)
    (hG : OpenedCarrierData.IsBimMat (wordData R hV hp P pass u) (wordData R hV hp P pass v)
      (FrameBank.cmp (R := R) M)) :
    slotConjHom hV hp P pass g hG ∈ (frameAct R hV hp P pass B).actual := by
  have hmem : slotConj g M ∈ B.mem u v := by
    have h := B.comp_mem (B.comp_mem (B.adjoint_mem (hS u)) hM) (hS v)
    rwa [← Matrix.mul_assoc] at h
  refine ⟨_, ⟨isBimMat_conj (D₁ := wordData R hV hp P pass u) (D₂ := wordData R hV hp P pass v)
      (slotAct_adj_mul R g) (R.α_unitary g) (slotAct_mul_hom R g) (slotAct_unit R g)
      (slotAct_pass R (wordCar P u) g) (slotAct_pass R (wordCar P v) g) hG, slotConj g M, hmem,
      regular_slotConj g rM, (cmp_slotConj R g M).symm⟩, ?_⟩
  change (wordIso R hV hp P pass u).inv ≫ ((wordIso R hV hp P pass u).hom ≫ _ ≫ (wordIso R hV hp P pass v).inv) ≫
    (wordIso R hV hp P pass v).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

end Frame

section Palette

open SymPlGH SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Opened Word
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr}
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  (D : PaletteFrameData Pal F Y) {n : ℕ} (sort : Fin (n + 2) → σ)
  (cross : ∀ s t, F.cross s t ∈ Pal.currentCodeMapBank
    (Fin.append (shores (D.codeWord s)) (shores (D.codeWord t)))
    (Fin.append (shores (D.codeWord t)) (shores (D.codeWord s)))
    (Fin.append (currents (D.codeWord s)) (currents (D.codeWord t)))
    (Fin.append (currents (D.codeWord t)) (currents (D.codeWord s)))
    (orderedProductChart (D.codeChart s) (D.codeChart t)) (orderedProductChart (D.codeChart t) (D.codeChart s)))

include cross in
/-- **The slot exchanges beside a word are members** of the exact bank of the palette Section 13, when the
crossings of the codes are members. -/
theorem PaletteFrameData.bank_slotExchange (g : SlotPerm (F.slotCount sort)) (u : Word L) :
    (F.slotExchange sort g ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) ∈ D.bank sort u u :=
  Pal.currentCodeMapBank_parallel (palette_slotExchange F D.codeWord D.codeChart D.codeIso D.codeWire cross sort g)
    (D.pal_wire u)

variable {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) {P : ∀ a, F.Carrier (Y a)}
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))
  (adj : Pal.AdjointClosed) (hP : D.SlotPassesBank P) (fin : D.RaysFinite sort)

end Palette

end SymPlGH.Evaluation.Odd.Fine
