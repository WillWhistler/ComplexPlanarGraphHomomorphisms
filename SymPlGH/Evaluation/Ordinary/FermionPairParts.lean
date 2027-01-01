module

public import SymPlGH.Evaluation.Ordinary.FermionJ0Fibre
public import SymPlGH.Evaluation.Ordinary.FibreLeftAct

/-!
# The product of the fibre over the pairs by the exponents

Lemma 17.16 (the summand `Hom(a, X ⊗ f^s ⊗ b)` has degree `s`, and `J(α ⊗ β)` has degree `s + t`).

A vector of the fibre over the pairs at `(a, b)` has two parts, of the exponents `0` and `1` of the right label
(`pairMk`). A product `μ : N ⊗ N → N` multiplies two vectors at `(b, b)` part by part (`pair_leftMul_part`): the
fermion of the part of exponent `s` of the first factor is moved through the second factor, and the regular product
is taken. On vectors with one part each the product has one part, of the sum of the exponents
(`pair_leftMul_ee`, `pair_leftMul_eo`, `pair_leftMul_oe`, `pair_leftMul_oo`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Kronecker

namespace RegularFermionFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFermionFibre F J₀)

/-- **A vector of the fibre over the pairs from its two parts**, of the exponents `0` and `1`. -/
def pairMk {W : Word L} {a b : J₀} (x₀ : R.Idx W (a, false) (b, false) → ℂ) (x₁ : R.Idx W (a, false) (b, true) → ℂ) :
    R.fermionIdx W a b → ℂ
  | ⟨false, i⟩ => x₀ i
  | ⟨true, i⟩ => x₁ i

/-- A vector on the fermionic fibre is assembled from its even and odd parts. -/
theorem pairMk_parts {W : Word L} {a b : J₀} (x : R.fermionIdx W a b → ℂ) :
    R.pairMk (fun i => x ⟨false, i⟩) (fun i => x ⟨true, i⟩) = x := by
  funext ⟨s, i⟩
  cases s <;> rfl

/-- Assembling from parts is additive. -/
theorem pairMk_add {W : Word L} {a b : J₀} (x₀ y₀ : R.Idx W (a, false) (b, false) → ℂ)
    (x₁ y₁ : R.Idx W (a, false) (b, true) → ℂ) : R.pairMk (x₀ + y₀) (x₁ + y₁) = R.pairMk x₀ x₁ + R.pairMk y₀ y₁ := by
  funext ⟨s, i⟩
  cases s <;> rfl
/-- Assembling from zero parts gives zero. -/
theorem pairMk_zero {W : Word L} {a b : J₀} :
    R.pairMk (0 : R.Idx W (a, false) (b, false) → ℂ) (0 : R.Idx W (a, false) (b, true) → ℂ) = 0 := by
  funext ⟨s, i⟩
  cases s <;> rfl


/-- Assembling from an even part commutes with linear combinations. -/
theorem pairMk_sum_smul_left {W : Word L} {a b : J₀} {κ : Type} (s : Finset κ) (c : κ → ℂ)
    (x₀ : κ → R.Idx W (a, false) (b, false) → ℂ) :
    R.pairMk (∑ k ∈ s, c k • x₀ k) 0 = ∑ k ∈ s, c k • R.pairMk (x₀ k) 0 := by
  funext ⟨t, i⟩
  cases t <;> simp [pairMk, Finset.sum_apply]

/-- Assembling from an odd part commutes with linear combinations. -/
theorem pairMk_sum_smul_right {W : Word L} {a b : J₀} {κ : Type} (s : Finset κ) (c : κ → ℂ)
    (x₁ : κ → R.Idx W (a, false) (b, true) → ℂ) :
    R.pairMk 0 (∑ k ∈ s, c k • x₁ k) = ∑ k ∈ s, c k • R.pairMk 0 (x₁ k) := by
  funext ⟨t, i⟩
  cases t <;> simp [pairMk, Finset.sum_apply]

/-- Assembling from a negated odd part is negation. -/
theorem pairMk_neg_right {W : Word L} {a b : J₀} (x₁ : R.Idx W (a, false) (b, true) → ℂ) :
    R.pairMk 0 (-x₁) = -R.pairMk (0 : R.Idx W (a, false) (b, false) → ℂ) x₁ := by
  funext ⟨t, i⟩
  cases t <;> simp [pairMk]

/-- The inner product of two vectors is the sum of the inner products of their parts. -/
theorem dot_pairMk {W : Word L} {a b : J₀} (x₀ y₀ : R.Idx W (a, false) (b, false) → ℂ)
    (x₁ y₁ : R.Idx W (a, false) (b, true) → ℂ) :
    star (R.pairMk x₀ x₁) ⬝ᵥ R.pairMk y₀ y₁ = star x₀ ⬝ᵥ y₀ + star x₁ ⬝ᵥ y₁ := by
  simp only [dotProduct, Fintype.sum_sigma, Fintype.sum_bool, Pi.star_apply, pairMk]
  ring

variable {N : Word L} (μ : F.homSpan (.tensor N N) N)

/-- **The product of the fibre over the pairs part by part.** -/
theorem pair_leftMul_part {b : J₀} (x y : R.fermionIdx N b b → ℂ) (u : Bool) :
    (fun o => (R.pairFibre.leftMul μ x b y) ⟨u, o⟩) =
      R.map μ (b, false) (b, u) *ᵥ ∑ s : Bool, R.J N N (b, false) (b, u) *ᵥ
        relTensorVec (I₁ := fun bs => R.Idx N (b, false) bs) (I₂ := fun bs => R.Idx N bs (b, u))
          (b, s) (fun i => x ⟨s, i⟩) (fun j => (R.moveBy N b (b, s) *ᵥ y) ⟨u, j⟩) := by
  have h := R.fermionMap_mulVec μ b b (R.fermionJ N N b b *ᵥ relTensorVec b x y) u
  refine h.trans ?_
  rw [R.fermionJ_mulVec']

/-- The even part of an assembled vector is the given even part. -/
theorem pairMk_false {W : Word L} {a b : J₀} (x₀ : R.Idx W (a, false) (b, false) → ℂ)
    (x₁ : R.Idx W (a, false) (b, true) → ℂ) : (fun i => R.pairMk x₀ x₁ ⟨false, i⟩) = x₀ := rfl

/-- The odd part of an assembled vector is the given odd part. -/
theorem pairMk_true {W : Word L} {a b : J₀} (x₀ : R.Idx W (a, false) (b, false) → ℂ)
    (x₁ : R.Idx W (a, false) (b, true) → ℂ) : (fun i => R.pairMk x₀ x₁ ⟨true, i⟩) = x₁ := rfl

/-- The even entries of an assembled vector. -/
theorem pairMk_apply_false {W : Word L} {a b : J₀} (x₀ : R.Idx W (a, false) (b, false) → ℂ)
    (x₁ : R.Idx W (a, false) (b, true) → ℂ) (i : R.Idx W (a, false) (b, false)) :
    R.pairMk x₀ x₁ ⟨false, i⟩ = x₀ i := rfl

/-- The odd entries of an assembled vector. -/
theorem pairMk_apply_true {W : Word L} {a b : J₀} (x₀ : R.Idx W (a, false) (b, false) → ℂ)
    (x₁ : R.Idx W (a, false) (b, true) → ℂ) (i : R.Idx W (a, false) (b, true)) :
    R.pairMk x₀ x₁ ⟨true, i⟩ = x₁ i := rfl

/-- The constant zero function is zero. -/
theorem fun_zero {ι : Type} : (fun _ : ι => (0 : ℂ)) = 0 := rfl

/-- The even part of the move block applied to `y` is the move applied to the odd part of `y`. -/
theorem moveBlock_false' (b : J₀) (y : R.fermionIdx N b b → ℂ) :
    (fun j => (R.moveBlock N b b *ᵥ y) ⟨false, j⟩) = R.move N (b, false) (b, true) *ᵥ fun i => y ⟨true, i⟩ :=
  funext fun j => R.moveBlock_mulVec_false N b b y j

/-- The odd part of the move block applied to `y` is the move applied to the even part of `y`. -/
theorem moveBlock_true' (b : J₀) (y : R.fermionIdx N b b → ℂ) :
    (fun j => (R.moveBlock N b b *ᵥ y) ⟨true, j⟩) = R.move N (b, false) (b, false) *ᵥ fun i => y ⟨false, i⟩ :=
  funext fun j => R.moveBlock_mulVec_true N b b y j

/-- Moving by an even exponent leaves each part unchanged. -/
theorem moveBy_false' (b : J₀) (y : R.fermionIdx N b b → ℂ) (u : Bool) :
    (fun j => (R.moveBy N b (b, false) *ᵥ y) ⟨u, j⟩) = fun j => y ⟨u, j⟩ := by
  simp only [moveBy, one_mulVec]

/-- Moving by an odd exponent acts on each part through the move block. -/
theorem moveBy_true' (b : J₀) (y : R.fermionIdx N b b → ℂ) (u : Bool) :
    (fun j => (R.moveBy N b (b, true) *ᵥ y) ⟨u, j⟩) = fun j => (R.moveBlock N b b *ᵥ y) ⟨u, j⟩ := rfl

/-- Left multiplication of two even parts on the fibre over pairs gives an even part. -/
theorem pair_leftMul_ee {b : J₀} (x₀ y₀ : R.Idx N (b, false) (b, false) → ℂ) :
    R.pairFibre.leftMul μ (R.pairMk x₀ 0) b (R.pairMk y₀ 0) =
      R.pairMk (R.map μ (b, false) (b, false) *ᵥ (R.J N N (b, false) (b, false) *ᵥ
        relTensorVec (I₁ := fun bs => R.Idx N (b, false) bs) (I₂ := fun bs => R.Idx N bs (b, false)) (b, false) x₀ y₀))
        0 := by
  funext ⟨u, o⟩
  have h := congrFun (R.pair_leftMul_part μ (R.pairMk x₀ 0) (R.pairMk y₀ 0) u) o
  refine h.trans ?_
  cases u <;>
    simp only [Fintype.sum_bool, R.moveBy_false', R.moveBy_true', R.moveBlock_false', R.moveBlock_true', pairMk_false,
      pairMk_true, pairMk_apply_false, pairMk_apply_true, relTensorVec_zero_left, relTensorVec_zero_right, mulVec_zero,
      add_zero, zero_add, Pi.zero_apply, fun_zero, mulVec_zero, relTensorVec_zero_left,
      relTensorVec_zero_right]

/-- Left multiplication of an even part by an odd part gives an odd part. -/
theorem pair_leftMul_eo {b : J₀} (x₀ : R.Idx N (b, false) (b, false) → ℂ) (y₁ : R.Idx N (b, false) (b, true) → ℂ) :
    R.pairFibre.leftMul μ (R.pairMk x₀ 0) b (R.pairMk 0 y₁) =
      R.pairMk 0 (R.map μ (b, false) (b, true) *ᵥ (R.J N N (b, false) (b, true) *ᵥ
        relTensorVec (I₁ := fun bs => R.Idx N (b, false) bs) (I₂ := fun bs => R.Idx N bs (b, true)) (b, false)
          x₀ y₁)) := by
  funext ⟨u, o⟩
  have h := congrFun (R.pair_leftMul_part μ (R.pairMk x₀ 0) (R.pairMk 0 y₁) u) o
  refine h.trans ?_
  cases u <;>
    simp only [Fintype.sum_bool, R.moveBy_false', R.moveBy_true', R.moveBlock_false', R.moveBlock_true', pairMk_false,
      pairMk_true, pairMk_apply_false, pairMk_apply_true, relTensorVec_zero_left, relTensorVec_zero_right, mulVec_zero,
      add_zero, zero_add, Pi.zero_apply, fun_zero, mulVec_zero, relTensorVec_zero_left,
      relTensorVec_zero_right]

/-- Left multiplication of an odd part by an even part gives an odd part. -/
theorem pair_leftMul_oe {b : J₀} (x₁ : R.Idx N (b, false) (b, true) → ℂ) (y₀ : R.Idx N (b, false) (b, false) → ℂ) :
    R.pairFibre.leftMul μ (R.pairMk 0 x₁) b (R.pairMk y₀ 0) =
      R.pairMk 0 (R.map μ (b, false) (b, true) *ᵥ (R.J N N (b, false) (b, true) *ᵥ
        relTensorVec (I₁ := fun bs => R.Idx N (b, false) bs) (I₂ := fun bs => R.Idx N bs (b, true)) (b, true) x₁
          (R.move N (b, false) (b, false) *ᵥ y₀))) := by
  funext ⟨u, o⟩
  have h := congrFun (R.pair_leftMul_part μ (R.pairMk 0 x₁) (R.pairMk y₀ 0) u) o
  refine h.trans ?_
  cases u <;>
    simp only [Fintype.sum_bool, R.moveBy_false', R.moveBy_true', R.moveBlock_false', R.moveBlock_true', pairMk_false,
      pairMk_true, pairMk_apply_false, pairMk_apply_true, relTensorVec_zero_left, relTensorVec_zero_right, mulVec_zero,
      add_zero, zero_add, Pi.zero_apply, fun_zero, mulVec_zero, relTensorVec_zero_left,
      relTensorVec_zero_right]

/-- Left multiplication of two odd parts gives an even part. -/
theorem pair_leftMul_oo {b : J₀} (x₁ y₁ : R.Idx N (b, false) (b, true) → ℂ) :
    R.pairFibre.leftMul μ (R.pairMk 0 x₁) b (R.pairMk 0 y₁) =
      R.pairMk (R.map μ (b, false) (b, false) *ᵥ (R.J N N (b, false) (b, false) *ᵥ
        relTensorVec (I₁ := fun bs => R.Idx N (b, false) bs) (I₂ := fun bs => R.Idx N bs (b, false)) (b, true) x₁
          (R.move N (b, false) (b, true) *ᵥ y₁))) 0 := by
  funext ⟨u, o⟩
  have h := congrFun (R.pair_leftMul_part μ (R.pairMk 0 x₁) (R.pairMk 0 y₁) u) o
  refine h.trans ?_
  cases u <;>
    simp only [Fintype.sum_bool, R.moveBy_false', R.moveBy_true', R.moveBlock_false', R.moveBlock_true', pairMk_false,
      pairMk_true, pairMk_apply_false, pairMk_apply_true, relTensorVec_zero_left, relTensorVec_zero_right, mulVec_zero,
      add_zero, zero_add, Pi.zero_apply, fun_zero, mulVec_zero, relTensorVec_zero_left,
      relTensorVec_zero_right]

end RegularFermionFibre

end SymPlGH.Evaluation.Ordinary
