module

public import SymPlGH.Algebra.SuperPoly.NeutralData

/-!
# Graded reindexing of tensors along a bijection of positions

Lemma 15.24 (the graded place permutations, and the
placements of the spanning family).

`permVecE p e` carries a tensor on the positions `Fin m` to the positions `Fin n` along a bijection
`e : Fin m ≃ Fin n`, with the Koszul sign of the parities `p` of the pairs whose order `e` reverses; on a
permutation it is `permVec` (`permVecE_perm`). It composes along `Equiv.trans` (`permVecE_trans`), is
unsigned on order-preserving bijections (`permVecE_apply_of_strictMono`), commutes with the class
parity signs (`classParitySign_permVecE`) and with tensor products (`tensorVec_permVecE`), and carries
supported and even tensors to supported and even tensors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.SuperPoly

open Equiv

variable {C : Type} [Fintype C] [LinearOrder C] {W : Type} [Fintype W] [DecidableEq W]
  {cls : W → C} {p : W → ZMod 2}

/-- The Koszul exponent of a bijection of positions: `∑ d_a d_b` over the pairs `a < b` with
`e b < e a`. -/
def invSumE {m n : ℕ} (e : Fin m ≃ Fin n) (d : Fin m → ZMod 2) : ZMod 2 :=
  ∑ a, ∑ b, if a < b ∧ e b < e a then d a * d b else 0

variable (p) in
/-- **The graded reindexing of tensors** along a bijection of positions: the factor at position `a`
moves to `e a`, with the Koszul sign of the parities `p`. -/
def permVecE {m n : ℕ} (e : Fin m ≃ Fin n) : ((Fin m → W) → ℂ) →ₗ[ℂ] ((Fin n → W) → ℂ) where
  toFun x w := bitSign (invSumE e fun a => p (w (e a))) * x (fun a => w (e a))
  map_add' x y := by funext w; simp only [Pi.add_apply, mul_add]
  map_smul' c x := by funext w; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The graded reindexing along a bijection `e` evaluates at `w` to the Koszul sign of `e` times
    the value of the tensor at `w ∘ e`. -/
theorem permVecE_apply {m n : ℕ} (e : Fin m ≃ Fin n) (x : (Fin m → W) → ℂ) (w : Fin n → W) :
    permVecE p e x w = bitSign (invSumE e fun a => p (w (e a))) * x (fun a => w (e a)) := rfl

/-- Graded reindexing along a permutation is the graded permutation action. -/
theorem permVecE_perm {n : ℕ} (σ : Perm (Fin n)) (x : (Fin n → W) → ℂ) :
    permVecE p σ x = permVec p σ x := rfl

/-- If `Fin m` and `Fin n` are in bijection then `m = n`. -/
theorem eq_of_finEquiv {m n : ℕ} (e : Fin m ≃ Fin n) : m = n := by
  simpa using Fintype.card_congr e

/-- Graded reindexing is functorial: reindexing along `e₁` and then `e₂` is reindexing along their
    composite. -/
theorem permVecE_trans {k m n : ℕ} (e₁ : Fin k ≃ Fin m) (e₂ : Fin m ≃ Fin n) (x : (Fin k → W) → ℂ) :
    permVecE p e₂ (permVecE p e₁ x) = permVecE p (e₁.trans e₂) x := by
  obtain rfl := eq_of_finEquiv e₁
  obtain rfl := eq_of_finEquiv e₂
  have h := permVec_mul (p := p) e₂ e₁ x
  rw [Perm.mul_def] at h
  exact h

/-- A strictly monotone reindexing has zero inversion parity. -/
theorem invSumE_of_strictMono {m n : ℕ} {e : Fin m ≃ Fin n} (he : StrictMono e) (d : Fin m → ZMod 2) :
    invSumE e d = 0 := by
  unfold invSumE
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  rw [ite_eq_right_iff]
  rintro ⟨hab, hba⟩
  exact absurd (he hab) (lt_asymm hba)

/-- Graded reindexing along an order-preserving bijection introduces no sign. -/
theorem permVecE_apply_of_strictMono {m n : ℕ} {e : Fin m ≃ Fin n} (he : StrictMono e)
    (x : (Fin m → W) → ℂ) (w : Fin n → W) : permVecE p e x w = x (fun a => w (e a)) := by
  rw [permVecE_apply, invSumE_of_strictMono he, bitSign_zero, one_mul]

/-- The cast bijection between `Fin m` and `Fin n` for `m = n` is order preserving. -/
theorem strictMono_finCongr {m n : ℕ} (h : m = n) : StrictMono (finCongr h) :=
  fun _ _ hab => by simpa using hab

/-- Graded reindexing along the identity is the identity. -/
theorem permVecE_refl {n : ℕ} (x : (Fin n → W) → ℂ) : permVecE p (Equiv.refl (Fin n)) x = x := by
  funext w
  rw [permVecE_apply_of_strictMono (fun _ _ h => h)]
  rfl

/-- Reindexing a tuple by an equivalence does not change its colour parity count. -/
theorem parZ_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (w : Fin n → W) (c : C) :
    parZ cls p (fun a => w (e a)) c = parZ cls p w c := by
  unfold parZ
  exact e.sum_comp (fun i => if cls (w i) = c then p (w i) else 0)

/-- Graded reindexing commutes with the class parity sign. -/
theorem classParitySign_permVecE {m n : ℕ} (e : Fin m ≃ Fin n) (T : Finset C) (x : (Fin m → W) → ℂ) :
    classParitySign cls p T (permVecE p e x) = permVecE p e (classParitySign cls p T x) := by
  funext w
  simp only [classParitySign, permVecE_apply, parZ_comp_equiv]
  ring

/-- Graded reindexing of a supported tensor is supported on the reindexed class sequence. -/
theorem supported_permVecE {m n : ℕ} {col : Fin m → C} {x : (Fin m → W) → ℂ}
    (hx : Supported cls col x) (e : Fin m ≃ Fin n) :
    Supported cls (fun i => col (e.symm i)) (permVecE p e x) := by
  intro w hw
  rw [permVecE_apply] at hw
  have h := hx _ (right_ne_zero_of_mul hw)
  funext i
  have := congrFun h (e.symm i)
  simpa using this

/-- The bijection of a concatenation acting by `e₁` on the first and by `e₂` on the second part. -/
def sumEquivE {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    Fin (m₁ + m₂) ≃ Fin (n₁ + n₂) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans finSumFinEquiv)

/-- The sum of two equivalences maps a left index to the left image. -/
theorem sumEquivE_castAdd {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) (i : Fin m₁) :
    sumEquivE e₁ e₂ (Fin.castAdd m₂ i) = Fin.castAdd n₂ (e₁ i) := by
  simp [sumEquivE]

/-- The sum of two equivalences maps a right index to the right image. -/
theorem sumEquivE_natAdd {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) (j : Fin m₂) :
    sumEquivE e₁ e₂ (Fin.natAdd m₁ j) = Fin.natAdd n₁ (e₂ j) := by
  simp [sumEquivE]

/-- The tensor product of reindexed tensors is the reindexing of the tensor product by the sum
    equivalence. -/
theorem tensorVec_permVecE {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂)
    (x : (Fin m₁ → W) → ℂ) (y : (Fin m₂ → W) → ℂ) :
    tensorVec (permVecE p e₁ x) (permVecE p e₂ y) = permVecE p (sumEquivE e₁ e₂) (tensorVec x y) := by
  obtain rfl := eq_of_finEquiv e₁
  obtain rfl := eq_of_finEquiv e₂
  exact tensorVec_permVec (p := p) e₁ e₂ x y

end SymPlGH.Algebra.SuperPoly
