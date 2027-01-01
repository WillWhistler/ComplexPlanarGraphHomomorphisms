module

public import SymPlGH.Even.Support.ShoreOpening

/-!
# The opening of words from the opening of letters

See Theorem 42.2 and Lemma 13.19.

The opening of the letters (`LetterOpening`): the frame `K`, the passage `pass b : K M_b → M_b K` of the frame
through every letter, unitary and native, and the copy projections `theta b i` on `K M_b` (the opened right
action at the copy `i` of the unit), natural for the left multiplications of the frame (a subspace `left` of
operators on `K`), with the passage carrying the left multiplications and the copy projections to sums of
operators `B ⊗ ℓ`, `ℓ` a left multiplication.

On a word `K (M_{b₁} ⋯ M_{bₖ})` the copy projection of the factor `a` is that of `M_{b_a}` carried through the
passage of the frame through the factors before it (`LetterOpening.wordTheta`). They are native projections
resolving the identity at each factor (`wordTheta_mem`, `wordTheta_herm`, `wordTheta_mul`, `wordTheta_sum`), they
commute with the left multiplications (`wordTheta_left`), and the copy projections of different factors
commute (`wordTheta_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted Matrix NativeObject
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- **The operators `B ⊗ ℓ`** on `Y ⊗ K` with `ℓ` in a subspace `L` of operators on `K`, and their span. -/
def leftTensor (Y : Type) [Fintype Y] [DecidableEq Y] {KX : Type} [Fintype KX] [DecidableEq KX]
    (L : Submodule ℂ (Matrix KX KX ℂ)) : Submodule ℂ (Matrix (Y × KX) (Y × KX) ℂ) :=
  Submodule.span ℂ {T | ∃ (B : Matrix Y Y ℂ) (ℓ : Matrix KX KX ℂ), ℓ ∈ L ∧ T = B ⊗ₖ ℓ}

section Algebra

set_option linter.unusedSectionVars false

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- The product of isometries is an isometry. -/
theorem iso_mul {X : Matrix A B ℂ} {Y : Matrix B C ℂ} (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) :
    (X * Y)ᴴ * (X * Y) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hX, Matrix.one_mul, hY]

/-- The product of coisometries is a coisometry. -/
theorem coiso_mul {X : Matrix A B ℂ} {Y : Matrix B C ℂ} (hX : X * Xᴴ = 1) (hY : Y * Yᴴ = 1) :
    (X * Y) * (X * Y)ᴴ = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Y, hY, Matrix.one_mul, hX]

/-- An isometry tensor the identity is an isometry. -/
theorem kron_one_iso {X : Matrix A B ℂ} (hX : Xᴴ * X = 1) :
    (X ⊗ₖ (1 : Matrix C C ℂ))ᴴ * (X ⊗ₖ (1 : Matrix C C ℂ)) = (1 : Matrix (B × C) (B × C) ℂ) := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, hX, Matrix.one_mul,
    Matrix.one_kronecker_one]

/-- A coisometry tensor the identity is a coisometry. -/
theorem kron_one_coiso {X : Matrix A B ℂ} (hX : X * Xᴴ = 1) :
    (X ⊗ₖ (1 : Matrix C C ℂ)) * (X ⊗ₖ (1 : Matrix C C ℂ))ᴴ = (1 : Matrix (A × C) (A × C) ℂ) := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, hX, Matrix.one_mul,
    Matrix.one_kronecker_one]

/-- The identity tensor an isometry is an isometry. -/
theorem one_kron_iso {X : Matrix A B ℂ} (hX : Xᴴ * X = 1) :
    ((1 : Matrix C C ℂ) ⊗ₖ X)ᴴ * ((1 : Matrix C C ℂ) ⊗ₖ X) = (1 : Matrix (C × B) (C × B) ℂ) := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, hX, Matrix.one_mul,
    Matrix.one_kronecker_one]

/-- The identity tensor a coisometry is a coisometry. -/
theorem one_kron_coiso {X : Matrix A B ℂ} (hX : X * Xᴴ = 1) :
    ((1 : Matrix C C ℂ) ⊗ₖ X) * ((1 : Matrix C C ℂ) ⊗ₖ X)ᴴ = (1 : Matrix (C × A) (C × A) ℂ) := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, hX, Matrix.one_mul,
    Matrix.one_kronecker_one]

/-- Conjugation by a coisometry is multiplicative. -/
theorem conj_mul_conj (S : Matrix A B ℂ) (hS : S * Sᴴ = 1) (X Y : Matrix A A ℂ) :
    Sᴴ * X * S * (Sᴴ * Y * S) = Sᴴ * (X * Y) * S := by
  calc Sᴴ * X * S * (Sᴴ * Y * S) = Sᴴ * X * (S * Sᴴ) * Y * S := by simp only [Matrix.mul_assoc]
    _ = Sᴴ * (X * Y) * S := by rw [hS, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Conjugation by an isometry is multiplicative. -/
theorem conj_mul_conj' (S : Matrix A B ℂ) (hS : Sᴴ * S = 1) (X Y : Matrix B B ℂ) :
    S * X * Sᴴ * (S * Y * Sᴴ) = S * (X * Y) * Sᴴ := by
  have h := conj_mul_conj Sᴴ (by rw [conjTranspose_conjTranspose]; exact hS) X Y
  rwa [conjTranspose_conjTranspose] at h

/-- The product of two `1 ⊗ X` is `1 ⊗ (X * Y)`. -/
theorem one_kronecker_mul_one_kronecker {D : Type} [Fintype D] (X : Matrix B C ℂ) (Y : Matrix C D ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ X) * ((1 : Matrix A A ℂ) ⊗ₖ Y) = (1 : Matrix A A ℂ) ⊗ₖ (X * Y) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- The product of two `X ⊗ 1` is `(X * Y) ⊗ 1`. -/
theorem kronecker_one_mul_kronecker_one {D : Type} [Fintype D] (X : Matrix A B ℂ) (Y : Matrix B D ℂ) :
    (X ⊗ₖ (1 : Matrix C C ℂ)) * (Y ⊗ₖ (1 : Matrix C C ℂ)) = (X * Y) ⊗ₖ (1 : Matrix C C ℂ) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- A sum of `1 ⊗ f i` is `1 ⊗` the sum. -/
theorem one_kronecker_sum {ι : Type} (s : Finset ι) (f : ι → Matrix B B ℂ) :
    ∑ i ∈ s, (1 : Matrix A A ℂ) ⊗ₖ f i = (1 : Matrix A A ℂ) ⊗ₖ ∑ i ∈ s, f i := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

/-- A sum of `f i ⊗ 1` is the sum `⊗ 1`. -/
theorem sum_kronecker_one {ι : Type} (s : Finset ι) (f : ι → Matrix A A ℂ) :
    ∑ i ∈ s, f i ⊗ₖ (1 : Matrix B B ℂ) = (∑ i ∈ s, f i) ⊗ₖ (1 : Matrix B B ℂ) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

/-- Conjugating a commutation by a unitary. -/
theorem conj_comm_of {S : Matrix A B ℂ} (hS : S * Sᴴ = 1) (hS' : Sᴴ * S = 1) {Y : Matrix A A ℂ}
    {L : Matrix B B ℂ} (h : Y * (S * L * Sᴴ) = (S * L * Sᴴ) * Y) : Sᴴ * Y * S * L = L * (Sᴴ * Y * S) := by
  have hL : L = Sᴴ * (S * L * Sᴴ) * S := by
    calc L = (Sᴴ * S) * L * (Sᴴ * S) := by rw [hS', Matrix.one_mul, Matrix.mul_one]
      _ = Sᴴ * (S * L * Sᴴ) * S := by simp only [Matrix.mul_assoc]
  calc Sᴴ * Y * S * L = Sᴴ * Y * S * (Sᴴ * (S * L * Sᴴ) * S) := by rw [← hL]
    _ = Sᴴ * (Y * (S * L * Sᴴ)) * S := conj_mul_conj S hS Y _
    _ = Sᴴ * ((S * L * Sᴴ) * Y) * S := by rw [h]
    _ = Sᴴ * (S * L * Sᴴ) * S * (Sᴴ * Y * S) := (conj_mul_conj S hS _ Y).symm
    _ = L * (Sᴴ * Y * S) := by rw [← hL]

end Algebra

/-- **The opening of the letters** (Theorem 42.2 and Lemma 13.19): the frame with its normalized unit, the passage
of the frame through every letter, and the copy projections of the opened letters. -/
structure LetterOpening (Mi : MirrorData R) {β : Type} (M : β → NativeObject R) where
  K : NativeObject R
  r : ℕ
  unit : Matrix K.X (unitObj R).X ℂ
  unit_mem : unit ∈ (unitObj R).Hom K
  unit_iso : unitᴴ * unit = 1
  /-- The left multiplications of the frame. -/
  left : Submodule ℂ (Matrix K.X K.X ℂ)
  /-- The passage of the frame through the letter `b`. -/
  pass : ∀ b, Matrix ((M b).X × K.X) (K.X × (M b).X) ℂ
  pass_mem : ∀ b, pass b ∈ (K.tensor (M b)).Hom ((M b).tensor K)
  pass_iso : ∀ b, (pass b)ᴴ * pass b = 1
  pass_coiso : ∀ b, pass b * (pass b)ᴴ = 1
  /-- The passage carries a left multiplication to a sum of operators `B ⊗ ℓ`. -/
  pass_left : ∀ b, ∀ ℓ ∈ left,
    pass b * (ℓ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * (pass b)ᴴ ∈ leftTensor (M b).X left
  /-- The copy projection of the opened letter `b` at the copy `i`. -/
  theta : ∀ b, Fin r → Matrix (K.X × (M b).X) (K.X × (M b).X) ℂ
  theta_mem : ∀ b i, theta b i ∈ (K.tensor (M b)).Hom (K.tensor (M b))
  theta_herm : ∀ b i, (theta b i)ᴴ = theta b i
  theta_mul : ∀ b i j, theta b i * theta b j = if i = j then theta b i else 0
  theta_sum : ∀ b, ∑ i, theta b i = 1
  /-- The copy projections commute with the left multiplications. -/
  theta_left : ∀ b i, ∀ ℓ ∈ left,
    theta b i * (ℓ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) = (ℓ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * theta b i
  /-- The passage carries the copy projections to sums of operators `B ⊗ ℓ`. -/
  theta_carried : ∀ b i, pass b * theta b i * (pass b)ᴴ ∈ leftTensor (M b).X left

namespace LetterOpening

variable {Mi : MirrorData R} {β : Type} {M : β → NativeObject R} (O : LetterOpening Mi M)

/-- **The passage of the frame through the first letter of a word**: `K (M_b W) → M_b (K W)`. -/
def shift (b : β) (w : List β) :
    Matrix ((M b).tensor (O.K.tensor (wordObj M w))).X (O.K.tensor ((M b).tensor (wordObj M w))).X ℂ :=
  assocMat (M b) O.K (wordObj M w) * (O.pass b ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) *
    (assocMat O.K (M b) (wordObj M w))ᴴ

/-- The shift is a native map. -/
theorem shift_mem (b : β) (w : List β) :
    O.shift b w ∈ (O.K.tensor ((M b).tensor (wordObj M w))).Hom ((M b).tensor (O.K.tensor (wordObj M w))) :=
  comp_mem (adjoint_mem Mi (assocMat_mem O.K (M b) (wordObj M w)))
    (comp_mem (tensor_mem (O.pass_mem b) (wordObj M w).one_mem) (assocMat_mem (M b) O.K (wordObj M w)))

/-- The shift is an isometry. -/
theorem shift_iso (b : β) (w : List β) : (O.shift b w)ᴴ * O.shift b w = 1 :=
  iso_mul (iso_mul (assocMat_iso _ _ _) (kron_one_iso (O.pass_iso b)))
    (by rw [conjTranspose_conjTranspose]; exact assocMat_coiso _ _ _)

/-- The shift is a coisometry. -/
theorem shift_coiso (b : β) (w : List β) : O.shift b w * (O.shift b w)ᴴ = 1 :=
  coiso_mul (coiso_mul (assocMat_coiso _ _ _) (kron_one_coiso (O.pass_coiso b)))
    (by rw [conjTranspose_conjTranspose]; exact assocMat_iso _ _ _)

/-- **The copy projection of a factor of a word** (Lemma 13.19): the copy projection of its letter carried
through the passage of the frame through the factors before it. -/
def wordTheta : (w : List β) → ℕ → Fin O.r → Matrix (O.K.tensor (wordObj M w)).X (O.K.tensor (wordObj M w)).X ℂ
  | [], _, _ => 1
  | b :: w, 0, i => assocMat O.K (M b) (wordObj M w) *
      (O.theta b i ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) * (assocMat O.K (M b) (wordObj M w))ᴴ
  | b :: w, a + 1, i => (O.shift b w)ᴴ * ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ wordTheta w a i) * O.shift b w

/-- The opened idempotent of a word at its first letter, in closed form. -/
theorem wordTheta_zero (b : β) (w : List β) (i : Fin O.r) :
    O.wordTheta (b :: w) 0 i = assocMat O.K (M b) (wordObj M w) *
      (O.theta b i ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) * (assocMat O.K (M b) (wordObj M w))ᴴ := rfl

/-- The opened idempotent of a word at a later letter, in closed form. -/
theorem wordTheta_succ (b : β) (w : List β) (a : ℕ) (i : Fin O.r) :
    O.wordTheta (b :: w) (a + 1) i =
      (O.shift b w)ᴴ * ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ O.wordTheta w a i) * O.shift b w := rfl

/-- The opened idempotents of a word are native maps. -/
theorem wordTheta_mem : ∀ (w : List β) (a : ℕ) (i : Fin O.r),
    O.wordTheta w a i ∈ (O.K.tensor (wordObj M w)).Hom (O.K.tensor (wordObj M w))
  | [], _, _ => (O.K.tensor (wordObj M [])).one_mem
  | b :: w, 0, i => by
      rw [wordTheta_zero]
      exact comp_mem (adjoint_mem Mi (assocMat_mem _ _ _))
        (comp_mem (tensor_mem (O.theta_mem b i) (wordObj M w).one_mem) (assocMat_mem _ _ _))
  | b :: w, a + 1, i => by
      rw [wordTheta_succ]
      exact comp_mem (O.shift_mem b w)
        (comp_mem (tensor_mem (M b).one_mem (wordTheta_mem w a i)) (adjoint_mem Mi (O.shift_mem b w)))

/-- The opened idempotents of a word are hermitian. -/
theorem wordTheta_herm : ∀ (w : List β) (a : ℕ) (i : Fin O.r), (O.wordTheta w a i)ᴴ = O.wordTheta w a i
  | [], _, _ => conjTranspose_one
  | b :: w, 0, i => by
      rw [wordTheta_zero, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_kronecker, conjTranspose_one, O.theta_herm, Matrix.mul_assoc]
  | b :: w, a + 1, i => by
      rw [wordTheta_succ, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_kronecker, conjTranspose_one, wordTheta_herm w a i, Matrix.mul_assoc]

/-- The opened idempotents of a word at one letter are orthogonal. -/
theorem wordTheta_mul : ∀ (w : List β) (a : ℕ), a < w.length → ∀ (i j : Fin O.r),
    O.wordTheta w a i * O.wordTheta w a j = if i = j then O.wordTheta w a i else 0
  | [], _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | b :: w, 0, _, i, j => by
      rw [wordTheta_zero, wordTheta_zero, conj_mul_conj' _ (assocMat_iso _ _ _),
        kronecker_one_mul_kronecker_one, O.theta_mul]
      split_ifs
      · rfl
      · rw [Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
  | b :: w, a + 1, h, i, j => by
      have h' : a < w.length := by simpa using h
      rw [wordTheta_succ, wordTheta_succ, conj_mul_conj _ (O.shift_coiso b w), one_kronecker_mul_one_kronecker,
        wordTheta_mul w a h' i j]
      split_ifs
      · rfl
      · rw [Matrix.kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- The opened idempotents of a word at one letter sum to one. -/
theorem wordTheta_sum : ∀ (w : List β) (a : ℕ), a < w.length → ∑ i, O.wordTheta w a i = 1
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | b :: w, 0, _ => by
      simp only [wordTheta_zero]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_kronecker_one, O.theta_sum, Matrix.one_kronecker_one,
        Matrix.mul_one, assocMat_coiso]
  | b :: w, a + 1, h => by
      have h' : a < w.length := by simpa using h
      simp only [wordTheta_succ]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, one_kronecker_sum, wordTheta_sum w a h',
        Matrix.one_kronecker_one, Matrix.mul_one, O.shift_iso]

/-- **The conjugated operators `B ⊗ ℓ` commute with the operators of the rest of the word** that commute with
the left multiplications. -/
theorem leftTensor_conj_comm (b : β) (w : List β) (Z : Matrix (O.K.tensor (wordObj M w)).X (O.K.tensor (wordObj M w)).X ℂ)
    (hZ : ∀ ℓ ∈ O.left, Z * (ℓ ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) =
      (ℓ ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) * Z)
    {X : Matrix ((M b).X × O.K.X) ((M b).X × O.K.X) ℂ} (hX : X ∈ leftTensor (M b).X O.left) :
    (assocMat (M b) O.K (wordObj M w) * (X ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) *
        (assocMat (M b) O.K (wordObj M w))ᴴ) * ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Z) =
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Z) *
        (assocMat (M b) O.K (wordObj M w) * (X ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) *
          (assocMat (M b) O.K (wordObj M w))ᴴ) := by
  refine Submodule.span_induction (p := fun X _ =>
    (assocMat (M b) O.K (wordObj M w) * (X ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) *
        (assocMat (M b) O.K (wordObj M w))ᴴ) * ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Z) =
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Z) *
        (assocMat (M b) O.K (wordObj M w) * (X ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) *
          (assocMat (M b) O.K (wordObj M w))ᴴ)) ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨B, ℓ, hℓ, rfl⟩
    rw [assocMat_conj, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      hZ ℓ hℓ]
  · rw [Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero]
  · intro x y _ _ hx hy
    rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, hx, hy]
  · intro c x _ hx
    rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hx]

/-- The passage through the first letter conjugates an operator on `K M_b` extended by the rest of the word. -/
theorem shift_conj (b : β) (w : List β) (X : Matrix (O.K.X × (M b).X) (O.K.X × (M b).X) ℂ) :
    O.shift b w * (assocMat O.K (M b) (wordObj M w) * (X ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) *
        (assocMat O.K (M b) (wordObj M w))ᴴ) * (O.shift b w)ᴴ =
      assocMat (M b) O.K (wordObj M w) *
        ((O.pass b * X * (O.pass b)ᴴ) ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) *
        (assocMat (M b) O.K (wordObj M w))ᴴ := by
  unfold shift
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one]
  calc assocMat (M b) O.K (wordObj M w) * (O.pass b ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) *
        (assocMat O.K (M b) (wordObj M w))ᴴ *
        (assocMat O.K (M b) (wordObj M w) * (X ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) *
          (assocMat O.K (M b) (wordObj M w))ᴴ) *
        (assocMat O.K (M b) (wordObj M w) *
          ((O.pass b)ᴴ ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ) * (assocMat (M b) O.K (wordObj M w))ᴴ))
      = assocMat (M b) O.K (wordObj M w) * ((O.pass b ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) *
          ((assocMat O.K (M b) (wordObj M w))ᴴ * assocMat O.K (M b) (wordObj M w)) *
          (X ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) *
          ((assocMat O.K (M b) (wordObj M w))ᴴ * assocMat O.K (M b) (wordObj M w)) *
          ((O.pass b)ᴴ ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ))) *
          (assocMat (M b) O.K (wordObj M w))ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [assocMat_iso, Matrix.mul_one, Matrix.mul_one, kronecker_one_mul_kronecker_one,
          kronecker_one_mul_kronecker_one]

/-- The extension of a left multiplication to a word. -/
theorem left_word (b : β) (w : List β) (ℓ : Matrix O.K.X O.K.X ℂ) :
    ℓ ⊗ₖ (1 : Matrix ((M b).tensor (wordObj M w)).X ((M b).tensor (wordObj M w)).X ℂ) =
      assocMat O.K (M b) (wordObj M w) * ((ℓ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ
        (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) * (assocMat O.K (M b) (wordObj M w))ᴴ := by
  rw [assocMat_conj, Matrix.one_kronecker_one]

/-- **The copy projections commute with the left multiplications** (Lemma 13.19: they are bimodule maps). -/
theorem wordTheta_left : ∀ (w : List β) (a : ℕ) (i : Fin O.r), ∀ ℓ ∈ O.left,
    O.wordTheta w a i * (ℓ ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) =
      (ℓ ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) * O.wordTheta w a i
  | [], _, _, ℓ, _ => by
      change (1 : Matrix (O.K.tensor (wordObj M [])).X (O.K.tensor (wordObj M [])).X ℂ) *
        (ℓ ⊗ₖ (1 : Matrix (wordObj M []).X (wordObj M []).X ℂ)) =
        (ℓ ⊗ₖ (1 : Matrix (wordObj M []).X (wordObj M []).X ℂ)) * 1
      rw [Matrix.one_mul, Matrix.mul_one]
  | b :: w, 0, i, ℓ, hℓ => by
      rw [wordTheta_zero, O.left_word b w ℓ, conj_mul_conj' _ (assocMat_iso _ _ _),
        conj_mul_conj' _ (assocMat_iso _ _ _), kronecker_one_mul_kronecker_one, kronecker_one_mul_kronecker_one,
        O.theta_left b i ℓ hℓ]
  | b :: w, a + 1, i, ℓ, hℓ => by
      rw [wordTheta_succ]
      refine conj_comm_of (O.shift_coiso b w) (O.shift_iso b w) ?_
      rw [O.left_word b w ℓ, O.shift_conj b w]
      exact (O.leftTensor_conj_comm b w (O.wordTheta w a i) (fun ℓ' hℓ' => wordTheta_left w a i ℓ' hℓ')
        (O.pass_left b ℓ hℓ)).symm

/-- **The copy projections of different factors commute** (Lemma 13.19). -/
theorem wordTheta_comm : ∀ (w : List β) (a c : ℕ) (i j : Fin O.r),
    O.wordTheta w a i * O.wordTheta w c j = O.wordTheta w c j * O.wordTheta w a i
  | [], _, _, _, _ => rfl
  | b :: w, 0, 0, i, j => by
      rw [wordTheta_zero, wordTheta_zero, conj_mul_conj' _ (assocMat_iso _ _ _),
        conj_mul_conj' _ (assocMat_iso _ _ _), kronecker_one_mul_kronecker_one, kronecker_one_mul_kronecker_one,
        O.theta_mul, O.theta_mul]
      by_cases h : i = j
      · subst h; rfl
      · simp [h, Ne.symm h]
  | b :: w, 0, c + 1, i, j => by
      rw [wordTheta_zero, wordTheta_succ]
      refine (conj_comm_of (O.shift_coiso b w) (O.shift_iso b w) ?_).symm
      rw [O.shift_conj b w]
      exact (O.leftTensor_conj_comm b w (O.wordTheta w c j) (fun ℓ' hℓ' => O.wordTheta_left w c j ℓ' hℓ')
        (O.theta_carried b i)).symm
  | b :: w, a + 1, 0, i, j => by
      rw [wordTheta_zero, wordTheta_succ]
      refine conj_comm_of (O.shift_coiso b w) (O.shift_iso b w) ?_
      rw [O.shift_conj b w]
      exact (O.leftTensor_conj_comm b w (O.wordTheta w a i) (fun ℓ' hℓ' => O.wordTheta_left w a i ℓ' hℓ')
        (O.theta_carried b j)).symm
  | b :: w, a + 1, c + 1, i, j => by
      rw [wordTheta_succ, wordTheta_succ, conj_mul_conj _ (O.shift_coiso b w),
        conj_mul_conj _ (O.shift_coiso b w), one_kronecker_mul_one_kronecker, one_kronecker_mul_one_kronecker,
        wordTheta_comm w a c i j]

end LetterOpening

end SymPlGH.Even.Support
