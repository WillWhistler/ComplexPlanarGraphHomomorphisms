module

public import SymPlGH.Even.Support.OpeningMoves

/-!
# The moves of opened words read on two letters

Lemma 13.19 and Theorem 42.2.

On the opened word `K (M_b (M_c W))` the copy projections of the first two factors, the transport and the product
at the first two factors, and the passage of the frame through the first two factors are the corresponding maps
of the two-letter word extended by the rest `W` of the word, read through the reassociation
`((K M_b) M_c) W → K (M_b (M_c W))` (`LetterOpening.reassocThree`). All identities are the pentagon and the
naturality of the associators, the naturality of the transport for the passage of the frame (`beta_pass`) and
the unitarity of the maps involved.

* `LetterOpening.wordTheta_zero_eq`, `LetterOpening.wordTheta_one_eq`: the copy projections of the first two
  factors.
* `LetterOpening.shift_natural`: the passage through the first letter commutes with maps of the rest of the word.
* `OpeningMoves.kron_trMat_zero`, `OpeningMoves.kron_prodMat_zero`: the transport and the product at the first two
  factors.
* `OpeningMoves.tr_wordTheta_zero`: the transport carries the copy projection of the first factor to that of the
  second (the identity (4b) on words).
* `OpeningMoves.tr_wordTheta_two`: the transport fixes the copy projections of the factors after the first two.
* `OpeningMoves.prod_wordTheta_zero`: the product is isometric on the matching copies of the first two factors
  (the identity (4a) on words).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted Matrix NativeObject
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The identity matrix on the coordinates of a native object. -/
local notation "𝕀[" Y "]" => (1 : Matrix (NativeObject.X Y) (NativeObject.X Y) ℂ)

section Algebra

set_option linter.unusedSectionVars false

variable {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [DecidableEq A]
  [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]

/-- Conjugating back by an isometry gives the matrix. -/
theorem iso_conj_conj {S : Matrix A B ℂ} (hS : Sᴴ * S = 1) (X : Matrix B B ℂ) : Sᴴ * (S * X * Sᴴ) * S = X := by
  simp only [← Matrix.mul_assoc]
  rw [hS, Matrix.one_mul, Matrix.mul_assoc, hS, Matrix.mul_one]

/-- Conjugation by a product is iterated conjugation. -/
theorem conjTranspose_mul_conj (U : Matrix A B ℂ) (V : Matrix B C ℂ) (Z : Matrix A A ℂ) :
    (U * V)ᴴ * Z * (U * V) = Vᴴ * (Uᴴ * Z * U) * V := by
  rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- Conjugation by a product is iterated conjugation. -/
theorem mul_conj_conjTranspose (U : Matrix A B ℂ) (V : Matrix B C ℂ) (Z : Matrix C C ℂ) :
    U * V * Z * (U * V)ᴴ = U * (V * Z * Vᴴ) * Uᴴ := by
  rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- For an isometry `U`, the Gram matrix of `U * V * Wᴴ` is `W * (Vᴴ * V) * Wᴴ`. -/
theorem conjTranspose_mul_self_conj {U : Matrix A B ℂ} (hU : Uᴴ * U = 1) (V : Matrix B C ℂ) (W : Matrix D C ℂ) :
    (U * V * Wᴴ)ᴴ * (U * V * Wᴴ) = W * (Vᴴ * V) * Wᴴ := by
  calc (U * V * Wᴴ)ᴴ * (U * V * Wᴴ) = W * Vᴴ * (Uᴴ * U) * V * Wᴴ := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
    _ = W * (Vᴴ * V) * Wᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- A product of three `1 ⊗` factors is `1 ⊗` the product. -/
theorem one_kron_mul_mul (U : Matrix B D ℂ) (Z : Matrix D E ℂ) (V : Matrix C E ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ U) * ((1 : Matrix A A ℂ) ⊗ₖ Z) * ((1 : Matrix A A ℂ) ⊗ₖ V)ᴴ =
      (1 : Matrix A A ℂ) ⊗ₖ (U * Z * Vᴴ) := by
  rw [conjTranspose_kronecker, conjTranspose_one, one_kronecker_mul_one_kronecker, one_kronecker_mul_one_kronecker]

/-- Conjugating `1 ⊗ Z` by `1 ⊗ U` is `1 ⊗` the conjugate. -/
theorem one_kron_conj (U : Matrix B D ℂ) (Z : Matrix B B ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ U)ᴴ * ((1 : Matrix A A ℂ) ⊗ₖ Z) * ((1 : Matrix A A ℂ) ⊗ₖ U) =
      (1 : Matrix A A ℂ) ⊗ₖ (Uᴴ * Z * U) := by
  rw [conjTranspose_kronecker, conjTranspose_one, one_kronecker_mul_one_kronecker, one_kronecker_mul_one_kronecker]

/-- A product of three `⊗ 1` factors is the product `⊗ 1`. -/
theorem kron_one_mul_mul (U : Matrix B D ℂ) (Z : Matrix D E ℂ) (V : Matrix C E ℂ) :
    (U ⊗ₖ (1 : Matrix A A ℂ)) * (Z ⊗ₖ (1 : Matrix A A ℂ)) * (V ⊗ₖ (1 : Matrix A A ℂ))ᴴ =
      (U * Z * Vᴴ) ⊗ₖ (1 : Matrix A A ℂ) := by
  rw [conjTranspose_kronecker, conjTranspose_one, kronecker_one_mul_kronecker_one, kronecker_one_mul_kronecker_one]

/-- Conjugating `Z ⊗ 1` by `U ⊗ 1` and `V ⊗ 1` is the conjugate `⊗ 1`. -/
theorem kron_one_conj (U : Matrix B D ℂ) (Z : Matrix B C ℂ) (V : Matrix C E ℂ) :
    (U ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (Z ⊗ₖ (1 : Matrix A A ℂ)) * (V ⊗ₖ (1 : Matrix A A ℂ)) =
      (Uᴴ * Z * V) ⊗ₖ (1 : Matrix A A ℂ) := by
  rw [conjTranspose_kronecker, conjTranspose_one, kronecker_one_mul_kronecker_one, kronecker_one_mul_kronecker_one]

/-- Moving a unitary across an intertwining relation `S' T = T' S`. -/
theorem mul_conjTranspose_of_intertwine {S : Matrix C A ℂ} {S' : Matrix D B ℂ} {T : Matrix B A ℂ}
    {T' : Matrix D C ℂ} (hS : S * Sᴴ = 1) (hS' : S'ᴴ * S' = 1) (h : S' * T = T' * S) : T * Sᴴ = S'ᴴ * T' := by
  calc T * Sᴴ = S'ᴴ * S' * T * Sᴴ := by rw [hS', Matrix.one_mul]
    _ = S'ᴴ * T' * (S * Sᴴ) := by rw [Matrix.mul_assoc S'ᴴ S' T, h]; simp only [Matrix.mul_assoc]
    _ = S'ᴴ * T' := by rw [hS, Matrix.mul_one]

/-- Conjugating through an intertwining relation `S' T = T' S` of unitaries `S`, `S'`. -/
theorem conj_of_intertwine {S : Matrix C A ℂ} {S' : Matrix D B ℂ} {T : Matrix B A ℂ}
    {T' : Matrix D C ℂ} (hS : S * Sᴴ = 1) (hS' : S'ᴴ * S' = 1) (h : S' * T = T' * S) (Z : Matrix C C ℂ) :
    T * (Sᴴ * Z * S) * Tᴴ = S'ᴴ * (T' * Z * T'ᴴ) * S' := by
  have h1 := mul_conjTranspose_of_intertwine hS hS' h
  have h2 : S * Tᴴ = T'ᴴ * S' := by
    have h3 := congrArg Matrix.conjTranspose h1
    simp only [conjTranspose_mul, conjTranspose_conjTranspose] at h3
    exact h3
  calc T * (Sᴴ * Z * S) * Tᴴ = T * Sᴴ * Z * (S * Tᴴ) := by simp only [Matrix.mul_assoc]
    _ = S'ᴴ * (T' * Z * T'ᴴ) * S' := by rw [h1, h2]; simp only [Matrix.mul_assoc]

end Algebra

namespace LetterOpening

variable {Mi : MirrorData R} {β : Type} {M : β → NativeObject R} (O : LetterOpening Mi M)

/-- **The reassociation** `((K M_b) M_c) W → K (M_b (M_c W))`. -/
def reassocThree (b c : β) (w : List β) :
    Matrix (O.K.tensor ((M b).tensor ((M c).tensor (wordObj M w)))).X
      (((O.K.tensor (M b)).tensor (M c)).tensor (wordObj M w)).X ℂ :=
  assocMat O.K (M b) ((M c).tensor (wordObj M w)) * assocMat (O.K.tensor (M b)) (M c) (wordObj M w)

/-- The threefold reassociation is an isometry. -/
theorem reassocThree_iso (b c : β) (w : List β) : (O.reassocThree b c w)ᴴ * O.reassocThree b c w = 1 :=
  iso_mul (assocMat_iso _ _ _) (assocMat_iso _ _ _)

/-- The threefold reassociation is a coisometry. -/
theorem reassocThree_coiso (b c : β) (w : List β) : O.reassocThree b c w * (O.reassocThree b c w)ᴴ = 1 :=
  coiso_mul (assocMat_coiso _ _ _) (assocMat_coiso _ _ _)

/-- The threefold reassociation as a product of associators. -/
theorem reassocThree_pentagon (b c : β) (w : List β) :
    O.reassocThree b c w = (𝕀[O.K] ⊗ₖ assocMat (M b) (M c) (wordObj M w)) *
      assocMat O.K ((M b).tensor (M c)) (wordObj M w) * (assocMat O.K (M b) (M c) ⊗ₖ 𝕀[wordObj M w]) :=
  assocMat_pentagon O.K (M b) (M c) (wordObj M w)

/-- **The copy projection of the first factor** read on the two-letter word. -/
theorem wordTheta_zero_eq (b c : β) (w : List β) (i : Fin O.r) :
    O.wordTheta (b :: c :: w) 0 i =
      O.reassocThree b c w * ((O.theta b i ⊗ₖ 𝕀[M c]) ⊗ₖ 𝕀[wordObj M w]) * (O.reassocThree b c w)ᴴ := by
  have h : O.theta b i ⊗ₖ 𝕀[(M c).tensor (wordObj M w)] =
      assocMat (O.K.tensor (M b)) (M c) (wordObj M w) * ((O.theta b i ⊗ₖ 𝕀[M c]) ⊗ₖ 𝕀[wordObj M w]) *
        (assocMat (O.K.tensor (M b)) (M c) (wordObj M w))ᴴ := by
    rw [assocMat_conj (A := O.K.tensor (M b)) (B := M c) (C := wordObj M w) (A' := O.K.tensor (M b))
      (B' := M c) (C' := wordObj M w), Matrix.one_kronecker_one]
  calc O.wordTheta (b :: c :: w) 0 i
      = assocMat O.K (M b) ((M c).tensor (wordObj M w)) * (O.theta b i ⊗ₖ 𝕀[(M c).tensor (wordObj M w)]) *
          (assocMat O.K (M b) ((M c).tensor (wordObj M w)))ᴴ := rfl
    _ = _ := by rw [h]; unfold reassocThree; rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- The reassociation `(M_t (K M_b)) W → M_t (K (M_b W))`. -/
def reassocShift (t b : β) (w : List β) :
    Matrix ((M t).tensor (O.K.tensor ((M b).tensor (wordObj M w)))).X
      (((M t).tensor (O.K.tensor (M b))).tensor (wordObj M w)).X ℂ :=
  (𝕀[M t] ⊗ₖ assocMat O.K (M b) (wordObj M w)) * assocMat (M t) (O.K.tensor (M b)) (wordObj M w)

/-- **The passage of the frame through the first letter** read on the two-letter word. -/
theorem shift_reassocThree (t b : β) (w : List β) :
    O.shift t (b :: w) * O.reassocThree t b w = O.reassocShift t b w * (O.passFirst t b ⊗ₖ 𝕀[wordObj M w]) := by
  have hnat : (O.pass t ⊗ₖ 𝕀[(M b).tensor (wordObj M w)]) * assocMat (O.K.tensor (M t)) (M b) (wordObj M w) =
      assocMat ((M t).tensor O.K) (M b) (wordObj M w) * ((O.pass t ⊗ₖ 𝕀[M b]) ⊗ₖ 𝕀[wordObj M w]) := by
    rw [assocMat_natural (A := O.K.tensor (M t)) (B := M b) (C := wordObj M w) (A' := (M t).tensor O.K)
      (B' := M b) (C' := wordObj M w), Matrix.one_kronecker_one]
  calc O.shift t (b :: w) * O.reassocThree t b w
      = assocMat (M t) O.K ((M b).tensor (wordObj M w)) * ((O.pass t ⊗ₖ 𝕀[(M b).tensor (wordObj M w)]) *
          ((assocMat O.K (M t) ((M b).tensor (wordObj M w)))ᴴ * assocMat O.K (M t) ((M b).tensor (wordObj M w))) *
          assocMat (O.K.tensor (M t)) (M b) (wordObj M w)) := by
        unfold shift reassocThree
        simp only [Matrix.mul_assoc]
    _ = (assocMat (M t) O.K ((M b).tensor (wordObj M w)) * assocMat ((M t).tensor O.K) (M b) (wordObj M w)) *
          ((O.pass t ⊗ₖ 𝕀[M b]) ⊗ₖ 𝕀[wordObj M w]) := by
        rw [assocMat_iso, Matrix.mul_one, hnat, Matrix.mul_assoc]
    _ = (𝕀[M t] ⊗ₖ assocMat O.K (M b) (wordObj M w)) * assocMat (M t) (O.K.tensor (M b)) (wordObj M w) *
          ((assocMat (M t) O.K (M b) ⊗ₖ 𝕀[wordObj M w]) * ((O.pass t ⊗ₖ 𝕀[M b]) ⊗ₖ 𝕀[wordObj M w])) := by
        rw [assocMat_pentagon]; simp only [Matrix.mul_assoc]
    _ = O.reassocShift t b w * (O.passFirst t b ⊗ₖ 𝕀[wordObj M w]) := by
        unfold reassocShift passFirst
        rw [kronecker_one_mul_kronecker_one]

/-- Conjugating by the reassociated shift, in closed form. -/
theorem reassocShift_conj (t b : β) (w : List β) (X : Matrix (O.K.tensor (M b)).X (O.K.tensor (M b)).X ℂ) :
    (O.reassocShift t b w)ᴴ * (𝕀[M t] ⊗ₖ (assocMat O.K (M b) (wordObj M w) * (X ⊗ₖ 𝕀[wordObj M w]) *
      (assocMat O.K (M b) (wordObj M w))ᴴ)) * O.reassocShift t b w = (𝕀[M t] ⊗ₖ X) ⊗ₖ 𝕀[wordObj M w] := by
  unfold reassocShift
  rw [conjTranspose_mul_conj, one_kron_conj, iso_conj_conj (assocMat_iso _ _ _)]
  exact assocMat_conj' (A := M t) (B := O.K.tensor (M b)) (C := wordObj M w) (A' := M t)
    (B' := O.K.tensor (M b)) (C' := wordObj M w) _ _ _

/-- **The copy projection of the second factor** read on the two-letter word. -/
theorem wordTheta_one_eq (t b : β) (w : List β) (i : Fin O.r) :
    O.wordTheta (t :: b :: w) 1 i =
      O.reassocThree t b w * (O.theta2 t b i ⊗ₖ 𝕀[wordObj M w]) * (O.reassocThree t b w)ᴴ := by
  have hS : O.shift t (b :: w) = O.reassocShift t b w * (O.passFirst t b ⊗ₖ 𝕀[wordObj M w]) *
      (O.reassocThree t b w)ᴴ := by
    rw [← O.shift_reassocThree t b w, Matrix.mul_assoc, O.reassocThree_coiso, Matrix.mul_one]
  have hΘ : O.wordTheta (t :: b :: w) 1 i = (O.shift t (b :: w))ᴴ * (𝕀[M t] ⊗ₖ O.wordTheta (b :: w) 0 i) *
      O.shift t (b :: w) := rfl
  unfold theta2
  rw [hΘ, hS, conjTranspose_mul_conj, conjTranspose_mul_conj, wordTheta_zero, O.reassocShift_conj,
    kron_one_conj, conjTranspose_conjTranspose]

/-- **The passage through the first letter commutes with maps of the rest of the word.** -/
theorem shift_natural (b : β) (w w' : List β) (X : Matrix (wordObj M w').X (wordObj M w).X ℂ) :
    O.shift b w' * (𝕀[O.K] ⊗ₖ (𝕀[M b] ⊗ₖ X)) = (𝕀[M b] ⊗ₖ (𝕀[O.K] ⊗ₖ X)) * O.shift b w := by
  have h1 : 𝕀[O.K] ⊗ₖ (𝕀[M b] ⊗ₖ X) =
      assocMat O.K (M b) (wordObj M w') * ((𝕀[O.K] ⊗ₖ 𝕀[M b]) ⊗ₖ X) * (assocMat O.K (M b) (wordObj M w))ᴴ :=
    (assocMat_conj (A := O.K) (B := M b) (C := wordObj M w) (A' := O.K) (B' := M b) (C' := wordObj M w')
      𝕀[O.K] 𝕀[M b] X).symm
  have h2 : (𝕀[M b] ⊗ₖ (𝕀[O.K] ⊗ₖ X)) * assocMat (M b) O.K (wordObj M w) =
      assocMat (M b) O.K (wordObj M w') * ((𝕀[M b] ⊗ₖ 𝕀[O.K]) ⊗ₖ X) :=
    (assocMat_natural (A := M b) (B := O.K) (C := wordObj M w) (A' := M b) (B' := O.K) (C' := wordObj M w')
      𝕀[M b] 𝕀[O.K] X).symm
  have hL : (O.pass b ⊗ₖ 𝕀[wordObj M w']) * ((𝕀[O.K] ⊗ₖ 𝕀[M b]) ⊗ₖ X) = O.pass b ⊗ₖ X := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  have hR : ((𝕀[M b] ⊗ₖ 𝕀[O.K]) ⊗ₖ X) * (O.pass b ⊗ₖ 𝕀[wordObj M w]) = O.pass b ⊗ₖ X := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  unfold shift
  calc assocMat (M b) O.K (wordObj M w') * (O.pass b ⊗ₖ 𝕀[wordObj M w']) * (assocMat O.K (M b) (wordObj M w'))ᴴ *
        (𝕀[O.K] ⊗ₖ (𝕀[M b] ⊗ₖ X))
      = assocMat (M b) O.K (wordObj M w') * ((O.pass b ⊗ₖ 𝕀[wordObj M w']) * ((𝕀[O.K] ⊗ₖ 𝕀[M b]) ⊗ₖ X)) *
          (assocMat O.K (M b) (wordObj M w))ᴴ := by
        rw [h1]
        calc _ = assocMat (M b) O.K (wordObj M w') * (O.pass b ⊗ₖ 𝕀[wordObj M w']) *
              ((assocMat O.K (M b) (wordObj M w'))ᴴ * assocMat O.K (M b) (wordObj M w')) *
              ((𝕀[O.K] ⊗ₖ 𝕀[M b]) ⊗ₖ X) * (assocMat O.K (M b) (wordObj M w))ᴴ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [assocMat_iso, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = assocMat (M b) O.K (wordObj M w') * (((𝕀[M b] ⊗ₖ 𝕀[O.K]) ⊗ₖ X) * (O.pass b ⊗ₖ 𝕀[wordObj M w])) *
          (assocMat O.K (M b) (wordObj M w))ᴴ := by rw [hL, hR]
    _ = (𝕀[M b] ⊗ₖ (𝕀[O.K] ⊗ₖ X)) * (assocMat (M b) O.K (wordObj M w) * (O.pass b ⊗ₖ 𝕀[wordObj M w]) *
          (assocMat O.K (M b) (wordObj M w))ᴴ) := by
        rw [← Matrix.mul_assoc (assocMat (M b) O.K (wordObj M w')), ← h2]; simp only [Matrix.mul_assoc]

/-- **Conjugating a copy projection past the first factor** by a map of the rest of the word. -/
theorem conj_wordTheta_succ (b : β) (w w' : List β) (Y : Matrix (wordObj M w').X (wordObj M w).X ℂ) (a : ℕ)
    (i : Fin O.r) :
    (𝕀[O.K] ⊗ₖ (𝕀[M b] ⊗ₖ Y)) * O.wordTheta (b :: w) (a + 1) i * (𝕀[O.K] ⊗ₖ (𝕀[M b] ⊗ₖ Y))ᴴ =
      (O.shift b w')ᴴ * (𝕀[M b] ⊗ₖ ((𝕀[O.K] ⊗ₖ Y) * O.wordTheta w a i * (𝕀[O.K] ⊗ₖ Y)ᴴ)) * O.shift b w' := by
  rw [wordTheta_succ, conj_of_intertwine (O.shift_coiso b w) (O.shift_iso b w') (O.shift_natural b w w' Y)]
  have e : (𝕀[M b] ⊗ₖ (𝕀[O.K] ⊗ₖ Y)) * (𝕀[M b] ⊗ₖ O.wordTheta w a i) * (𝕀[M b] ⊗ₖ (𝕀[O.K] ⊗ₖ Y))ᴴ =
      𝕀[M b] ⊗ₖ ((𝕀[O.K] ⊗ₖ Y) * O.wordTheta w a i * (𝕀[O.K] ⊗ₖ Y)ᴴ) := one_kron_mul_mul _ _ _
  rw [e]

/-- **An isometry of the rest of the word past the first factor.** -/
theorem kron_iso_wordTheta_succ (b : β) (w w' : List β) (Y : Matrix (wordObj M w').X (wordObj M w).X ℂ)
    (Z : Matrix (O.K.tensor (wordObj M w)).X (O.K.tensor (wordObj M w)).X ℂ) :
    (𝕀[O.K] ⊗ₖ (𝕀[M b] ⊗ₖ Y))ᴴ * (𝕀[O.K] ⊗ₖ (𝕀[M b] ⊗ₖ Y)) * ((O.shift b w)ᴴ * (𝕀[M b] ⊗ₖ Z) * O.shift b w) =
      (O.shift b w)ᴴ * (𝕀[M b] ⊗ₖ ((𝕀[O.K] ⊗ₖ Y)ᴴ * (𝕀[O.K] ⊗ₖ Y) * Z)) * O.shift b w := by
  have hX : (𝕀[O.K] ⊗ₖ (𝕀[M b] ⊗ₖ Y))ᴴ * (𝕀[O.K] ⊗ₖ (𝕀[M b] ⊗ₖ Y)) = 𝕀[O.K] ⊗ₖ (𝕀[M b] ⊗ₖ (Yᴴ * Y)) := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one,
      one_kronecker_mul_one_kronecker, one_kronecker_mul_one_kronecker]
  have hY : (𝕀[O.K] ⊗ₖ Y)ᴴ * (𝕀[O.K] ⊗ₖ Y) = 𝕀[O.K] ⊗ₖ (Yᴴ * Y) := by
    rw [conjTranspose_kronecker, conjTranspose_one, one_kronecker_mul_one_kronecker]
  have hT := mul_conjTranspose_of_intertwine (O.shift_coiso b w) (O.shift_iso b w) (O.shift_natural b w w (Yᴴ * Y))
  calc (𝕀[O.K] ⊗ₖ (𝕀[M b] ⊗ₖ Y))ᴴ * (𝕀[O.K] ⊗ₖ (𝕀[M b] ⊗ₖ Y)) * ((O.shift b w)ᴴ * (𝕀[M b] ⊗ₖ Z) * O.shift b w)
      = ((𝕀[O.K] ⊗ₖ (𝕀[M b] ⊗ₖ (Yᴴ * Y))) * (O.shift b w)ᴴ) * (𝕀[M b] ⊗ₖ Z) * O.shift b w := by
        rw [hX]; simp only [Matrix.mul_assoc]
    _ = (O.shift b w)ᴴ * ((𝕀[M b] ⊗ₖ (𝕀[O.K] ⊗ₖ (Yᴴ * Y))) * (𝕀[M b] ⊗ₖ Z)) * O.shift b w := by
        rw [hT]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [one_kronecker_mul_one_kronecker, hY]

/-- The reassociation `(M_b (M_c K)) W → M_b (M_c (K W))`. -/
def reassocPass (b c : β) (w : List β) :
    Matrix ((M b).tensor ((M c).tensor (O.K.tensor (wordObj M w)))).X
      (((M b).tensor ((M c).tensor O.K)).tensor (wordObj M w)).X ℂ :=
  (𝕀[M b] ⊗ₖ assocMat (M c) O.K (wordObj M w)) * assocMat (M b) ((M c).tensor O.K) (wordObj M w)

/-- The reassociated pass is an isometry. -/
theorem reassocPass_iso (b c : β) (w : List β) : (O.reassocPass b c w)ᴴ * O.reassocPass b c w = 1 :=
  iso_mul (one_kron_iso (assocMat_iso _ _ _)) (assocMat_iso _ _ _)

/-- The reassociated pass as a product of associators. -/
theorem reassocPass_eq (b c : β) (w : List β) :
    O.reassocPass b c w = assocMat (M b) (M c) (O.K.tensor (wordObj M w)) *
      assocMat ((M b).tensor (M c)) O.K (wordObj M w) * (assocMat (M b) (M c) O.K ⊗ₖ 𝕀[wordObj M w])ᴴ := by
  rw [assocMat_pentagon, Matrix.mul_assoc _ (assocMat (M b) (M c) O.K ⊗ₖ 𝕀[wordObj M w]),
    kron_one_coiso (C := (wordObj M w).X) (assocMat_coiso (M b) (M c) O.K), Matrix.mul_one]
  rfl

/-- **The passage of the frame through the first two factors**: `K (M_b (M_c W)) → M_b (M_c (K W))`. -/
def shiftTwo (b c : β) (w : List β) :
    Matrix ((M b).tensor ((M c).tensor (O.K.tensor (wordObj M w)))).X
      (O.K.tensor ((M b).tensor ((M c).tensor (wordObj M w)))).X ℂ :=
  (𝕀[M b] ⊗ₖ O.shift c w) * O.shift b (c :: w)

/-- The double shift is an isometry. -/
theorem shiftTwo_iso (b c : β) (w : List β) : (O.shiftTwo b c w)ᴴ * O.shiftTwo b c w = 1 :=
  iso_mul (one_kron_iso (O.shift_iso c w)) (O.shift_iso b (c :: w))

/-- The double shift is a coisometry. -/
theorem shiftTwo_coiso (b c : β) (w : List β) : O.shiftTwo b c w * (O.shiftTwo b c w)ᴴ = 1 :=
  coiso_mul (one_kron_coiso (O.shift_coiso c w)) (O.shift_coiso b (c :: w))

/-- **The passage through the first two factors** read on the two-letter word. -/
theorem shiftTwo_reassocThree (b c : β) (w : List β) :
    O.shiftTwo b c w * O.reassocThree b c w = O.reassocPass b c w * (O.passPair b c ⊗ₖ 𝕀[wordObj M w]) := by
  have h1 : O.shift c w * assocMat O.K (M c) (wordObj M w) =
      assocMat (M c) O.K (wordObj M w) * (O.pass c ⊗ₖ 𝕀[wordObj M w]) := by
    unfold shift; rw [Matrix.mul_assoc, assocMat_iso, Matrix.mul_one]
  have h2 : (𝕀[M b] ⊗ₖ (O.pass c ⊗ₖ 𝕀[wordObj M w])) * assocMat (M b) (O.K.tensor (M c)) (wordObj M w) =
      assocMat (M b) ((M c).tensor O.K) (wordObj M w) * ((𝕀[M b] ⊗ₖ O.pass c) ⊗ₖ 𝕀[wordObj M w]) :=
    (assocMat_natural (A := M b) (B := O.K.tensor (M c)) (C := wordObj M w) (A' := M b)
      (B' := (M c).tensor O.K) (C' := wordObj M w) 𝕀[M b] (O.pass c) 𝕀[wordObj M w]).symm
  have h3 : 𝕀[M b] ⊗ₖ (O.shift c w * assocMat O.K (M c) (wordObj M w)) =
      (𝕀[M b] ⊗ₖ O.shift c w) * (𝕀[M b] ⊗ₖ assocMat O.K (M c) (wordObj M w)) :=
    (one_kronecker_mul_one_kronecker _ _).symm
  have h4 : 𝕀[M b] ⊗ₖ (assocMat (M c) O.K (wordObj M w) * (O.pass c ⊗ₖ 𝕀[wordObj M w])) =
      (𝕀[M b] ⊗ₖ assocMat (M c) O.K (wordObj M w)) * (𝕀[M b] ⊗ₖ (O.pass c ⊗ₖ 𝕀[wordObj M w])) :=
    (one_kronecker_mul_one_kronecker _ _).symm
  calc O.shiftTwo b c w * O.reassocThree b c w
      = (𝕀[M b] ⊗ₖ O.shift c w) * (O.shift b (c :: w) * O.reassocThree b c w) := by
        unfold shiftTwo; rw [Matrix.mul_assoc]
    _ = (𝕀[M b] ⊗ₖ O.shift c w) * ((𝕀[M b] ⊗ₖ assocMat O.K (M c) (wordObj M w)) *
          assocMat (M b) (O.K.tensor (M c)) (wordObj M w) * (O.passFirst b c ⊗ₖ 𝕀[wordObj M w])) := by
        rw [O.shift_reassocThree b c w]; rfl
    _ = (𝕀[M b] ⊗ₖ (O.shift c w * assocMat O.K (M c) (wordObj M w))) *
          assocMat (M b) (O.K.tensor (M c)) (wordObj M w) * (O.passFirst b c ⊗ₖ 𝕀[wordObj M w]) := by
        rw [h3]; simp only [Matrix.mul_assoc]
    _ = (𝕀[M b] ⊗ₖ assocMat (M c) O.K (wordObj M w)) *
          ((𝕀[M b] ⊗ₖ (O.pass c ⊗ₖ 𝕀[wordObj M w])) * assocMat (M b) (O.K.tensor (M c)) (wordObj M w)) *
          (O.passFirst b c ⊗ₖ 𝕀[wordObj M w]) := by
        rw [h1, h4]; simp only [Matrix.mul_assoc]
    _ = (𝕀[M b] ⊗ₖ assocMat (M c) O.K (wordObj M w)) * assocMat (M b) ((M c).tensor O.K) (wordObj M w) *
          (((𝕀[M b] ⊗ₖ O.pass c) ⊗ₖ 𝕀[wordObj M w]) * (O.passFirst b c ⊗ₖ 𝕀[wordObj M w])) := by
        rw [h2]; simp only [Matrix.mul_assoc]
    _ = O.reassocPass b c w * (O.passPair b c ⊗ₖ 𝕀[wordObj M w]) := by
        rw [kronecker_one_mul_kronecker_one]
        unfold reassocPass passPair passFirst
        simp only [Matrix.mul_assoc]

/-- The copy projections of the factors after the first two, read through the passage through the first two. -/
theorem wordTheta_two_eq (b c : β) (w : List β) (a : ℕ) (i : Fin O.r) :
    O.wordTheta (b :: c :: w) (a + 2) i =
      (O.shiftTwo b c w)ᴴ * (𝕀[M b] ⊗ₖ (𝕀[M c] ⊗ₖ O.wordTheta w a i)) * O.shiftTwo b c w := by
  unfold shiftTwo
  rw [conjTranspose_mul_conj, one_kron_conj]
  rfl

end LetterOpening

namespace OpeningMoves

variable {Mi : MirrorData R} {β : Type} {M : β → NativeObject R} {O : LetterOpening Mi M} (Q : OpeningMoves O)

/-- The lifted pair of the transport is a coisometry. -/
theorem liftPair_coiso (b c : β) : O.liftPair (Q.beta b c) * (O.liftPair (Q.beta b c))ᴴ = 1 := by
  unfold LetterOpening.liftPair
  exact coiso_mul (coiso_mul (by rw [conjTranspose_conjTranspose]; exact assocMat_iso _ _ _)
    (one_kron_coiso (Q.beta_coiso b c))) (assocMat_coiso _ _ _)

/-- The transport matrix at the first letter, in closed form. -/
theorem trMat_cons_zero (b c : β) (w : List β) :
    Q.trMat (b :: c :: w) 0 = assocMat (M (Q.tr b c)) (M b) (wordObj M w) *
      (Q.beta b c ⊗ₖ 𝕀[wordObj M w]) * (assocMat (M b) (M c) (wordObj M w))ᴴ := rfl

/-- The product matrix at the first letter, in closed form. -/
theorem prodMat_cons_zero (b c : β) (w : List β) :
    Q.prodMat (b :: c :: w) 0 = (Q.Rp b c ⊗ₖ 𝕀[wordObj M w]) * (assocMat (M b) (M c) (wordObj M w))ᴴ := rfl

/-- **The transport at the first two factors** read on the two-letter word. -/
theorem kron_trMat_zero (b c : β) (w : List β) :
    𝕀[O.K] ⊗ₖ Q.trMat (b :: c :: w) 0 =
      O.reassocThree (Q.tr b c) b w * (O.liftPair (Q.beta b c) ⊗ₖ 𝕀[wordObj M w]) * (O.reassocThree b c w)ᴴ := by
  have hc : (assocMat O.K (M (Q.tr b c)) (M b) ⊗ₖ 𝕀[wordObj M w]) * (O.liftPair (Q.beta b c) ⊗ₖ 𝕀[wordObj M w]) *
      (assocMat O.K (M b) (M c) ⊗ₖ 𝕀[wordObj M w])ᴴ = (𝕀[O.K] ⊗ₖ Q.beta b c) ⊗ₖ 𝕀[wordObj M w] := by
    rw [kron_one_mul_mul]
    congr 1
    unfold LetterOpening.liftPair
    simp only [← Matrix.mul_assoc]
    rw [assocMat_coiso, Matrix.one_mul, Matrix.mul_assoc, assocMat_coiso, Matrix.mul_one]
  have hd : assocMat O.K ((M (Q.tr b c)).tensor (M b)) (wordObj M w) *
      ((𝕀[O.K] ⊗ₖ Q.beta b c) ⊗ₖ 𝕀[wordObj M w]) * (assocMat O.K ((M b).tensor (M c)) (wordObj M w))ᴴ =
      𝕀[O.K] ⊗ₖ (Q.beta b c ⊗ₖ 𝕀[wordObj M w]) :=
    assocMat_conj (A := O.K) (B := (M b).tensor (M c)) (C := wordObj M w) (A' := O.K)
      (B' := (M (Q.tr b c)).tensor (M b)) (C' := wordObj M w) _ _ _
  rw [O.reassocThree_pentagon, O.reassocThree_pentagon]
  calc 𝕀[O.K] ⊗ₖ Q.trMat (b :: c :: w) 0
      = (𝕀[O.K] ⊗ₖ assocMat (M (Q.tr b c)) (M b) (wordObj M w)) * (𝕀[O.K] ⊗ₖ (Q.beta b c ⊗ₖ 𝕀[wordObj M w])) *
          (𝕀[O.K] ⊗ₖ assocMat (M b) (M c) (wordObj M w))ᴴ := by
        rw [one_kron_mul_mul, trMat_cons_zero]
    _ = _ := by rw [← hd, ← hc, conjTranspose_mul, conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- **The transport carries the copy projection of the first factor to that of the second** (the identity (4b)
on words). -/
theorem tr_wordTheta_zero (b c : β) (w : List β) (i : Fin O.r) :
    (𝕀[O.K] ⊗ₖ Q.trMat (b :: c :: w) 0) * O.wordTheta (b :: c :: w) 0 i * (𝕀[O.K] ⊗ₖ Q.trMat (b :: c :: w) 0)ᴴ =
      O.wordTheta (Q.tr b c :: b :: w) 1 i := by
  rw [Q.kron_trMat_zero, O.wordTheta_zero_eq, O.wordTheta_one_eq]
  calc O.reassocThree (Q.tr b c) b w * (O.liftPair (Q.beta b c) ⊗ₖ 𝕀[wordObj M w]) * (O.reassocThree b c w)ᴴ *
        (O.reassocThree b c w * ((O.theta b i ⊗ₖ 𝕀[M c]) ⊗ₖ 𝕀[wordObj M w]) * (O.reassocThree b c w)ᴴ) *
        (O.reassocThree (Q.tr b c) b w * (O.liftPair (Q.beta b c) ⊗ₖ 𝕀[wordObj M w]) * (O.reassocThree b c w)ᴴ)ᴴ
      = O.reassocThree (Q.tr b c) b w * ((O.liftPair (Q.beta b c) ⊗ₖ 𝕀[wordObj M w]) *
          ((O.reassocThree b c w)ᴴ * O.reassocThree b c w) * ((O.theta b i ⊗ₖ 𝕀[M c]) ⊗ₖ 𝕀[wordObj M w]) *
          ((O.reassocThree b c w)ᴴ * O.reassocThree b c w) * (O.liftPair (Q.beta b c) ⊗ₖ 𝕀[wordObj M w])ᴴ) *
          (O.reassocThree (Q.tr b c) b w)ᴴ := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
    _ = O.reassocThree (Q.tr b c) b w * (O.theta2 (Q.tr b c) b i ⊗ₖ 𝕀[wordObj M w]) *
          (O.reassocThree (Q.tr b c) b w)ᴴ := by
        rw [O.reassocThree_iso, Matrix.mul_one, Matrix.mul_one, kron_one_mul_mul, Q.beta_theta,
          Matrix.mul_assoc (O.theta2 (Q.tr b c) b i), Q.liftPair_coiso, Matrix.mul_one]

/-- The transport of the first two letters past the frame and the rest of the word. -/
def trPast (b c : β) (w : List β) :
    Matrix ((M (Q.tr b c)).tensor ((M b).tensor (O.K.tensor (wordObj M w)))).X
      ((M b).tensor ((M c).tensor (O.K.tensor (wordObj M w)))).X ℂ :=
  assocMat (M (Q.tr b c)) (M b) (O.K.tensor (wordObj M w)) * (Q.beta b c ⊗ₖ 𝕀[O.K.tensor (wordObj M w)]) *
    (assocMat (M b) (M c) (O.K.tensor (wordObj M w)))ᴴ

/-- Conjugating by the reassociated pass, in closed form. -/
theorem reassocPass_conj (b c : β) (w : List β) :
    O.reassocPass (Q.tr b c) b w * ((assocMat (M (Q.tr b c)) (M b) O.K * (Q.beta b c ⊗ₖ 𝕀[O.K]) *
      (assocMat (M b) (M c) O.K)ᴴ) ⊗ₖ 𝕀[wordObj M w]) * (O.reassocPass b c w)ᴴ = Q.trPast b c w := by
  have h1 : (assocMat (M (Q.tr b c)) (M b) O.K ⊗ₖ 𝕀[wordObj M w])ᴴ *
      ((assocMat (M (Q.tr b c)) (M b) O.K * (Q.beta b c ⊗ₖ 𝕀[O.K]) * (assocMat (M b) (M c) O.K)ᴴ) ⊗ₖ
        𝕀[wordObj M w]) * (assocMat (M b) (M c) O.K ⊗ₖ 𝕀[wordObj M w]) =
      (Q.beta b c ⊗ₖ 𝕀[O.K]) ⊗ₖ 𝕀[wordObj M w] := by
    rw [kron_one_conj]
    congr 1
    simp only [← Matrix.mul_assoc]
    rw [assocMat_iso, Matrix.one_mul, Matrix.mul_assoc, assocMat_iso, Matrix.mul_one]
  have h2 : assocMat ((M (Q.tr b c)).tensor (M b)) O.K (wordObj M w) *
      ((Q.beta b c ⊗ₖ 𝕀[O.K]) ⊗ₖ 𝕀[wordObj M w]) * (assocMat ((M b).tensor (M c)) O.K (wordObj M w))ᴴ =
      Q.beta b c ⊗ₖ 𝕀[O.K.tensor (wordObj M w)] := by
    rw [assocMat_conj (A := (M b).tensor (M c)) (B := O.K) (C := wordObj M w) (A' := (M (Q.tr b c)).tensor (M b))
      (B' := O.K) (C' := wordObj M w), Matrix.one_kronecker_one]
  rw [O.reassocPass_eq, O.reassocPass_eq]
  calc _ = assocMat (M (Q.tr b c)) (M b) (O.K.tensor (wordObj M w)) *
        (assocMat ((M (Q.tr b c)).tensor (M b)) O.K (wordObj M w) *
          ((assocMat (M (Q.tr b c)) (M b) O.K ⊗ₖ 𝕀[wordObj M w])ᴴ *
            ((assocMat (M (Q.tr b c)) (M b) O.K * (Q.beta b c ⊗ₖ 𝕀[O.K]) * (assocMat (M b) (M c) O.K)ᴴ) ⊗ₖ
              𝕀[wordObj M w]) * (assocMat (M b) (M c) O.K ⊗ₖ 𝕀[wordObj M w])) *
          (assocMat ((M b).tensor (M c)) O.K (wordObj M w))ᴴ) *
        (assocMat (M b) (M c) (O.K.tensor (wordObj M w)))ᴴ := by
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
    _ = Q.trPast b c w := by rw [h1, h2]; rfl

/-- **The transport is natural for the passage of the frame through the first two factors.** -/
theorem shiftTwo_trMat (b c : β) (w : List β) :
    O.shiftTwo (Q.tr b c) b w * (𝕀[O.K] ⊗ₖ Q.trMat (b :: c :: w) 0) = Q.trPast b c w * O.shiftTwo b c w := by
  have hPP := mul_conjTranspose_of_intertwine (O.reassocThree_coiso b c w) (O.reassocPass_iso b c w)
    (O.shiftTwo_reassocThree b c w).symm
  have h3 : (assocMat (M (Q.tr b c)) (M b) O.K * (Q.beta b c ⊗ₖ 𝕀[O.K]) * (assocMat (M b) (M c) O.K)ᴴ *
      O.passPair b c) ⊗ₖ 𝕀[wordObj M w] =
      ((assocMat (M (Q.tr b c)) (M b) O.K * (Q.beta b c ⊗ₖ 𝕀[O.K]) * (assocMat (M b) (M c) O.K)ᴴ) ⊗ₖ
        𝕀[wordObj M w]) * (O.passPair b c ⊗ₖ 𝕀[wordObj M w]) := (kronecker_one_mul_kronecker_one _ _).symm
  calc O.shiftTwo (Q.tr b c) b w * (𝕀[O.K] ⊗ₖ Q.trMat (b :: c :: w) 0)
      = (O.shiftTwo (Q.tr b c) b w * O.reassocThree (Q.tr b c) b w) *
          (O.liftPair (Q.beta b c) ⊗ₖ 𝕀[wordObj M w]) * (O.reassocThree b c w)ᴴ := by
        rw [Q.kron_trMat_zero b c w]; simp only [Matrix.mul_assoc]
    _ = O.reassocPass (Q.tr b c) b w * ((O.passPair (Q.tr b c) b * O.liftPair (Q.beta b c)) ⊗ₖ
          𝕀[wordObj M w]) * (O.reassocThree b c w)ᴴ := by
        rw [O.shiftTwo_reassocThree, Matrix.mul_assoc (O.reassocPass (Q.tr b c) b w),
          kronecker_one_mul_kronecker_one]
    _ = O.reassocPass (Q.tr b c) b w * ((assocMat (M (Q.tr b c)) (M b) O.K * (Q.beta b c ⊗ₖ 𝕀[O.K]) *
          (assocMat (M b) (M c) O.K)ᴴ) ⊗ₖ 𝕀[wordObj M w]) *
          ((O.passPair b c ⊗ₖ 𝕀[wordObj M w]) * (O.reassocThree b c w)ᴴ) := by
        rw [Q.beta_pass, h3]; simp only [Matrix.mul_assoc]
    _ = (O.reassocPass (Q.tr b c) b w * ((assocMat (M (Q.tr b c)) (M b) O.K * (Q.beta b c ⊗ₖ 𝕀[O.K]) *
          (assocMat (M b) (M c) O.K)ᴴ) ⊗ₖ 𝕀[wordObj M w]) * (O.reassocPass b c w)ᴴ) * O.shiftTwo b c w := by
        rw [hPP]; simp only [Matrix.mul_assoc]
    _ = Q.trPast b c w * O.shiftTwo b c w := by rw [Q.reassocPass_conj]

/-- Conjugating by the transport past a word moves the identity factors. -/
theorem trPast_conj (b c : β) (w : List β)
    (Z : Matrix (O.K.tensor (wordObj M w)).X (O.K.tensor (wordObj M w)).X ℂ) :
    Q.trPast b c w * (𝕀[M b] ⊗ₖ (𝕀[M c] ⊗ₖ Z)) * (Q.trPast b c w)ᴴ = 𝕀[M (Q.tr b c)] ⊗ₖ (𝕀[M b] ⊗ₖ Z) := by
  have h1 : (assocMat (M b) (M c) (O.K.tensor (wordObj M w)))ᴴ * (𝕀[M b] ⊗ₖ (𝕀[M c] ⊗ₖ Z)) *
      assocMat (M b) (M c) (O.K.tensor (wordObj M w)) = (𝕀[M b] ⊗ₖ 𝕀[M c]) ⊗ₖ Z :=
    assocMat_conj' (A := M b) (B := M c) (C := O.K.tensor (wordObj M w)) (A' := M b) (B' := M c)
      (C' := O.K.tensor (wordObj M w)) _ _ _
  have h2 : (Q.beta b c ⊗ₖ 𝕀[O.K.tensor (wordObj M w)]) * ((𝕀[M b] ⊗ₖ 𝕀[M c]) ⊗ₖ Z) *
      (Q.beta b c ⊗ₖ 𝕀[O.K.tensor (wordObj M w)])ᴴ = (𝕀[M (Q.tr b c)] ⊗ₖ 𝕀[M b]) ⊗ₖ Z := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
    congr 1
    rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Q.beta_coiso]
  have h3 : assocMat (M (Q.tr b c)) (M b) (O.K.tensor (wordObj M w)) * ((𝕀[M (Q.tr b c)] ⊗ₖ 𝕀[M b]) ⊗ₖ Z) *
      (assocMat (M (Q.tr b c)) (M b) (O.K.tensor (wordObj M w)))ᴴ = 𝕀[M (Q.tr b c)] ⊗ₖ (𝕀[M b] ⊗ₖ Z) :=
    assocMat_conj (A := M (Q.tr b c)) (B := M b) (C := O.K.tensor (wordObj M w)) (A' := M (Q.tr b c))
      (B' := M b) (C' := O.K.tensor (wordObj M w)) _ _ _
  unfold trPast
  rw [mul_conj_conjTranspose, mul_conj_conjTranspose, conjTranspose_conjTranspose, h1, h2, h3]

/-- **The transport fixes the copy projections of the factors after the first two.** -/
theorem tr_wordTheta_two (b c : β) (w : List β) (a : ℕ) (i : Fin O.r) :
    (𝕀[O.K] ⊗ₖ Q.trMat (b :: c :: w) 0) * O.wordTheta (b :: c :: w) (a + 2) i *
      (𝕀[O.K] ⊗ₖ Q.trMat (b :: c :: w) 0)ᴴ = O.wordTheta (Q.tr b c :: b :: w) (a + 2) i := by
  rw [O.wordTheta_two_eq, O.wordTheta_two_eq,
    conj_of_intertwine (O.shiftTwo_coiso b c w) (O.shiftTwo_iso (Q.tr b c) b w) (Q.shiftTwo_trMat b c w),
    Q.trPast_conj]

/-- **The product at the first two factors** read on the two-letter word. -/
theorem kron_prodMat_zero (b c : β) (w : List β) :
    𝕀[O.K] ⊗ₖ Q.prodMat (b :: c :: w) 0 =
      assocMat O.K (M (Q.prod b c)) (wordObj M w) * (O.liftOne (Q.Rp b c) ⊗ₖ 𝕀[wordObj M w]) *
        (O.reassocThree b c w)ᴴ := by
  have h1 : (O.liftOne (Q.Rp b c) ⊗ₖ 𝕀[wordObj M w]) * (assocMat O.K (M b) (M c) ⊗ₖ 𝕀[wordObj M w])ᴴ =
      (𝕀[O.K] ⊗ₖ Q.Rp b c) ⊗ₖ 𝕀[wordObj M w] := by
    rw [conjTranspose_kronecker, conjTranspose_one, kronecker_one_mul_kronecker_one]
    unfold LetterOpening.liftOne
    rw [Matrix.mul_assoc, assocMat_coiso, Matrix.mul_one]
  have h2 : assocMat O.K (M (Q.prod b c)) (wordObj M w) * ((𝕀[O.K] ⊗ₖ Q.Rp b c) ⊗ₖ 𝕀[wordObj M w]) *
      (assocMat O.K ((M b).tensor (M c)) (wordObj M w))ᴴ = 𝕀[O.K] ⊗ₖ (Q.Rp b c ⊗ₖ 𝕀[wordObj M w]) :=
    assocMat_conj (A := O.K) (B := (M b).tensor (M c)) (C := wordObj M w) (A' := O.K) (B' := M (Q.prod b c))
      (C' := wordObj M w) _ _ _
  rw [O.reassocThree_pentagon, conjTranspose_mul, conjTranspose_mul]
  calc 𝕀[O.K] ⊗ₖ Q.prodMat (b :: c :: w) 0
      = (𝕀[O.K] ⊗ₖ (Q.Rp b c ⊗ₖ 𝕀[wordObj M w])) * (𝕀[O.K] ⊗ₖ assocMat (M b) (M c) (wordObj M w))ᴴ := by
        rw [conjTranspose_kronecker, conjTranspose_one, one_kronecker_mul_one_kronecker, prodMat_cons_zero]
    _ = _ := by rw [← h2, ← h1]; simp only [Matrix.mul_assoc]

/-- **The product is isometric on the matching copies of the first two factors** (the identity (4a) on words). -/
theorem prod_wordTheta_zero (b c : β) (w : List β) (i : Fin O.r) :
    (𝕀[O.K] ⊗ₖ Q.prodMat (b :: c :: w) 0)ᴴ * (𝕀[O.K] ⊗ₖ Q.prodMat (b :: c :: w) 0) *
      (O.wordTheta (b :: c :: w) 0 i * O.wordTheta (b :: c :: w) 1 i) =
      O.wordTheta (b :: c :: w) 0 i * O.wordTheta (b :: c :: w) 1 i := by
  rw [Q.kron_prodMat_zero, O.wordTheta_zero_eq, O.wordTheta_one_eq, conj_mul_conj' _ (O.reassocThree_iso b c w),
    kronecker_one_mul_kronecker_one,
    conjTranspose_mul_self_conj (assocMat_iso O.K (M (Q.prod b c)) (wordObj M w)), conjTranspose_kronecker,
    conjTranspose_one, kronecker_one_mul_kronecker_one, conj_mul_conj' _ (O.reassocThree_iso b c w),
    kronecker_one_mul_kronecker_one, Q.Rp_match]

end OpeningMoves

end SymPlGH.Even.Support
