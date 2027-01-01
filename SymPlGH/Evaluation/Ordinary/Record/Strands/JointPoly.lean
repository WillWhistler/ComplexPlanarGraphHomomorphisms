module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TableFibreAlg

@[expose] public section

attribute [local simp] Function.swap

/-!
# Joint polynomial readings at two points

See Theorem 17.1 and Lemma 17.29. Two numbers, vectors or matrices are **jointly polynomial** at two
points `z` and `w` of finitely
many entries (`JNum`, `JVec`, `JMat`) when they are the values at `z` and at `w` of one function given by polynomials
with algebraic coefficients in the entries and their conjugates. Joint polynomiality is closed under the matrix
operations: sums, products, scalars, conjugates, transposes, Kronecker products, block-diagonal matrices, matrix-vector
products, relative tensor products of vectors and finite sums. When every polynomial identity of `z` holds at `w`,
an equality of two jointly polynomial values at `z` holds at `w` (`JNum.eq_of`, `JVec.eq_of`, `JMat.eq_of`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word Matrix
open SymPlGH.Evaluation.Odd.Record.AlgebraicReading
open scoped Matrix Kronecker

variable {σ : Type} (z w : σ → ℂ)

/-- **Two numbers are the values at `z` and at `w` of one polynomial function with algebraic coefficients.** -/
def JNum (a b : ℂ) : Prop := ∃ E : (σ → ℂ) → ℂ, AlgPoly E ∧ E z = a ∧ E w = b

/-- **Two vectors are the values at `z` and at `w` of one polynomial vector function.** -/
def JVec {ι : Type} (u v : ι → ℂ) : Prop :=
  ∃ E : (σ → ℂ) → ι → ℂ, (∀ i, AlgPoly fun x => E x i) ∧ E z = u ∧ E w = v

/-- **Two matrices are the values at `z` and at `w` of one polynomial matrix function.** -/
def JMat {m n : Type} (A B : Matrix m n ℂ) : Prop :=
  ∃ E : (σ → ℂ) → Matrix m n ℂ, AlgPolyMat E ∧ E z = A ∧ E w = B

variable {z w}

/-! ## Numbers -/

/-- Algebraic constants are joint readings. -/
theorem JNum.const {c : ℂ} (hc : IsAlgebraic ℚ c) : JNum z w c c := ⟨fun _ => c, algPoly_const c hc, rfl, rfl⟩

/-- The coordinates are joint readings. -/
theorem JNum.var (i : σ) : JNum z w (z i) (w i) := ⟨fun x => x i, algPoly_entry i, rfl, rfl⟩

/-- Joint readings are closed under sums. -/
theorem JNum.add {a b a' b' : ℂ} (h : JNum z w a b) (h' : JNum z w a' b') : JNum z w (a + a') (b + b') := by
  obtain ⟨E, hE, rfl, rfl⟩ := h
  obtain ⟨E', hE', rfl, rfl⟩ := h'
  exact ⟨fun x => E x + E' x, hE.add hE', rfl, rfl⟩

/-- Joint readings are closed under products. -/
theorem JNum.mul {a b a' b' : ℂ} (h : JNum z w a b) (h' : JNum z w a' b') : JNum z w (a * a') (b * b') := by
  obtain ⟨E, hE, rfl, rfl⟩ := h
  obtain ⟨E', hE', rfl, rfl⟩ := h'
  exact ⟨fun x => E x * E' x, hE.mul hE', rfl, rfl⟩

/-- Joint readings are closed under differences. -/
theorem JNum.sub {a b a' b' : ℂ} (h : JNum z w a b) (h' : JNum z w a' b') : JNum z w (a - a') (b - b') := by
  obtain ⟨E, hE, rfl, rfl⟩ := h
  obtain ⟨E', hE', rfl, rfl⟩ := h'
  exact ⟨fun x => E x - E' x, hE.sub hE', rfl, rfl⟩

/-- Joint readings are closed under conjugation. -/
theorem JNum.star {a b : ℂ} (h : JNum z w a b) : JNum z w (star a) (star b) := by
  obtain ⟨E, hE, rfl, rfl⟩ := h
  exact ⟨fun x => (starRingEnd ℂ) (E x), hE.conj, rfl, rfl⟩

/-- Joint readings are closed under finite sums. -/
theorem JNum.sum {ι : Type} (s : Finset ι) {a b : ι → ℂ} (h : ∀ i ∈ s, JNum z w (a i) (b i)) :
    JNum z w (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact JNum.const isAlgebraic_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Joint readings are closed under `if`. -/
theorem JNum.ite (p : Prop) [Decidable p] {a b a' b' : ℂ} (h : JNum z w a b) (h' : JNum z w a' b') :
    JNum z w (if p then a else a') (if p then b else b') := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
    exact h
  · simp only [hp, ↓reduceIte]
    exact h'

/-- **An equality of jointly polynomial numbers at `z` holds at `w`** when every polynomial identity of `z` holds at
`w`. -/
theorem JNum.eq_of (htr : ∀ P : (σ → ℂ) → ℂ, AlgPoly P → P z = 0 → P w = 0) {a b a' b' : ℂ} (h : JNum z w a b)
    (h' : JNum z w a' b') (he : a = a') : b = b' := by
  obtain ⟨E, hE, rfl, rfl⟩ := h
  obtain ⟨E', hE', rfl, rfl⟩ := h'
  exact sub_eq_zero.mp (htr (fun x => E x - E' x) (hE.sub hE') (sub_eq_zero.mpr he))

/-! ## Vectors -/

/-- A vector of joint readings is a joint vector. -/
theorem JVec.of {ι : Type} {u v : ι → ℂ} (h : ∀ i, JNum z w (u i) (v i)) : JVec z w u v := by
  choose E hE hz hw using h
  exact ⟨fun x i => E i x, hE, funext hz, funext hw⟩

/-- The entries of a joint vector are joint readings. -/
theorem JVec.entry {ι : Type} {u v : ι → ℂ} (h : JVec z w u v) (i : ι) : JNum z w (u i) (v i) := by
  obtain ⟨E, hE, rfl, rfl⟩ := h
  exact ⟨fun x => E x i, hE i, rfl, rfl⟩

/-- Algebraic constant vectors are joint vectors. -/
theorem JVec.const {ι : Type} {u : ι → ℂ} (hu : ∀ i, IsAlgebraic ℚ (u i)) : JVec z w u u :=
  JVec.of fun i => JNum.const (hu i)

/-- Basis vectors are joint vectors. -/
theorem JVec.single {ι : Type} [DecidableEq ι] (i : ι) : JVec z w (Pi.single i 1) (Pi.single i 1) :=
  JVec.of fun j => by
    rw [Pi.single_apply]
    exact JNum.ite _ (JNum.const isAlgebraic_one) (JNum.const isAlgebraic_zero)

/-- Joint vectors are closed under sums. -/
theorem JVec.add {ι : Type} {u v u' v' : ι → ℂ} (h : JVec z w u v) (h' : JVec z w u' v') :
    JVec z w (u + u') (v + v') :=
  JVec.of fun i => (h.entry i).add (h'.entry i)

/-- Joint vectors are closed under joint scalar multiples. -/
theorem JVec.smul {ι : Type} {a b : ℂ} {u v : ι → ℂ} (ha : JNum z w a b) (h : JVec z w u v) :
    JVec z w (a • u) (b • v) :=
  JVec.of fun i => ha.mul (h.entry i)

/-- Joint vectors are closed under finite sums. -/
theorem JVec.sum {ι κ : Type} (s : Finset κ) {u v : κ → ι → ℂ} (h : ∀ k ∈ s, JVec z w (u k) (v k)) :
    JVec z w (∑ k ∈ s, u k) (∑ k ∈ s, v k) :=
  JVec.of fun i => by
    rw [Finset.sum_apply, Finset.sum_apply]
    exact JNum.sum s fun k hk => (h k hk).entry i

/-- **An equality of jointly polynomial vectors at `z` holds at `w`.** -/
theorem JVec.eq_of (htr : ∀ P : (σ → ℂ) → ℂ, AlgPoly P → P z = 0 → P w = 0) {ι : Type} {u v u' v' : ι → ℂ}
    (h : JVec z w u v) (h' : JVec z w u' v') (he : u = u') : v = v' :=
  funext fun i => JNum.eq_of htr (h.entry i) (h'.entry i) (congrFun he i)

/-! ## Matrices -/

/-- A matrix of joint readings is a joint matrix. -/
theorem JMat.of {m n : Type} {A B : Matrix m n ℂ} (h : ∀ i j, JNum z w (A i j) (B i j)) : JMat z w A B := by
  choose E hE hz hw using h
  exact ⟨fun x => Matrix.of fun i j => E i j x, fun i j => hE i j, by ext i j; exact hz i j,
    by ext i j; exact hw i j⟩

/-- The entries of a joint matrix are joint readings. -/
theorem JMat.entry {m n : Type} {A B : Matrix m n ℂ} (h : JMat z w A B) (i : m) (j : n) :
    JNum z w (A i j) (B i j) := by
  obtain ⟨E, hE, rfl, rfl⟩ := h
  exact ⟨fun x => E x i j, hE i j, rfl, rfl⟩

/-- Algebraic constant matrices are joint matrices. -/
theorem JMat.const {m n : Type} {A : Matrix m n ℂ} (hA : ∀ i j, IsAlgebraic ℚ (A i j)) : JMat z w A A :=
  ⟨fun _ => A, algPolyMat_const A hA, rfl, rfl⟩

/-- The identity is a joint matrix. -/
theorem JMat.one {m : Type} [DecidableEq m] : JMat z w (1 : Matrix m m ℂ) 1 :=
  ⟨fun _ => 1, algPolyMat_one, rfl, rfl⟩

/-- The zero matrix is a joint matrix. -/
theorem JMat.zero {m n : Type} : JMat z w (0 : Matrix m n ℂ) 0 :=
  JMat.const fun _ _ => isAlgebraic_zero

/-- Joint matrices are closed under sums. -/
theorem JMat.add {m n : Type} {A B A' B' : Matrix m n ℂ} (h : JMat z w A B) (h' : JMat z w A' B') :
    JMat z w (A + A') (B + B') := by
  obtain ⟨E, hE, rfl, rfl⟩ := h
  obtain ⟨E', hE', rfl, rfl⟩ := h'
  exact ⟨fun x => E x + E' x, hE.add hE', rfl, rfl⟩

/-- Joint matrices are closed under differences. -/
theorem JMat.sub {m n : Type} {A B A' B' : Matrix m n ℂ} (h : JMat z w A B) (h' : JMat z w A' B') :
    JMat z w (A - A') (B - B') :=
  JMat.of fun i j => by
    rw [Matrix.sub_apply, Matrix.sub_apply]
    exact (h.entry i j).sub (h'.entry i j)

/-- Joint matrices are closed under products. -/
theorem JMat.mul {m n p : Type} [Fintype n] {A B : Matrix m n ℂ} {A' B' : Matrix n p ℂ} (h : JMat z w A B)
    (h' : JMat z w A' B') : JMat z w (A * A') (B * B') := by
  obtain ⟨E, hE, rfl, rfl⟩ := h
  obtain ⟨E', hE', rfl, rfl⟩ := h'
  exact ⟨fun x => E x * E' x, hE.mul hE', rfl, rfl⟩

/-- Joint matrices are closed under joint scalar multiples. -/
theorem JMat.smul {m n : Type} {a b : ℂ} {A B : Matrix m n ℂ} (ha : JNum z w a b) (h : JMat z w A B) :
    JMat z w (a • A) (b • B) :=
  JMat.of fun i j => by
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    exact ha.mul (h.entry i j)

/-- Joint matrices are closed under Kronecker products. -/
theorem JMat.kron {m n m' n' : Type} {A B : Matrix m n ℂ} {A' B' : Matrix m' n' ℂ} (h : JMat z w A B)
    (h' : JMat z w A' B') : JMat z w (A ⊗ₖ A') (B ⊗ₖ B') := by
  obtain ⟨E, hE, rfl, rfl⟩ := h
  obtain ⟨E', hE', rfl, rfl⟩ := h'
  exact ⟨fun x => E x ⊗ₖ E' x, hE.kron hE', rfl, rfl⟩

/-- Joint matrices are closed under adjoints. -/
theorem JMat.conjTranspose {m n : Type} {A B : Matrix m n ℂ} (h : JMat z w A B) : JMat z w Aᴴ Bᴴ := by
  obtain ⟨E, hE, rfl, rfl⟩ := h
  exact ⟨fun x => (E x)ᴴ, hE.conjTranspose, rfl, rfl⟩

/-- Joint matrices are closed under transposes. -/
theorem JMat.transpose {m n : Type} {A B : Matrix m n ℂ} (h : JMat z w A B) : JMat z w Aᵀ Bᵀ := by
  obtain ⟨E, hE, rfl, rfl⟩ := h
  exact ⟨fun x => (E x)ᵀ, hE.transpose, rfl, rfl⟩

/-- Joint matrices are closed under reindexing. -/
theorem JMat.submatrix {m n m' n' : Type} {A B : Matrix m n ℂ} (h : JMat z w A B) (r : m' → m) (c : n' → n) :
    JMat z w (A.submatrix r c) (B.submatrix r c) := by
  obtain ⟨E, hE, rfl, rfl⟩ := h
  exact ⟨fun x => (E x).submatrix r c, hE.submatrix r c, rfl, rfl⟩

/-- Block-diagonal matrices of joint matrices are joint matrices. -/
theorem JMat.blockDiagonal' {o : Type} [DecidableEq o] {m n : o → Type} {A B : ∀ k, Matrix (m k) (n k) ℂ}
    (h : ∀ k, JMat z w (A k) (B k)) : JMat z w (Matrix.blockDiagonal' A) (Matrix.blockDiagonal' B) := by
  choose E hE hz hw using h
  refine ⟨fun x => Matrix.blockDiagonal' fun k => E k x, algPolyMat_blockDiagonal' hE, ?_, ?_⟩
  · simp only [hz]
  · simp only [hw]

/-- Joint matrices are closed under finite sums. -/
theorem JMat.sum {m n κ : Type} (s : Finset κ) {A B : κ → Matrix m n ℂ} (h : ∀ k ∈ s, JMat z w (A k) (B k)) :
    JMat z w (∑ k ∈ s, A k) (∑ k ∈ s, B k) :=
  JMat.of fun i j => by
    rw [Matrix.sum_apply, Matrix.sum_apply]
    exact JNum.sum s fun k hk => (h k hk).entry i j

/-- A joint matrix applied to a joint vector is a joint vector. -/
theorem JMat.mulVec {m n : Type} [Fintype n] {A B : Matrix m n ℂ} {u v : n → ℂ} (h : JMat z w A B)
    (h' : JVec z w u v) : JVec z w (A *ᵥ u) (B *ᵥ v) :=
  JVec.of fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact JNum.sum _ fun j _ => (h.entry i j).mul (h'.entry j)

/-- **An equality of jointly polynomial matrices at `z` holds at `w`.** -/
theorem JMat.eq_of (htr : ∀ P : (σ → ℂ) → ℂ, AlgPoly P → P z = 0 → P w = 0) {m n : Type} {A B A' B' : Matrix m n ℂ}
    (h : JMat z w A B) (h' : JMat z w A' B') (he : A = A') : B = B' := by
  ext i j
  exact JNum.eq_of htr (h.entry i j) (h'.entry i j) (by rw [he])

/-! ## Relative tensor products of vectors -/

/-- The relative tensor of joint vectors is a joint vector. -/
theorem JVec.relTensor {J₀ : Type} [DecidableEq J₀] {I₁ I₂ : J₀ → Type} (b : J₀) {x x' : I₁ b → ℂ}
    {y y' : I₂ b → ℂ} (hx : JVec z w x x') (hy : JVec z w y y') :
    JVec z w (relTensorVec (I₁ := I₁) (I₂ := I₂) b x y) (relTensorVec (I₁ := I₁) (I₂ := I₂) b x' y') :=
  JVec.of fun p => by
    obtain ⟨b', i, j⟩ := p
    by_cases hb : b' = b
    · subst hb
      rw [relTensorVec_apply_same, relTensorVec_apply_same]
      exact (hx.entry i).mul (hy.entry j)
    · have e : ∀ (u : I₁ b → ℂ) (v : I₂ b → ℂ),
          relTensorVec (I₁ := I₁) (I₂ := I₂) b u v ⟨b', (i, j)⟩ = 0 := fun u v => by
        simp only [relTensorVec, hb, dite_false]
      rw [e, e]
      exact JNum.const isAlgebraic_zero

end SymPlGH.Evaluation.Ordinary
