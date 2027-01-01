module

public import SymPlGH.Evaluation.Odd.Chains.BimTensor

/-!
# Flat coordinates of iterated balanced products

Section 43 (adjacent projections commute by the commuting actions, so the products are associative on
simultaneous ranges). For a bracketing `w` of bimodules
(`BimTree`), the iterated balanced product `w.obj` sits isometrically in the Kronecker product
of its letters: `w.Q : ℂ^{w.obj} → ℂ^{letters}` with `Q_{u v} = (Q_u ⊗ Q_v) E_{uv}` (`BimTree.Q`).
It is an isometry (`Q_iso`), it carries the outer actions of `w.obj` to the actions of the
first and last letters (`Q_left`, `Q_right`), and its range projection `Q Q^*` is the product of
the balancing projections of adjacent letters (`Q_range`, `BimTree.P`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory Matrix MulOpposite
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

section Steps

variable {a a' b b' : Type*} [Fintype a] [Fintype a'] [Fintype b] [Fintype b'] [DecidableEq a]
  [DecidableEq a'] [DecidableEq b] [DecidableEq b'] {r : ℕ}

/-- For isometries `A`, `B`, `E`, the composite `(A ⊗ₖ B) E` is an isometry. -/
theorem bim_iso_step (A : Matrix a a' ℂ) (B : Matrix b b' ℂ) (E : Matrix (a' × b') (Fin r) ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (hE : Eᴴ * E = 1) :
    ((A ⊗ₖ B) * E)ᴴ * ((A ⊗ₖ B) * E) = 1 := by
  rw [conjTranspose_mul, conjTranspose_kronecker, Matrix.mul_assoc, ← Matrix.mul_assoc _ (A ⊗ₖ B),
    ← mul_kronecker_mul, hA, hB, one_kronecker_one, Matrix.one_mul, hE]

/-- The intertwining step: `(A ⊗ B) E` carries the compression of `X ⊗ 1` to `Y ⊗ 1` when
`A X = Y A` and `X ⊗ 1` commutes with `Π = E E^*`. -/
theorem bim_left_step (A : Matrix a a' ℂ) (B : Matrix b b' ℂ) (E : Matrix (a' × b') (Fin r) ℂ)
    (X : Matrix a' a' ℂ) (Y : Matrix a a ℂ) (Pi : Matrix (a' × b') (a' × b') ℂ)
    (hE : E * Eᴴ = Pi) (iE : Eᴴ * E = 1) (hX : Pi * (X ⊗ₖ 1) = (X ⊗ₖ 1) * Pi)
    (hAX : A * X = Y * A) :
    (A ⊗ₖ B) * E * (Eᴴ * (X ⊗ₖ (1 : Matrix b' b' ℂ)) * E) =
      (Y ⊗ₖ (1 : Matrix b b ℂ)) * ((A ⊗ₖ B) * E) := by
  have hPE : Pi * E = E := by rw [← hE, Matrix.mul_assoc, iE, Matrix.mul_one]
  calc (A ⊗ₖ B) * E * (Eᴴ * (X ⊗ₖ (1 : Matrix b' b' ℂ)) * E)
      = (A ⊗ₖ B) * ((E * Eᴴ) * (X ⊗ₖ 1)) * E := by simp only [Matrix.mul_assoc]
    _ = (A ⊗ₖ B) * (X ⊗ₖ 1) * (Pi * E) := by rw [hE, hX]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hPE, ← mul_kronecker_mul, hAX, Matrix.mul_one, ← Matrix.one_mul B, mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_assoc]

/-- Matrix step for the flat right action of a tree, under the range and commutation hypotheses on
    `E`. -/
theorem bim_right_step (A : Matrix a a' ℂ) (B : Matrix b b' ℂ) (E : Matrix (a' × b') (Fin r) ℂ)
    (X : Matrix b' b' ℂ) (Y : Matrix b b ℂ) (Pi : Matrix (a' × b') (a' × b') ℂ)
    (hE : E * Eᴴ = Pi) (iE : Eᴴ * E = 1) (hX : Pi * (1 ⊗ₖ X) = (1 ⊗ₖ X) * Pi)
    (hBX : B * X = Y * B) :
    (A ⊗ₖ B) * E * (Eᴴ * ((1 : Matrix a' a' ℂ) ⊗ₖ X) * E) =
      ((1 : Matrix a a ℂ) ⊗ₖ Y) * ((A ⊗ₖ B) * E) := by
  have hPE : Pi * E = E := by rw [← hE, Matrix.mul_assoc, iE, Matrix.mul_one]
  calc (A ⊗ₖ B) * E * (Eᴴ * ((1 : Matrix a' a' ℂ) ⊗ₖ X) * E)
      = (A ⊗ₖ B) * ((E * Eᴴ) * (1 ⊗ₖ X)) * E := by simp only [Matrix.mul_assoc]
    _ = (A ⊗ₖ B) * (1 ⊗ₖ X) * (Pi * E) := by rw [hE, hX]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hPE, ← mul_kronecker_mul, hBX, Matrix.mul_one, ← Matrix.one_mul A, mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_assoc]

/-- Matrix step for the range projection of a tree embedding, under the hypothesis that the range
    of `E` is a sum of products. -/
theorem bim_range_step {n : ℕ} (A : Matrix a a' ℂ) (B : Matrix b b' ℂ) (E : Matrix (a' × b') (Fin r) ℂ)
    (X : Fin n → Matrix a' a' ℂ) (Y : Fin n → Matrix b' b' ℂ) (X' : Fin n → Matrix a a ℂ)
    (Y' : Fin n → Matrix b b ℂ) (hE : E * Eᴴ = ∑ i, X i ⊗ₖ Y i) (hX : ∀ i, A * X i = X' i * A)
    (hY : ∀ i, B * Y i = Y' i * B) :
    (A ⊗ₖ B) * E * ((A ⊗ₖ B) * E)ᴴ = ∑ i, (X' i * (A * Aᴴ)) ⊗ₖ (Y' i * (B * Bᴴ)) := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E, hE, Matrix.sum_mul,
    Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, ← Matrix.mul_assoc,
    hX, ← Matrix.mul_assoc B, hY, Matrix.mul_assoc, Matrix.mul_assoc]

end Steps

variable (F) in
/-- A bracketing of bimodules. -/
inductive BimTree : Type 1
  | leaf (M : BimCat F) : BimTree
  | node (u v : BimTree) : BimTree

namespace BimTree

open BimCat

/-- The iterated balanced product. -/
@[reducible] def obj : BimTree F → BimCat F
  | leaf M => M
  | node u v => tensorObj (obj u) (obj v)

/-- The coordinates of the Kronecker product of the letters. -/
@[reducible] def Ix : BimTree F → Type
  | leaf M => M.bim.ι
  | node u v => Ix u × Ix v

/-- The flat index set of every balanced-product tree is finite. -/
instance ixFintype : (w : BimTree F) → Fintype (Ix w)
  | leaf M => inferInstanceAs (Fintype M.bim.ι)
  | node u v => by
    letI := ixFintype u; letI := ixFintype v
    exact inferInstanceAs (Fintype (Ix u × Ix v))

/-- The flat index set of every balanced-product tree has decidable equality. -/
instance ixDecEq : (w : BimTree F) → DecidableEq (Ix w)
  | leaf M => inferInstanceAs (DecidableEq M.bim.ι)
  | node u v => by
    letI := ixDecEq u; letI := ixDecEq v
    exact inferInstanceAs (DecidableEq (Ix u × Ix v))

/-- **The flat coordinates** of an iterated balanced product. -/
def Q : (w : BimTree F) → Matrix (Ix w) (obj w).bim.ι ℂ
  | leaf _ => 1
  | node u v => (Q u ⊗ₖ Q v) * (bc (obj u) (obj v)).E

/-- The left action on the first letter. -/
def L : (w : BimTree F) → K → Matrix (Ix w) (Ix w) ℂ
  | leaf M => fun a => M.bim.left a
  | node u _ => fun a => L u a ⊗ₖ 1

/-- The right action on the last letter. -/
def R : (w : BimTree F) → Kᵐᵒᵖ → Matrix (Ix w) (Ix w) ℂ
  | leaf M => fun b => M.bim.right b
  | node _ v => fun b => 1 ⊗ₖ R v b

/-- **The product of the balancing projections of adjacent letters.** -/
def P : (w : BimTree F) → Matrix (Ix w) (Ix w) ℂ
  | leaf _ => 1
  | node u v => ∑ i, (R u (op (F.b i)) * P u) ⊗ₖ (L v (F.b i) * P v)

/-- The embedding of an iterated balanced product into its flat Kronecker product is an isometry. -/
theorem Q_iso : ∀ w : BimTree F, (Q w)ᴴ * Q w = 1
  | leaf _ => by simp [Q]
  | node u v => bim_iso_step (Q u) (Q v) _ (Q_iso u) (Q_iso v) (bc (obj u) (obj v)).iso

/-- The flat left action of a tree is a star map. -/
theorem L_star : ∀ (w : BimTree F) (a : K), L w (star a) = (L w a)ᴴ
  | leaf M, a => M.bim.left_star a
  | node u _, a => by
    simp only [L]; rw [L_star u a, conjTranspose_kronecker, conjTranspose_one]

/-- The flat right action of a tree is a star map. -/
theorem R_star : ∀ (w : BimTree F) (a : K), R w (op (star a)) = (R w (op a))ᴴ
  | leaf M, a => M.bim.right_star a
  | node _ v, a => by
    simp only [R]; rw [R_star v a, conjTranspose_kronecker, conjTranspose_one]

/-- The flat right action of a tree is multiplicative. -/
theorem R_mul : ∀ (w : BimTree F) (b b' : Kᵐᵒᵖ), R w (b * b') = R w b * R w b'
  | leaf M, b, b' => map_mul _ b b'
  | node _ v, b, b' => by
    simp only [R]; rw [R_mul v b b', ← mul_kronecker_mul, Matrix.mul_one]

/-- The flat left and right actions of a tree commute. -/
theorem L_R_comm : ∀ (w : BimTree F) (a : K) (b : Kᵐᵒᵖ), L w a * R w b = R w b * L w a
  | leaf M, a, b => M.bim.commute a (unop b)
  | node u v, a, b => by
    simp only [L, R]; rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

/-- The tree embedding intertwines the left action of the product with the flat left action. -/
theorem Q_left : ∀ (w : BimTree F) (a : K), Q w * (obj w).bim.left a = L w a * Q w
  | leaf M, a => by simp [Q, L, obj]
  | node u v, a => bim_left_step (Q u) (Q v) _ _ _ _ (bc (obj u) (obj v)).range (bc (obj u) (obj v)).iso
      ((obj u).bim.balancing_left_comm (obj v).bim F.toSeparability a) (Q_left u a)

/-- The tree embedding intertwines the right action of the product with the flat right action. -/
theorem Q_right : ∀ (w : BimTree F) (b : Kᵐᵒᵖ), Q w * (obj w).bim.right b = R w b * Q w
  | leaf M, b => by simp [Q, R, obj]
  | node u v, b => bim_right_step (Q u) (Q v) _ _ _ _ (bc (obj u) (obj v)).range (bc (obj u) (obj v)).iso
      (by simpa using (obj u).bim.balancing_right_comm (obj v).bim F.toSeparability (unop b))
      (Q_right v b)

/-- The range projection of the tree embedding is the flat projection of the tree. -/
theorem Q_range : ∀ w : BimTree F, Q w * (Q w)ᴴ = P w
  | leaf _ => by simp [Q, P]
  | node u v => by
    have h := bim_range_step (Q u) (Q v) (bc (obj u) (obj v)).E
      (fun i => (obj u).bim.right (op (F.b i))) (fun i => (obj v).bim.left (F.b i))
      (fun i => R u (op (F.b i))) (fun i => L v (F.b i)) (bc (obj u) (obj v)).range
      (fun i => Q_right u (op (F.b i))) (fun i => Q_left v (F.b i))
    rw [Q_range u, Q_range v] at h
    exact h

end BimTree

end SymPlGH.Evaluation.Odd.Chains
