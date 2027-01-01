module

public import SymPlGH.Hardness.Ordinary.Channel.WordBridge
public import PlanarHom.Boolean

/-!
# The Sylvester matrix and the universal case of the triangle channel

Section 33, the universal
case after Lemma 31.7: if the mixed triangle `m(c; a, b) = U(a,b) /
(U(c,a) U(c,b))` of a symmetric complex Hadamard matrix `U` with unit diagonal
is a product over the bits of coordinates `F_2^e`, then `L(a,b) = m(0; a, b)`
is the Sylvester matrix `H_2^{⊗ e}` (its `2 × 2` factors are `[[1,1],[1,ε]]`
with `ε = -1` by orthogonality), `U = D_h L D_h` with `h = U(0, ·)`, and the
positive path of `U` is identically one (`bTwo_eq_one_of_triangleProduct`).

* `bTwo_sylvester`: `B₂ ≡ 1` for the Sylvester matrix, by the Kronecker law
  from the `2 × 2` case `bTwo_hadamardTwo`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix PlanarHom.Boolean
open scoped BigOperators Matrix Kronecker

/-- `H₂ = [[1, 1], [1, -1]]` on `Bool`. -/
def hadamardTwo : Matrix Bool Bool ℂ := fun a b => if a && b then -1 else 1

/-- **`B₂ ≡ 1` for `H₂`.** -/
theorem bTwo_hadamardTwo (a b : Bool) : bTwo hadamardTwo a b = 1 := by
  cases a <;> cases b <;>
    simp [bTwo, bWord, kraus, slice, hadamardTwo, Matrix.mul_apply,
      Matrix.conjTranspose_apply] <;> norm_num

/-- The Sylvester matrix `H₂^{⊗ e}` on `Cube e`. -/
def sylvester (e : ℕ) : Matrix (Cube e) (Cube e) ℂ :=
  fun a b => ∏ i, if a i && b i then -1 else 1

/-- The Sylvester matrix of size `2 ^ (e + 1)` is the Kronecker product of the `2 × 2` Hadamard
    matrix with that of size `2 ^ e`. -/
theorem sylvester_succ (e : ℕ) :
    sylvester (e + 1) = (hadamardTwo ⊗ₖ sylvester e).submatrix (Fin.consEquiv fun _ => Bool).symm
      (Fin.consEquiv fun _ => Bool).symm := by
  ext a b
  simp only [sylvester, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hadamardTwo,
    Fin.prod_univ_succ]
  rfl

/-- **`B₂ ≡ 1` for the Sylvester matrix.** -/
theorem bTwo_sylvester : ∀ (e : ℕ) (a b : Cube e), bTwo (sylvester e) a b = 1
  | 0, a, b => by
    have hab : a = b := Subsingleton.elim a b
    subst hab
    simp [bTwo, bWord, kraus, slice, sylvester, Matrix.mul_apply, Matrix.conjTranspose_apply]
  | e + 1, a, b => by
    rw [sylvester_succ, bTwo_submatrix, bTwo_kronecker, bTwo_hadamardTwo, bTwo_sylvester e,
      one_mul]

/-- **The universal case** (Theorem 33.4): a triangle that is a product over the bits makes
`B₂ ≡ 1`. -/
theorem bTwo_eq_one_of_triangleProduct {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U.IsHadamard) (hsym : ∀ i j, U i j = U j i) (hdiag : ∀ i, U i i = 1)
    {e : ℕ} (φ : α ≃ Cube e)
    (tt : Fin e → Bool → Bool → Bool → ℂ)
    (hm : ∀ c a b : Cube e, U (φ.symm a) (φ.symm b) * star (U (φ.symm c) (φ.symm a)) *
      star (U (φ.symm c) (φ.symm b)) = ∏ i, tt i (c i) (a i) (b i)) :
    ∀ a b, bTwo U a b = 1 := by
  classical
  set V := U.submatrix φ.symm φ.symm
  set o : Cube e := fun _ => false
  have unit : ∀ x y, star (V x y) * V x y = 1 := fun x y =>
    Unitary.star_mul_self_of_mem (hU.apply_mem _ _)
  have unit' : ∀ x y, V x y * star (V x y) = 1 := fun x y =>
    Unitary.mul_star_self_of_mem (hU.apply_mem _ _)
  have Vo : V o o = 1 := hdiag _
  have hsymV : ∀ a b, V a b = V b a := fun a b => hsym _ _
  have hV : V.IsHadamard := hU.reindex φ φ
  set h : Cube e → ℂ := fun a => V o a
  let L : Matrix (Cube e) (Cube e) ℂ := fun a b => V a b * star (h a) * star (h b)
  have Lprod : ∀ a b, L a b = ∏ i, tt i false (a i) (b i) := fun a b => hm o a b
  have hunit : ∀ a, star (h a) * h a = 1 := fun a => unit o a
  have gaugeV : V = gauge 1 h L := by
    ext a b
    simp only [gauge, Matrix.of_apply, one_mul, L]
    have hA := unit' o a
    have hB := unit' o b
    linear_combination (-(V a b) * (V o b * star (V o b))) * hA + (-(V a b)) * hB
  -- `L` has unimodular entries, first row and column one
  have Lunit : ∀ a b, L a b ≠ 0 := by
    intro a b h0
    have : V a b = 0 := by
      have e := congrFun (congrFun gaugeV a) b
      simp only [gauge, Matrix.of_apply, h0, mul_zero, zero_mul] at e
      exact e
    have := unit a b; rw [‹V a b = 0›, mul_zero] at this; exact zero_ne_one this
  have Lrow : ∀ b, L o b = 1 := fun b => by
    simp only [L, h, Vo, star_one, mul_one]; exact unit' o b
  have Lcol : ∀ a, L a o = 1 := fun a => by
    simp only [L, h, Vo, star_one, mul_one]
    rw [show V a o = V o a from hsymV a o]; exact unit' o a
  -- the bit factors and their normalized ratios
  have ℓne : ∀ i x y, tt i false x y ≠ 0 := by
    intro i x y
    have := Lunit (Function.update o i x) (Function.update o i y)
    rw [Lprod] at this
    have := (Finset.prod_ne_zero_iff.mp this) i (Finset.mem_univ _)
    simpa [Function.update_self] using this
  set r : Fin e → Bool → Bool → ℂ := fun i x y =>
    tt i false x y * tt i false false false / (tt i false x false * tt i false false y)
  have Lr : ∀ a b, L a b = ∏ i, r i (a i) (b i) := by
    intro a b
    have e1 : L a b = L a b * L o o / (L a o * L o b) := by rw [Lrow, Lcol, Lrow]; simp
    rw [e1, Lprod, Lprod, Lprod, Lprod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_div_distrib]
  have r0y : ∀ i y, r i false y = 1 := fun i y => by
    simp only [r]; field_simp [ℓne]
  have rx0 : ∀ i x, r i x false = 1 := fun i x => by
    simp only [r]; field_simp [ℓne]
  have eps : ∀ i, r i true true = -1 := by
    intro i
    set u : Cube e := Function.update o i true
    have uo : u ≠ o := fun h => by
      have := congrFun h i; simp [u, o] at this
    have orth : ∑ b, L u b = 0 := by
      have row := congrFun (congrFun hV.mul_conjTranspose u) o
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, ite_eq_right uo, mul_zero] at row
      have e1 : ∀ b, L u b = star (h u) * (V u b * star (V o b)) := fun b => by
        simp only [L, h]; ring
      simp only [e1, ← Finset.mul_sum, row, mul_zero]
    have Lu : ∀ b, L u b = r i true (b i) := by
      intro b
      rw [Lr, Finset.prod_eq_single i]
      · simp [u]
      · intro j _ hj; simp only [u, Function.update_of_ne hj]; exact r0y j (b j)
      · simp
    have sum : ∑ b : Cube e, r i true (b i) =
        ∏ j : Fin e, ∑ t : Bool, (if j = i then r i true t else 1) := by
      rw [Finset.prod_univ_sum]
      refine Fintype.sum_congr _ _ fun b => ?_
      rw [Finset.prod_ite_eq' Finset.univ i (fun j => r i true (b j))]
      simp
    simp only [Lu] at orth
    rw [sum] at orth
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp orth
    by_cases hji : j = i
    · subst hji
      simp only [ite_true, Fintype.sum_bool, rx0] at hj
      linear_combination hj
    · simp [hji] at hj
  have Lsyl : L = sylvester e := by
    ext a b
    rw [Lr]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases ha : a i <;> cases hb : b i <;> simp [r0y, rx0, eps]
  intro a b
  have e1 : bTwo U a b = bTwo V (φ a) (φ b) := by
    rw [bTwo_submatrix]; simp
  rw [e1, gaugeV, bTwo_gauge (by simp) hunit, Lsyl, bTwo_sylvester]

end SymPlGH.Hardness.Ordinary.Channel
