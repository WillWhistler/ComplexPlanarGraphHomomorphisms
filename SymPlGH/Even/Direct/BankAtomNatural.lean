module

public import SymPlGH.Even.Direct.BankAtomMatched

@[expose] public section

attribute [local simp] Function.swap

/-!
# The left action of the atoms on a current is natural

See Section 14.

The left multiplication `X ↦ P_x X` of matrices on the strand is `P_x ⊗ 1` on the entries. Its
naturality on the matrix host follows from the naturality of the one-site action `P_x` for the
one-site passages: if
`C^t_(a,c) P_x = ∑_(b,x') χ(b,c,x',x) P_(x') C^t_(a,b)` for the one-site passage `C^t` of a code `t`
and the crossing `χ` of `t` through `s`, then the mixed cable `X ↦ ∑_k C^t_(k,c) X C^t_(k,a)` satisfies
the same identity with `P_x ⊗ 1` (`mixedBlock_leftAtom_natural`), and so does its restriction to a
current invariant under the left action (`restrictedBlock_leftAtom_natural`).

* `atom_mul_current`: `P_x W P_g = [σ g = x] W P_g` when `W P_g Wᴴ = P_(σ g)`;
* `leftAtom_chart`: on the chart of a current (column `y` proportional to `W P_(ψ y)`), the left
  action of `P_x` is the diagonal unit at `ψ⁻¹ σ⁻¹ x`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

open Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {I X Y T : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype T] [DecidableEq T]

/-- **The atoms act on a current by its permutation**: `P_x W P_g = [σ g = x] W P_g`. -/
theorem atom_mul_current {P : X → Matrix I I ℂ} (orth : ∀ a b, P a * P b = if a = b then P a else 0)
    (W : Matrix I I ℂ) (unitary : Wᴴ * W = 1) (σ : Equiv.Perm X) (sat : ∀ g, W * P g * Wᴴ = P (σ g))
    (x g : X) : P x * (W * P g) = if σ g = x then W * P g else 0 := by
  have idem : P g * P g = P g := by rw [orth]; simp
  have left : W * P g = P (σ g) * (W * P g) := by
    calc W * P g = W * (P g * P g) := by rw [idem]
      _ = (W * P g * Wᴴ) * (W * P g) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Wᴴ W, unitary, Matrix.one_mul]
      _ = P (σ g) * (W * P g) := by rw [sat]
  rw [left, ← Matrix.mul_assoc, orth]
  by_cases h : x = σ g
  · subst h; simp
  · have h' : ¬ σ g = x := fun e => h e.symm
    simp [h, h']

/-- **The left action of an atom on the chart of a current** is the diagonal unit at
`ψ⁻¹ σ⁻¹ x`. -/
theorem leftAtom_chart {P : X → Matrix I I ℂ} (orth : ∀ a b, P a * P b = if a = b then P a else 0)
    (W : Matrix I I ℂ) (unitary : Wᴴ * W = 1) (σ : Equiv.Perm X) (sat : ∀ g, W * P g * Wᴴ = P (σ g))
    (J : Matrix (I × I) Y ℂ) (ψ : Y ≃ X) (c : ℂ) (col : ∀ y i j, J (i, j) y = c * (W * P (ψ y)) i j)
    (x : X) :
    (P x ⊗ₖ (1 : Matrix I I ℂ)) * J =
      J * Matrix.of fun y y' : Y => if y = ψ.symm (σ.symm x) ∧ y' = ψ.symm (σ.symm x) then (1 : ℂ) else 0 := by
  ext ⟨u, v⟩ y
  have lhs : ((P x ⊗ₖ (1 : Matrix I I ℂ)) * J) (u, v) y = c * (P x * (W * P (ψ y))) u v := by
    simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [col, Matrix.mul_apply]
    ring
  rw [lhs, atom_mul_current orth W unitary σ sat]
  simp only [Matrix.mul_apply, of_apply, mul_ite, mul_one, mul_zero]
  have iff : (σ (ψ y) = x) ↔ (y = ψ.symm (σ.symm x)) := by
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  by_cases h : y = ψ.symm (σ.symm x)
  · have hx := iff.mpr h
    simp only [hx, ite_true]
    subst h
    rw [Finset.sum_eq_single (ψ.symm (σ.symm x)) (fun b _ hb => by simp [hb]) (by simp)]
    simp [col]
  · have hx : ¬ σ (ψ y) = x := fun e => h (iff.mp e)
    simp only [hx, ite_false, Matrix.zero_apply, mul_zero]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    by_cases hb : b = ψ.symm (σ.symm x)
    · simp [hb, h]
    · simp [hb]

/-- **The mixed cable is natural for the left action** once the one-site passage is natural for it. -/
theorem mixedBlock_leftAtom_natural (A : Matrix (I × T) (T × I) ℂ) (P : X → Matrix I I ℂ)
    (χ : Matrix (X × T) (T × X) ℂ)
    (oneNat : ∀ a c x, passageBlock A a c * P x =
      ∑ b, ∑ x', passageBlock χ b c x' x • (P x' * passageBlock A a b)) (a c : T) (x : X) :
    passageBlock (mixedProbePassage A A) a c * (P x ⊗ₖ (1 : Matrix I I ℂ)) =
      ∑ b, ∑ x', passageBlock χ b c x' x •
        ((P x' ⊗ₖ (1 : Matrix I I ℂ)) * passageBlock (mixedProbePassage A A) a b) := by
  ext ⟨u, v⟩ ⟨p, q⟩
  have one : ∀ k, (passageBlock A k c * P x) u p =
      ∑ b, ∑ x', passageBlock χ b c x' x * (P x' * passageBlock A k b) u p := by
    intro k
    rw [oneNat k c x]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have lhs : (passageBlock (mixedProbePassage A A) a c * (P x ⊗ₖ (1 : Matrix I I ℂ))) (u, v) (p, q) =
      ∑ k, (passageBlock A k c * P x) u p * passageBlock A k a q v := by
    simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [passageBlock, mixedProbePassage_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun _ _ => by ring
  have rhs : (∑ b, ∑ x', passageBlock χ b c x' x •
      ((P x' ⊗ₖ (1 : Matrix I I ℂ)) * passageBlock (mixedProbePassage A A) a b)) (u, v) (p, q) =
      ∑ b, ∑ x', passageBlock χ b c x' x *
        ∑ k, (P x' * passageBlock A k b) u p * passageBlock A k a q v := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x' _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
      zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite, mul_one]
    simp only [passageBlock, mixedProbePassage_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [lhs, rhs]
  simp only [one, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun k _ => by ring

/-- **The restriction to a current is natural for the left action** (Section 14): with an
isometric chart `J` of the current on which `P_x ⊗ 1` acts as the Hermitian `ρ_x`
(`(P_x ⊗ 1) J = J ρ_x`), the blocks of the restricted mixed cable satisfy the reader naturality
`B_(a,c) ρ_x = ∑_(b,x') χ(b,c,x',x) ρ_(x') B_(a,b)`. -/
theorem restrictedBlock_leftAtom_natural (A : Matrix (I × T) (T × I) ℂ) (P : X → Matrix I I ℂ)
    (χ : Matrix (X × T) (T × X) ℂ)
    (oneNat : ∀ a c x, passageBlock A a c * P x =
      ∑ b, ∑ x', passageBlock χ b c x' x • (P x' * passageBlock A a b))
    (herm : ∀ x, (P x).IsHermitian) (J : Matrix (I × I) Y ℂ) (ρ : X → Matrix Y Y ℂ)
    (ρherm : ∀ x, (ρ x).IsHermitian) (chart : ∀ x, (P x ⊗ₖ (1 : Matrix I I ℂ)) * J = J * ρ x)
    (a c : T) (x : X) :
    passageBlock (restrictProbePassage J (mixedProbePassage A A)) a c * ρ x =
      ∑ b, ∑ x', passageBlock χ b c x' x •
        (ρ x' * passageBlock (restrictProbePassage J (mixedProbePassage A A)) a b) := by
  have adj : ∀ x', ρ x' * Jᴴ = Jᴴ * (P x' ⊗ₖ (1 : Matrix I I ℂ)) := by
    intro x'
    have h := congrArg Matrix.conjTranspose (chart x')
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (ρherm x').eq, Matrix.conjTranspose_kronecker,
      (herm x').eq, Matrix.conjTranspose_one] at h
    exact h.symm
  simp only [restrictProbePassage_block]
  rw [Matrix.mul_assoc, ← chart, ← Matrix.mul_assoc, Matrix.mul_assoc Jᴴ,
    mixedBlock_leftAtom_natural A P χ oneNat a c x]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x' _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [← Matrix.mul_assoc Jᴴ, ← adj]
  simp only [Matrix.mul_assoc]

end SymPlGH.CopyPartition
