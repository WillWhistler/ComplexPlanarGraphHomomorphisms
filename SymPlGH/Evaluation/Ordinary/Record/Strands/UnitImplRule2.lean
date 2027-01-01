module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Algebra.Algebra.Hom.Rat
public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitImpl
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# The implementing matrix of a system of matrix units

See Lemma 17.27.

A unital system of `B × B` matrix units `C p q` in the `B × B` matrices (`C p q * C r s = [q = r] C p s`,
`(C p q)^* = C q p`, `∑ p, C p p = 1`) is the standard system conjugated by a unitary (`matrixUnits_conj`): with a
nonzero column `v = C 0 0 e_j` of the first diagonal unit, normalised, the columns `C p 0 v` are orthonormal, the
first diagonal unit is the projection onto `v`, and `C p q = (C p 0 v)(C q 0 v)^*`.

So a family of maps on the units of the blocks whose image of every block is, in the units of the image block at a
block map, a unital system of matrix units has an implementer (`UnitImpl.ofCoeffs`): the image of the unit `(i, p, q)`
is the conjugate of the unit `(blk i, p, q)` by the implementing matrix (`UnitImpl.ofCoeffs_conj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix
open scoped BigOperators

section Units

variable {B : ℕ} (C : Fin B → Fin B → Matrix (Fin B) (Fin B) ℂ)

/-- **A unital system of matrix units is the standard system conjugated by a unitary** (Lemma 17.27): the
columns of the unitary are the first column of the units applied to a unit vector in the range of the first diagonal
unit. -/
theorem matrixUnits_conj (hmul : ∀ p q r s, C p q * C r s = if q = r then C p s else 0)
    (hstar : ∀ p q, (C p q)ᴴ = C q p) (hsum : ∑ p, C p p = 1) :
    ∃ W : Matrix (Fin B) (Fin B) ℂ, W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧ (∀ p q r s, C p q r s = W r p * star (W s q)) ∧
      ((∀ p q r s, IsAlgebraic ℚ (C p q r s)) → ∀ r p, IsAlgebraic ℚ (W r p)) := by
  rcases Nat.eq_zero_or_pos B with hB | hB
  · subst hB
    exact ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _, fun p => p.elim0, fun _ r => r.elim0⟩
  set o : Fin B := ⟨0, hB⟩
  have hE : ∀ p q r s a b, ∑ t, C p q a t * C r s t b = if q = r then C p s a b else 0 := by
    intro p q r s a b
    have h := congrFun (congrFun (hmul p q r s) a) b
    rw [Matrix.mul_apply] at h
    rw [h]
    split_ifs <;> rfl
  have hS : ∀ p q a b, star (C p q a b) = C q p b a := by
    intro p q a b
    have h := congrFun (congrFun (hstar p q) b) a
    rw [Matrix.conjTranspose_apply] at h
    exact h
  have hne : ∃ r j, C o o r j ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∀ p, C p p = 0 := by
      intro p
      ext a b
      have e1 := hE p o o p a b
      rw [ite_eq_left rfl] at e1
      rw [← e1, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun t _ => ?_
      have e2 := hE p o o o a t
      rw [ite_eq_left rfl] at e2
      rw [← e2, Finset.sum_mul]
      exact Finset.sum_eq_zero fun t' _ => by rw [h t' t, mul_zero, zero_mul]
    have h1 := congrFun (congrFun hsum o) o
    simp only [h0, Finset.sum_const_zero, Matrix.zero_apply, Matrix.one_apply_eq] at h1
    exact zero_ne_one h1
  obtain ⟨r₀, j, hr₀⟩ := hne
  set N : ℝ := ∑ r, ‖C o o r j‖ ^ 2
  have hNpos : 0 < N :=
    lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hr₀) 2)
      (Finset.single_le_sum (f := fun r => ‖C o o r j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ r₀))
  have hN : C o o j j = (N : ℂ) := by
    have h := hE o o o o j j
    rw [ite_eq_left rfl] at h
    rw [← h]
    push_cast [N]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← hS o o t j, ← Complex.conj_mul']
    rfl
  set k : ℂ := (((Real.sqrt N)⁻¹ : ℝ) : ℂ)
  have hkk : star k * k * (N : ℂ) = 1 := by
    have hk : star k = k := Complex.conj_ofReal _
    have hr : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ * N = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hNpos.le, inv_mul_cancel₀ hNpos.ne']
    rw [hk]
    simp only [k]
    exact_mod_cast hr
  set W : Matrix (Fin B) (Fin B) ℂ := Matrix.of fun r p => k * C p o r j
  have hWW : Wᴴ * W = 1 := by
    ext p q
    simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', Matrix.one_apply]
    have h : ∀ r, star k * star (C p o r j) * (k * C q o r j) = star k * k * (C o p j r * C q o r j) := fun r => by
      rw [hS p o r j]
      ring
    rw [Finset.sum_congr rfl fun r _ => h r, ← Finset.mul_sum, hE o p q o j j]
    by_cases hpq : p = q
    · subst hpq
      rw [ite_eq_left rfl, ite_eq_left rfl, hN, hkk]
    · rw [ite_eq_right hpq, ite_eq_right hpq, mul_zero]
  have hWW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hWW
  set e : Matrix (Fin B) (Fin B) ℂ := Matrix.of fun a b => if a = j ∧ b = j then 1 else 0
  have he : ∀ (X Y : Matrix (Fin B) (Fin B) ℂ) (r s : Fin B), (X * e * Y) r s = X r j * Y j s := by
    intro X Y r s
    rw [Matrix.mul_apply, Finset.sum_eq_single j ?_ (by simp)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single j ?_ (by simp)]
      · simp [e]
      · intro b _ hb
        simp [e, hb]
    · intro b _ hb
      rw [Matrix.mul_apply]
      simp [e, hb]
  set sk : ℂ := star k * k
  have hD : W * Wᴴ = ∑ p, sk • (C p o * e * C o p) := by
    ext a b
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_apply, he, smul_eq_mul, ← hS p o b j]
    simp only [W, sk, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']
    ring
  have hm : ∀ p q r s, C p q * C r s = if q = r then C p s else 0 := hmul
  have hR : C o o = sk • (C o o * e * C o o) := by
    calc C o o = C o o * (W * Wᴴ) * C o o := by
          rw [hWW', Matrix.mul_one, hm, ite_eq_left rfl]
      _ = ∑ p, sk • ((C o o * C p o) * e * (C o p * C o o)) := by
          rw [hD, Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
      _ = sk • (C o o * e * C o o) := by
          rw [Finset.sum_eq_single o (fun p _ hp => by
            rw [hm o o p o, ite_eq_right (Ne.symm hp), Matrix.zero_mul, Matrix.zero_mul, smul_zero]) (by simp)]
          simp only [hm, ↓reduceIte]
  refine ⟨W, hWW', hWW, fun p q r s => ?_, fun hA r p => ?_⟩
  swap
  · have hsq : ((Real.sqrt N : ℝ) : ℂ) ^ 2 = C o o j j := by
      rw [hN, ← Complex.ofReal_pow, Real.sq_sqrt hNpos.le]
    have hs : IsAlgebraic ℚ ((Real.sqrt N : ℝ) : ℂ) := IsAlgebraic.of_pow (by norm_num) (hsq ▸ hA o o j j)
    have hk : IsAlgebraic ℚ k := by
      simp only [k, Complex.ofReal_inv]
      exact hs.inv
    exact hk.mul (hA p o r j)
  have e1 : C p q = sk • (C p o * e * C o q) := by
    calc C p q = C p o * C o o * C o q := by rw [hm, ite_eq_left rfl, hm, ite_eq_left rfl]
      _ = sk • ((C p o * C o o) * e * (C o o * C o q)) := by
          conv_lhs => rw [hR]
          rw [Matrix.mul_smul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
      _ = sk • (C p o * e * C o q) := by rw [hm, ite_eq_left rfl, hm, ite_eq_left rfl]
  rw [e1, Matrix.smul_apply, he, smul_eq_mul]
  simp only [W, Matrix.of_apply, star_mul', sk]
  rw [hS q o s j]
  ring

end Units

section Blocks

variable {Blk : Type} {B : ℕ}

/-- **The implementer of a map on the units of the blocks** (Lemma 17.27): a block map and, at every block, the
unitary of `matrixUnits_conj` for the coefficients of the image of the units of the block in the units of the image
block, with its adjoint as inverse. -/
def UnitImpl.ofCoeffs (σ : Blk ≃ Blk) (C : Blk → Fin B → Fin B → Matrix (Fin B) (Fin B) ℂ)
    (hmul : ∀ i p q r s, C i p q * C i r s = if q = r then C i p s else 0)
    (hstar : ∀ i p q, (C i p q)ᴴ = C i q p) (hsum : ∀ i, ∑ p, C i p p = 1) : UnitImpl Blk B where
  blk := σ
  W i := Classical.choose (matrixUnits_conj (C i) (hmul i) (hstar i) (hsum i))
  Wi i := (Classical.choose (matrixUnits_conj (C i) (hmul i) (hstar i) (hsum i)))ᴴ
  mul_inv i := (Classical.choose_spec (matrixUnits_conj (C i) (hmul i) (hstar i) (hsum i))).1
  inv_mul i := (Classical.choose_spec (matrixUnits_conj (C i) (hmul i) (hstar i) (hsum i))).2.1

/-- **The implementer carries every unit to its image**: the conjugate of the units of the image block by the
implementer is the image of the unit, written in its coefficients. -/
theorem UnitImpl.ofCoeffs_conj (σ : Blk ≃ Blk) (C : Blk → Fin B → Fin B → Matrix (Fin B) (Fin B) ℂ)
    (hmul : ∀ i p q r s, C i p q * C i r s = if q = r then C i p s else 0)
    (hstar : ∀ i p q, (C i p q)ᴴ = C i q p) (hsum : ∀ i, ∑ p, C i p p = 1) {M : Type} [AddCommMonoid M]
    [Module ℂ M] (f : Blk → Fin B → Fin B → M) (i : Blk) (p q : Fin B) :
    (UnitImpl.ofCoeffs σ C hmul hstar hsum).conj f i p q = ∑ r, ∑ s, C i p q r s • f (σ i) r s := by
  have h := (Classical.choose_spec (matrixUnits_conj (C i) (hmul i) (hstar i) (hsum i))).2.2.1
  unfold UnitImpl.conj UnitImpl.ofCoeffs
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [h p q r s]
  rfl

end Blocks

end SymPlGH.Evaluation.Ordinary.TypedRecord
