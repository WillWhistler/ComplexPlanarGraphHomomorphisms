module

public import SymPlGH.Problem.CubePairCoordinates
public import SymPlGH.Problem.Ordinary.OrdinaryCubeSymmetricLog
public import SymPlGH.Core.LogSeriesUniformRowAlgebra

@[expose] public section

attribute [local simp] Function.swap

/-!
# The paired rotation test in a physical log space

One selected pair carries the four-cycle test. The remaining
bits form a spectator factor. Their series square contributes
the same positive scalar to all four entries at the chosen
spectator point, so the symmetric product equation cannot hold.
-/

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Boolean (Cube)
open SymPlGH
open scoped Classical Matrix BigOperators

variable {d : ℕ} (i j : Fin d) (distinct : i ≠ j)

private def splitPairCycle :
    Cube d ≃ Fin 4 × PairSpectatorBits i j :=
  (splitPhysicalBitPair i j distinct).trans (pairedBitCycle.prodCongr (Equiv.refl _))

private theorem exp_logOfExpSeries_pair_split
    (A : Matrix (Cube d) (Cube d) ℝ)
    (R : Matrix (PairSpectatorBits i j) (PairSpectatorBits i j) ℝ)
    (read : ∀ x y, A x y = pairedRotationLog ((splitPhysicalBitPair i j distinct x).1)
      ((splitPhysicalBitPair i j distinct y).1) +
      R (splitPhysicalBitPair i j distinct x).2 (splitPhysicalBitPair i j distinct y).2)
    (x y : Cube d) :
    Real.exp (logOfExpSeries A A x y) =
      let e := splitPairCycle i j distinct
      let K := rotatingPairKernel 2 1
      (K * K) (e x).1 (e y).1 *
        ∑ z : PairSpectatorBits i j, Real.exp (R (e x).2 z) * Real.exp (R z (e y).2) := by
  let e := splitPairCycle i j distinct
  let K := rotatingPairKernel 2 1
  have expRead (x y : Cube d) :
      Real.exp (A x y) = K (e x).1 (e y).1 * Real.exp (R (e x).2 (e y).2) := by
    rw [read,Real.exp_add,exp_pairedRotationLog]
    rfl
  change Real.exp (Real.log (∑ z, Real.exp (A x z) * Real.exp (A z y))) = _
  rw [Real.exp_log (Finset.sum_pos
    (fun z _ => mul_pos (Real.exp_pos (A x z)) (Real.exp_pos (A z y))) Finset.univ_nonempty)]
  rw [← e.symm.sum_comp]
  simp only [expRead,Equiv.apply_symm_apply,Fintype.sum_prod_type,Matrix.mul_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- A logarithmic space with the symmetric Ising form cannot
contain one rotating pair with an arbitrary independent
spectator factor. -/
theorem not_mem_of_pairedRotationLog
    (V : Submodule ℝ (Matrix (Cube d) (Cube d) ℝ))
    (series : ∀ A ∈ V, ∀ B ∈ V, logOfExpSeries A B ∈ V)
    (transpose : ∀ A ∈ V, Aᵀ ∈ V)
    (shape : ∀ A ∈ V, Aᵀ = A → ∃ c β, A = cubeDisagreementLog c β)
    (A : Matrix (Cube d) (Cube d) ℝ)
    (R : Matrix (PairSpectatorBits i j) (PairSpectatorBits i j) ℝ)
    (read : ∀ x y, A x y = pairedRotationLog ((splitPhysicalBitPair i j distinct x).1)
      ((splitPhysicalBitPair i j distinct y).1) +
      R (splitPhysicalBitPair i j distinct x).2 (splitPhysicalBitPair i j distinct y).2) :
    A ∉ V := by
  intro member
  let L := logOfExpSeries A A
  let T := L + Lᵀ
  have lMem : L ∈ V := series _ member _ member
  have tMem : T ∈ V := V.add_mem lMem (transpose _ lMem)
  have symm : Tᵀ = T := by simp only [T,Matrix.transpose_add,Matrix.transpose_transpose,add_comm]
  obtain ⟨c,β,form⟩ := shape T tMem symm
  let e := splitPairCycle i j distinct
  let rest : PairSpectatorBits i j := fun _ => false
  let x (a : Fin 4) := e.symm (a,rest)
  have first (a : Fin 4) : x a i = (pairedBitCycle.symm a).1 :=
    splitPhysicalBitPair_symm_first i j distinct (pairedBitCycle.symm a,rest)
  have second (a : Fin 4) : x a j = (pairedBitCycle.symm a).2 :=
    splitPhysicalBitPair_symm_second i j distinct (pairedBitCycle.symm a,rest)
  have spectator (a : Fin 4) (p : {h : Fin d // h ≠ i ∧ h ≠ j}) :
      x a p.val = false :=
    splitPhysicalBitPair_symm_rest i j distinct (pairedBitCycle.symm a,rest) p
  let diff (a : Fin 4) (h : Fin d) : ℝ := if x 0 h = x a h then 0 else β h
  have split (h : Fin d) : diff 2 h = diff 1 h + diff 3 h := by
    rcases eq_or_ne h i with rfl | offI
    · simp only [diff,first]
      norm_num [pairedBitCycle]
    · rcases eq_or_ne h j with rfl | offJ
      · simp only [diff,second]
        norm_num [pairedBitCycle]
      · have fixed (a : Fin 4) : x a h = false := spectator a ⟨h,offI,offJ⟩
        simp only [diff,fixed,ite_true,add_zero]
  have four : T (x 0) (x 0) + T (x 0) (x 2) = T (x 0) (x 1) + T (x 0) (x 3) := by
    simp only [form,cubeDisagreementLog,Matrix.of_apply,ite_true,Finset.sum_const_zero,add_zero]
    change c + (c + ∑ h, diff 2 h) = (c + ∑ h, diff 1 h) + (c + ∑ h, diff 3 h)
    simp_rw [split, Finset.sum_add_distrib]
    ring
  let K := rotatingPairKernel 2 1
  let B := K * K
  let S := B ⊙ Bᵀ
  let mass := ∑ p : PairSpectatorBits i j, Real.exp (R rest p) * Real.exp (R p rest)
  have positive : 0 < mass := Finset.sum_pos (fun z _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)) Finset.univ_nonempty
  have letter (a b : Fin 4) : Real.exp (L (x a) (x b)) = B a b * mass := by
    simpa only [L,B,K,mass,e,x,Equiv.apply_symm_apply] using
      exp_logOfExpSeries_pair_split i j distinct A R read (x a) (x b)
  have readT (a b : Fin 4) : Real.exp (T (x a) (x b)) = S a b * mass ^ 2 := by
    simp only [T,Matrix.add_apply,Matrix.transpose_apply,Real.exp_add,letter,S,Matrix.hadamard_apply]
    ring
  have powers := congrArg Real.exp four
  simp only [Real.exp_add,readT] at powers
  have scaled : (S 0 0 * S 0 2) * mass ^ 4 = (S 0 1 * S 0 3) * mass ^ 4 := by
    calc
      _ = (S 0 0 * mass ^ 2) * (S 0 2 * mass ^ 2) := by ring
      _ = (S 0 1 * mass ^ 2) * (S 0 3 * mass ^ 2) := powers
      _ = _ := by ring
  exact rotatingPairKernel_symmetrizedSquare_violates_product
    (mul_right_cancel₀ (pow_ne_zero _ positive.ne') scaled)

end SymPlGH.GHStatement
