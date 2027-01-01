/-
Adapted from `planar-homomorphisms-lean/PlanarHom/FiniteRotateCycleWord.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.FinitePermutationCyclicEmbedding
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.RingTheory.PrincipalIdealDomain

/-! Literal full cycle word of the finite successor permutation. -/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.FinitePermutationCycles
open FinitePermutationReturnWords

 theorem finRotate_val (N:ℕ) (i:Fin N) : (finRotate N i).val=(i.val+1)%N := by
  cases N with
  | zero => exact i.elim0
  | succ N => simp [finRotate_apply,Fin.val_add,Nat.add_mod]

 theorem finRotate_iterate_zero_val (N:ℕ) (hN:0<N) (k:ℕ) :
    ((finRotate N)^[k] ⟨0,hN⟩).val=k%N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',finRotate_val,ih]
    simp [Nat.add_mod]

 theorem finRotate_cycleWord (N:ℕ) (hN:0<N) : cycleWord (finRotate N) ⟨0,hN⟩=List.finRange N := by
  have hw:orbitPrefix (finRotate N) N ⟨0,hN⟩=List.finRange N:=by
    apply List.ext_getElem (by simp)
    intro i hi hj
    apply Fin.ext
    have hi':i<N:=by simpa only [orbitPrefix_length] using hi
    simp only [orbitPrefix,List.getElem_map,List.getElem_range,List.getElem_finRange]
    exact (finRotate_iterate_zero_val N hN i).trans (Nat.mod_eq_of_lt hi')
  have hp:=period_eq_of_prefix_nodup (finRotate N) ⟨0,hN⟩ N hN
    (by apply Fin.ext;simpa using finRotate_iterate_zero_val N hN N)
    (hw.symm ▸ List.nodup_finRange N)
  simpa only [cycleWord,hp] using hw

end PlanarHom.FinitePermutationCycles
