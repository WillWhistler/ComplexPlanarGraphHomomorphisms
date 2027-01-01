module

public import SymPlGH.Problem.CircleRootedChart

/-!
# Recut a measured row at a prescribed cyclic numbering

Two numberings of the same circle ports with the same successor differ
by a cyclic shift. The omitted pole can be chosen so that the prescribed
numbering is the increasing one.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.CirclePoleChart

open MultiGraph RadialPottsAssemblyGeometry
open SymPlGH.Source.Permutation

/-- Every cyclic order of points on a circle is realized by a chart. -/
theorem exists_chart_for_order {n : ℕ} {Port A : Type*}
    (positive : 0 < n) (dir : Port → Plane) (number : Port → A)
    (injective : Function.Injective number)
    (measured prescribed : Fin n ≃ Port) (next : A → A)
    {pole : Plane} (unit : rayLength pole = 1)
    (circle : ∀ p, rayLength (dir p) = 1) (away : ∀ p, dir p ≠ pole)
    (sorted : StrictMono (fun i => height pole (dir (measured i))))
    (measuredNext : Function.Semiconj (number ∘ measured) (finRotate n) next)
    (prescribedNext : Function.Semiconj (number ∘ prescribed) (finRotate n) next) :
    ∃ newPole : Plane, rayLength newPole = 1 ∧ (∀ p, dir p ≠ newPole) ∧
      StrictMono (fun i => height newPole (dir (prescribed i))) := by
  let zero : Fin n := ⟨0,positive⟩
  let first := measured.symm (prescribed zero)
  let shift := finRotate n ^ first.val
  have shiftZero : shift zero = first := by
    apply Fin.ext
    rw [show shift = _ from rfl,finRotate_pow_value]
    change (0+first.val)%n = first.val
    rw [zero_add,Nat.mod_eq_of_lt first.isLt]
  have shiftedNext :
      Function.Semiconj (fun i => number (measured (shift i))) (finRotate n) next := by
    have commute := (Commute.refl (finRotate n)).pow_left first.val
    intro i
    have advances : shift (finRotate n i) = finRotate n (shift i) :=
      congrArg (fun e : Equiv.Perm (Fin n) => e i) commute.eq
    change number (measured (shift (finRotate n i))) = next (number (measured (shift i)))
    rw [advances]
    exact measuredNext (shift i)
  have shiftedZero : number (measured (shift zero)) = number (prescribed zero) := by
    rw [shiftZero,measured.apply_symm_apply]
  have exactOrder (i : Fin n) : measured (shift i) = prescribed i := by
    apply injective
    have fromZero : (finRotate n)^[i.val] zero = i := by
      rw [Equiv.Perm.iterate_eq_pow]
      apply Fin.ext
      rw [finRotate_pow_value]
      change (0+i.val)%n = i.val
      rw [zero_add,Nat.mod_eq_of_lt i.isLt]
    calc
      number (measured (shift i)) = next^[i.val] (number (measured (shift zero))) := by
        exact (congrArg (fun j => number (measured (shift j))) fromZero.symm).trans
          ((shiftedNext.iterate_right i.val) zero)
      _ = next^[i.val] (number (prescribed zero)) := congrArg _ shiftedZero
      _ = number (prescribed i) := by
        exact ((prescribedNext.iterate_right i.val) zero).symm.trans
          (congrArg (number ∘ prescribed) fromZero)
  obtain ⟨p,hp,noHit,ordered⟩ := exists_rootedCircleChart (dir ∘ measured) unit
    (fun i => circle (measured i)) (fun i => away (measured i)) sorted first
  refine ⟨p,hp,fun x => ?_,?_⟩
  · obtain ⟨i,rfl⟩ := measured.surjective x
    exact noHit i
  · intro i j increasing
    have compare := ordered increasing
    change height p (dir (measured (shift i))) < height p (dir (measured (shift j))) at compare
    rw [exactOrder,exactOrder] at compare
    exact compare

end PlanarHom.CirclePoleChart
