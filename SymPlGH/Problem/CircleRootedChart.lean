module

public import SymPlGH.Problem.CayleyRecut
public import SymPlGH.Source.FinRotateFirstReturn

/-!
# Start a measured circle row at a prescribed port

Choose the new pole between the selected port and its predecessor in
the measured order. Sorting the same circle points at that pole gives
the corresponding cyclic shift, with the selected port first.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.CirclePoleChart

open MultiGraph RadialPottsAssemblyGeometry
open SymPlGH.Source.Permutation

/-- There is a pole of unit length, different from every direction, whose heights strictly increase
    along the directions rotated to start at `first`. -/
theorem exists_rootedCircleChart {n : ℕ} (dir : Fin n → Plane)
    {pole : Plane} (unit : rayLength pole = 1)
    (circle : ∀ i, rayLength (dir i) = 1) (away : ∀ i, dir i ≠ pole)
    (sorted : StrictMono (fun i => height pole (dir i))) (first : Fin n) :
    ∃ newPole : Plane, rayLength newPole = 1 ∧ (∀ i, dir i ≠ newPole) ∧
      StrictMono (fun i => height newPole (dir ((finRotate n ^ first.val) i))) := by
  by_cases atFirst : first.val = 0
  · refine ⟨pole,unit,away,?_⟩
    simpa only [atFirst,pow_zero,Equiv.Perm.one_apply] using sorted
  let value (i : Fin n) := height pole (dir i)
  let prev : Fin n := ⟨first.val-1,by omega⟩
  let cut := (value prev + value first)/2
  have prevLt : prev < first := by change first.val-1 < first.val; omega
  have gap : value prev < value first := sorted prevLt
  have left : value prev < cut := by dsimp [cut]; linarith
  have right : cut < value first := by dsimp [cut]; linarith
  have below {i : Fin n} (before : i < first) : value i < cut := by
    have earlier : i ≤ prev := by
      change i.val ≤ first.val - 1
      change i.val < first.val at before
      omega
    exact (sorted.monotone earlier).trans_lt left
  have above {i : Fin n} (later : first ≤ i) : cut < value i :=
    right.trans_le (sorted.monotone later)
  have diff (i : Fin n) : value i ≠ cut := by
    rcases lt_or_ge i first with before | later
    · exact (below before).ne
    · exact (above later).ne'
  let newPole := poleAtHeight pole cut
  have no_port (i : Fin n) : dir i ≠ newPole := by
    intro equal
    apply diff i
    apply poleAtHeight_injective unit
    exact (poleAtHeight_height unit (circle i) (away i)).trans equal
  have valueNew (i : Fin n) :
      height newPole (dir i) = (1+cut*value i)/(cut-value i) := by
    have read := height_recut unit (diff i)
    rw [poleAtHeight_height unit (circle i) (away i)] at read
    exact read
  let shift := finRotate n ^ first.val
  have beforeWrap {i : Fin n} (small : i.val+first.val < n) :
      (shift i).val = i.val+first.val := by
    rw [show shift = _ from rfl,finRotate_pow_value,Nat.mod_eq_of_lt small]
  have afterWrap {i : Fin n} (large : ¬ i.val+first.val < n) :
      (shift i).val = i.val+first.val-n := by
    have split : i.val+first.val = n+(i.val+first.val-n) := by omega
    have less : i.val+first.val-n < n := by omega
    rw [show shift = _ from rfl,finRotate_pow_value]
    calc
      _ = (n+(i.val+first.val-n))%n := congrArg (fun j => j%n) split
      _ = _ := by rw [Nat.add_mod_left,Nat.mod_eq_of_lt less]
  have high {i : Fin n} (small : i.val+first.val < n) : cut < value (shift i) := by
    apply above
    change first.val ≤ (shift i).val
    rw [beforeWrap small]
    omega
  have low {i : Fin n} (large : ¬ i.val+first.val < n) : value (shift i) < cut := by
    apply below
    change (shift i).val < first.val
    rw [afterWrap large]
    omega
  refine ⟨newPole,poleAtHeight_rayLength unit cut,no_port,?_⟩
  intro i j increasing
  change height newPole (dir (shift i)) < height newPole (dir (shift j))
  rw [valueNew,valueNew]
  change i.val < j.val at increasing
  by_cases iBefore : i.val+first.val < n
  · by_cases jBefore : j.val+first.val < n
    · have steps : shift i < shift j := by
        change (shift i).val < (shift j).val
        rw [beforeWrap iBefore,beforeWrap jBefore]
        omega
      exact recutHeight_lt_on_side (sorted steps) (Or.inr ⟨high iBefore,high jBefore⟩)
    · exact recutHeight_lt_across (high iBefore) (low jBefore)
  · have jAfter : ¬ j.val+first.val < n := by omega
    have steps : shift i < shift j := by
      change (shift i).val < (shift j).val
      rw [afterWrap iBefore,afterWrap jAfter]
      omega
    exact recutHeight_lt_on_side (sorted steps) (Or.inl ⟨low iBefore,low jAfter⟩)

end PlanarHom.CirclePoleChart
