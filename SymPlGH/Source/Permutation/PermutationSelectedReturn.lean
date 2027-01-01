module

public import SymPlGH.Source.Permutation.PermutationFirstReturnEmbedding
public import Mathlib.GroupTheory.OrderOfElement

/-!
# First return on a finite selected set of darts

An active point has a least positive return to the active set.
Two such returns cannot land at the same point unless they start
at the same point, because the shorter path would otherwise expose
an earlier active point on the longer path.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.Permutation

open Classical

variable {A : Type} [Fintype A] [DecidableEq A]
variable (orbit : Equiv.Perm A) (keep : A → Prop)

theorem exists_positiveReturn (point : {d // keep d}) :
    ∃ steps : ℕ, 0 < steps ∧ keep ((orbit ^ steps) point.val) := by
  refine ⟨Fintype.card (Equiv.Perm A),Fintype.card_pos,?_⟩
  have order : orbit ^ Fintype.card (Equiv.Perm A) = 1 := pow_card_eq_one (x := orbit)
  simpa only [order,Equiv.Perm.one_apply] using point.property

def returnSteps (point : {d // keep d}) : ℕ :=
  Nat.find (exists_positiveReturn orbit keep point)

theorem returnSteps_spec (point : {d // keep d}) :
    0 < returnSteps orbit keep point ∧ keep ((orbit ^ returnSteps orbit keep point) point.val) :=
  Nat.find_spec (exists_positiveReturn orbit keep point)

private theorem returnSteps_avoid (point : {d // keep d}) {steps : ℕ} (positive : 0 < steps)
    (shorter : steps < returnSteps orbit keep point) :
    ¬ keep ((orbit ^ steps) point.val) :=
  fun found => Nat.find_min (exists_positiveReturn orbit keep point) shorter ⟨positive,found⟩

def returnNext (point : {d // keep d}) : {d // keep d} :=
  ⟨(orbit ^ returnSteps orbit keep point) point.val,(returnSteps_spec orbit keep point).2⟩

private theorem returnNext_ne_of_step_lt (x y : {d // keep d})
    (h : returnSteps orbit keep x < returnSteps orbit keep y) :
    returnNext orbit keep x ≠ returnNext orbit keep y := by
  intro equal
  let a := returnSteps orbit keep x
  let b := returnSteps orbit keep y
  have start : (orbit ^ a) x.val = (orbit ^ b) y.val := congrArg Subtype.val equal
  have shorter : (orbit ^ (b-a)) y.val = x.val := by
    apply (orbit^a).injective
    rw [← Equiv.Perm.mul_apply,← pow_add,Nat.add_sub_of_le h.le,start]
  have aPos : 0 < a := (returnSteps_spec orbit keep x).1
  have lt : b-a < returnSteps orbit keep y := by
    change b-a < b
    omega
  have gt : 0 < b-a := Nat.sub_pos_of_lt h
  exact returnSteps_avoid orbit keep y gt lt (shorter.symm ▸ x.property)

theorem returnNext_injective : Function.Injective (returnNext orbit keep) := by
  intro x y same
  by_cases length : returnSteps orbit keep x = returnSteps orbit keep y
  · have read := congrArg Subtype.val same
    change (orbit ^ returnSteps orbit keep x) x.val = (orbit ^ returnSteps orbit keep y) y.val at read
    rw [← length] at read
    exact Subtype.ext ((orbit ^ returnSteps orbit keep x).injective read)
  · rcases lt_or_gt_of_ne length with first | last
    · exact False.elim (returnNext_ne_of_step_lt orbit keep x y first same)
    · exact False.elim (returnNext_ne_of_step_lt orbit keep y x last same.symm)

/-- The induced rotation that skips the points outside the chosen
finite carrier on every cycle. -/
def selectedReturn : Equiv.Perm {d // keep d} :=
  Equiv.ofBijective (returnNext orbit keep) ((Finite.injective_iff_bijective).mp (returnNext_injective orbit keep))

/-- The induced rotation really is a first return along the
ambient cycle, including when only one point of a cycle survives. -/
theorem selectedReturn_firstReturn :
    FirstReturnOnEmbedding orbit (selectedReturn orbit keep) Subtype.val := by
  intro x
  refine ⟨returnSteps orbit keep x,(returnSteps_spec orbit keep x).1,rfl,?_⟩
  intro steps pos lt y meets
  exact returnSteps_avoid orbit keep x pos lt (meets.symm ▸ y.property)

/-- A retained immediate successor needs no skipped flag. -/
theorem selectedReturn_at_nextKept (point : {d // keep d}) (retained : keep (orbit point.val)) :
    (selectedReturn orbit keep point).val = orbit point.val := by
  have earliest : returnSteps orbit keep point ≤ 1 :=
    Nat.find_min' (exists_positiveReturn orbit keep point)
      ⟨Nat.one_pos,by simpa only [pow_one] using retained⟩
  have positive := (returnSteps_spec orbit keep point).1
  have edge : returnSteps orbit keep point = 1 := by omega
  change (orbit ^ returnSteps orbit keep point) point.val = _
  rw [edge,pow_one]

end SymPlGH.Source.Permutation
