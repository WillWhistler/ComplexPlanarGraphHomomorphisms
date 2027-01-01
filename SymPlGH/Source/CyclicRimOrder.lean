module

public import SymPlGH.Bridge.RotationContourNoncrossing

/-!
# A noncrossing circular rim follows the boundary order

Two disjoint edges of the rim give nonalternating pairs in the
measured port order. Removing the two ends of a rim edge leaves
a path, so the other ports are all on one side of that edge.
-/

@[expose] public section

namespace SymPlGH.Source

open PlanarHom
open SymPlGH.Bridge.RotationContour (finRotate_value)

variable {n : ℕ}

/-- Strict alternation is forbidden for rim edges with four
different endpoints. -/
def RimNoncrossing (height : Fin n → Fin n) : Prop :=
  ∀ i j, i ≠ j → i ≠ finRotate n j → finRotate n i ≠ j →
    PortNoncrossing (height i) (height (finRotate n i))
      (height j) (height (finRotate n j))

private def inside (a b x : Fin n) : Prop :=
  min a.val b.val < x.val ∧ x.val < max a.val b.val

private theorem inside_iff_of_noncrossing {a b c d : Fin n}
    (h : PortNoncrossing a b c d) : inside a b c ↔ inside a b d := by
  simp only [PortNoncrossing,Fin.lt_def,Fin.val_min,Fin.val_max] at h
  unfold inside
  rcases h with h | h | ⟨h,k⟩ | ⟨h,k⟩ <;> omega

private theorem tail_inside_iff {m : ℕ} (f : Fin (m+2) → Fin (m+2))
    (noncross : RimNoncrossing f) (a b : Fin (m+2)) (lo : 2 ≤ a.val) (hi : a ≤ b) :
    inside (f 0) (f 1) (f a) ↔ inside (f 0) (f 1) (f b) := by
  have walk (j : ℕ) (haj : a.val ≤ j) (hj : j < m+2) :
      inside (f 0) (f 1) (f a) ↔ inside (f 0) (f 1) (f ⟨j,hj⟩) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases endAtStart : j+1 = a.val
      · have id : (⟨j+1,hj⟩ : Fin (m+2)) = a := Fin.ext endAtStart
        rw [id]
      · have old : j < m+2 := by omega
        let atJ : Fin (m+2) := ⟨j,old⟩
        have next : finRotate (m+2) atJ = (⟨j+1,hj⟩ : Fin (m+2)) :=
          Fin.ext (by rw [finRotate_value]; exact ite_eq_left hj)
        have initial : finRotate (m+2) (0 : Fin (m+2)) = 1 := finRotate_apply_zero
        have first : (0 : Fin (m+2)) ≠ atJ := by
          intro h
          have read := congrArg Fin.val h
          change 0 = j at read
          omega
        have nextFirst : (0 : Fin (m+2)) ≠ finRotate (m+2) atJ := by
          rw [next]
          intro h
          have read := congrArg Fin.val h
          change 0 = j+1 at read
          omega
        have afterFirst : finRotate (m+2) (0 : Fin (m+2)) ≠ atJ := by
          rw [initial]
          intro h
          have read := congrArg Fin.val h
          change 1 = j at read
          omega
        have separate := noncross 0 atJ first nextFirst afterFirst
        rw [next,initial] at separate
        exact (ih (by omega) old).trans (inside_iff_of_noncrossing separate)
  exact walk b.val hi b.isLt

private theorem tail_inverse {m : ℕ} (f : Fin (m+2) ≃ Fin (m+2)) (x : Fin (m+2))
    (neq0 : x ≠ f 0) (neq1 : x ≠ f 1) : 2 ≤ (f.symm x).val := by
  have different0 (eq : (f.symm x).val = 0) : False := by
    apply neq0
    rw [← f.apply_symm_apply x]
    exact congrArg f (Fin.ext eq)
  have different1 (eq : (f.symm x).val = 1) : False := by
    apply neq1
    rw [← f.apply_symm_apply x]
    exact congrArg f (Fin.ext eq)
  by_contra! small
  have either : (f.symm x).val = 0 ∨ (f.symm x).val = 1 := by omega
  exact either.elim different0 different1

private theorem adjacent_head {m : ℕ} (f : Fin (m+2) ≃ Fin (m+2)) (noncross : RimNoncrossing f) :
    min (f 0).val (f 1).val + 1 = max (f 0).val (f 1).val ∨
      (min (f 0).val (f 1).val = 0 ∧ max (f 0).val (f 1).val + 1 = m+2) := by
  let lo := min (f 0).val (f 1).val
  let hi := max (f 0).val (f 1).val
  change lo+1 = hi ∨ (lo = 0 ∧ hi+1 = m+2)
  have bound : hi < m+2 := max_lt (f 0).isLt (f 1).isLt
  have separate : (f 0).val ≠ (f 1).val := by
    intro h
    have p := congrArg Fin.val (f.injective (Fin.ext h))
    change 0 = 1 at p
    omega
  have smaller : lo < hi := by dsimp [lo,hi]; omega
  by_contra! wrong
  let inner : Fin (m+2) := ⟨lo+1,by omega⟩
  have innerIn : inside (f 0) (f 1) inner := by
    change lo < lo+1 ∧ lo+1 < hi
    omega
  have existsOuter : ∃ out : Fin (m+2), out.val < lo ∨ hi < out.val := by
    by_cases loPos : 0 < lo
    · exact ⟨0,Or.inl loPos⟩
    · exact ⟨⟨hi+1,by omega⟩,Or.inr (Nat.lt_succ_self _)⟩
  obtain ⟨out,outside⟩ := existsOuter
  have outerOut : ¬ inside (f 0) (f 1) out := by
    change ¬ (lo < out.val ∧ out.val < hi)
    omega
  have ne0 (x : Fin (m+2)) (h : x.val < lo ∨ hi < x.val) : x ≠ f 0 := by
    intro e
    rw [e] at h
    have loLe : lo ≤ (f 0).val := min_le_left _ _
    have hiGe : (f 0).val ≤ hi := le_max_left _ _
    omega
  have ne1 (x : Fin (m+2)) (h : x.val < lo ∨ hi < x.val) : x ≠ f 1 := by
    intro e
    rw [e] at h
    have loLe : lo ≤ (f 1).val := min_le_right _ _
    have hiGe : (f 1).val ≤ hi := le_max_right _ _
    omega
  have innerNe0 : inner ≠ f 0 := by
    intro e
    rw [e] at innerIn
    have h : (f 0).val = lo ∨ (f 0).val = hi := by dsimp [lo,hi]; omega
    change lo < (f 0).val ∧ (f 0).val < hi at innerIn
    omega
  have innerNe1 : inner ≠ f 1 := by
    intro e
    rw [e] at innerIn
    have h : (f 1).val = lo ∨ (f 1).val = hi := by dsimp [lo,hi]; omega
    change lo < (f 1).val ∧ (f 1).val < hi at innerIn
    omega
  let i := f.symm inner
  let j := f.symm out
  have wi := tail_inverse f inner innerNe0 innerNe1
  have wj := tail_inverse f out (ne0 _ outside) (ne1 _ outside)
  have equivalence : inside (f 0) (f 1) (f i) ↔ inside (f 0) (f 1) (f j) := by
    rcases le_total i j with order | order
    · exact tail_inside_iff f noncross i j wi order
    · exact (tail_inside_iff f noncross j i wj order).symm
  dsimp only [i,j] at equivalence
  rw [f.apply_symm_apply,f.apply_symm_apply] at equivalence
  exact outerOut (equivalence.mp innerIn)

/-- Measured ranks of any neighbouring rim ends are neighbours
in one of the two directions on the measured circle. -/
theorem rimAdjacent_of_noncrossing {m : ℕ} (f : Fin (m+2) ≃ Fin (m+2))
    (noncross : RimNoncrossing f) (i : Fin (m+2)) :
    min (f i).val (f (finRotate (m+2) i)).val + 1 =
      max (f i).val (f (finRotate (m+2) i)).val ∨
      (min (f i).val (f (finRotate (m+2) i)).val = 0 ∧
       max (f i).val (f (finRotate (m+2) i)).val + 1 = m+2) := by
  let shift := finCycle i
  have commutes (j : Fin (m+2)) : shift (finRotate (m+2) j) = finRotate (m+2) (shift j) := by
    change finCycle i (finRotate (m+2) j) = finRotate (m+2) (finCycle i j)
    rw [finCycle_eq_finRotate_iterate,← Function.iterate_succ_apply,Function.iterate_succ_apply']
  have head : shift 0 = i := by simp [shift]
  have second : shift 1 = finRotate (m+2) i := by
    rw [← head,← commutes]
    exact congrArg shift finRotate_apply_zero.symm
  let moved := shift.trans f
  have noCross : RimNoncrossing moved := by
    intro a b ab an na
    change PortNoncrossing (f (shift a)) (f (shift (finRotate (m+2) a)))
      (f (shift b)) (f (shift (finRotate (m+2) b)))
    rw [commutes,commutes]
    apply noncross
    · exact shift.injective.ne ab
    · rw [← commutes]
      exact shift.injective.ne an
    · rw [← commutes]
      exact shift.injective.ne na
  have result := adjacent_head moved noCross
  change min (f (shift 0)).val (f (shift 1)).val + 1 =
      max (f (shift 0)).val (f (shift 1)).val ∨
    (min (f (shift 0)).val (f (shift 1)).val = 0 ∧
      max (f (shift 0)).val (f (shift 1)).val + 1 = m+2) at result
  rwa [head,second] at result

private theorem step_of_adjacent {a b : Fin n}
    (h : min a.val b.val + 1 = max a.val b.val ∨
      (min a.val b.val = 0 ∧ max a.val b.val + 1 = n)) :
    b = finRotate n a ∨ b = (finRotate n).symm a := by
  have lower : a.val ≤ b.val ∨ b.val ≤ a.val := le_total _ _
  rcases h with near | ⟨first,last⟩
  · rcases lower with h | h
    · left
      rw [min_eq_left h,max_eq_right h] at near
      apply Fin.ext
      rw [finRotate_value,ite_eq_left (near ▸ b.isLt)]
      exact near.symm
    · right
      apply (finRotate n).injective
      rw [Equiv.apply_symm_apply]
      rw [min_eq_right h,max_eq_left h] at near
      apply Fin.ext
      rw [finRotate_value,ite_eq_left (near ▸ a.isLt)]
      exact near
  · rcases lower with h | h
    · right
      apply (finRotate n).injective
      rw [Equiv.apply_symm_apply]
      rw [min_eq_left h] at first
      rw [max_eq_right h] at last
      apply Fin.ext
      rw [finRotate_value,ite_eq_right (by omega),first]
    · left
      rw [min_eq_right h] at first
      rw [max_eq_left h] at last
      apply Fin.ext
      rw [first,finRotate_value,ite_eq_right (by omega)]

private theorem rotate_twice_ne {m : ℕ} (i : Fin (m+3)) :
    finRotate (m+3) (finRotate (m+3) i) ≠ i := by
  intro equality
  have values := congrArg Fin.val equality
  simp only [finRotate_value] at values
  split_ifs at values <;> omega

/-- The measured circle of a noncrossing rim has the given
cyclic order or its reverse, with one direction on the whole row. -/
theorem rimOrder_forward_or_backward {m : ℕ} (f : Fin (m+3) ≃ Fin (m+3))
    (noncross : RimNoncrossing f) :
    Function.Semiconj f (finRotate (m+3)) (finRotate (m+3)) ∨
      Function.Semiconj f (finRotate (m+3)) (finRotate (m+3)).symm := by
  let next := finRotate (m+3)
  have step (i : Fin (m+3)) : f (next i) = next (f i) ∨ f (next i) = next.symm (f i) :=
    step_of_adjacent (rimAdjacent_of_noncrossing f noncross i)
  have distinct (i : Fin (m+3)) : f (next (next i)) ≠ f i :=
    f.injective.ne (rotate_twice_ne i)
  have forward (i : Fin (m+3)) (same : f (next i) = next (f i)) :
      f (next (next i)) = next (f (next i)) := by
    rcases step (next i) with same' | opposite
    · exact same'
    · rw [same,Equiv.symm_apply_apply] at opposite
      exact (distinct i opposite).elim
  have backward (i : Fin (m+3)) (same : f (next i) = next.symm (f i)) :
      f (next (next i)) = next.symm (f (next i)) := by
    rcases step (next i) with opposite | same'
    · rw [same,Equiv.apply_symm_apply] at opposite
      exact (distinct i opposite).elim
    · exact same'
  have visit (i : Fin (m+3)) : (next : Fin (m+3) → Fin (m+3))^[i.val] 0 = i := by
    change ((finRotate (m+3)) : Fin (m+3) → Fin (m+3))^[i.val] 0 = i
    rw [← finCycle_eq_finRotate_iterate (k := i)]
    simp
  rcases step 0 with start | start
  · left
    have all (k : ℕ) : let i := (next : Fin (m+3) → Fin (m+3))^[k] 0
        f (next i) = next (f i) := by
      induction k with
      | zero => exact start
      | succ k ih =>
        dsimp only
        rw [Function.iterate_succ_apply']
        exact forward _ ih
    intro i
    exact visit i ▸ all i.val
  · right
    have all (k : ℕ) : let i := (next : Fin (m+3) → Fin (m+3))^[k] 0
        f (next i) = next.symm (f i) := by
      induction k with
      | zero => exact start
      | succ k ih =>
        dsimp only
        rw [Function.iterate_succ_apply']
        exact backward _ ih
    intro i
    exact visit i ▸ all i.val

end SymPlGH.Source
