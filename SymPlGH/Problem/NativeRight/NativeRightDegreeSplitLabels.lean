module

public import SymPlGH.Problem.NativeRight.NativeRightEntranceResidues

/-!
# Read the original generator labels of a degree split

At a fixed last source the half-degree determines the first source.
The internal source of a binary split is the first source of its
right child. It is a unit because the shift is even and the phase
period is a power of two.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.RightCarryLabel

open SymPlGH.TwoSorted.FieldReaderCycle

variable {period phasePeriod : ℕ}
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (last : NativeSourceUnit period phasePeriod)

include twoPower in
theorem coprime_evenShift (k : ℕ) :
    (2*k+last.val.val).Coprime phasePeriod := by
  obtain ⟨a,rfl⟩ := twoPower
  cases a with
  | zero => simp
  | succ a =>
      have reorder : Nat.Coprime last.val.val 2 :=
        (Nat.coprime_pow_right_iff (Nat.succ_pos a) _ _).1 last.property
      have odd : Odd (2*k+last.val.val) := (even_two.mul_right k).add_odd reorder.odd_of_right
      exact (Nat.coprime_pow_right_iff (Nat.succ_pos a) _ _).2 odd.coprime_two_right

/-- The original higher carry of this degree ends at the named source.
Its bounded residue keeps the current and the first source. -/
def endsAt (k : ℕ) : RightCarryLabel period phasePeriod := by
  have positive := Nat.zero_lt_of_lt last.val.isLt
  let power : Fin period := ⟨k % period,Nat.mod_lt k positive⟩
  let raw := 2*k+last.val.val
  let firstVal := raw % period
  have bounded : firstVal < period := Nat.mod_lt raw positive
  have sourceEq := Nat.mod_modEq raw period
  have reduced : (firstVal : ZMod phasePeriod) = (raw : ZMod phasePeriod) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 (sourceEq.of_dvd divides)
  have unit : firstVal.Coprime phasePeriod := by
    apply (ZMod.isUnit_iff_coprime _ _).1
    rw [reduced]
    exact (ZMod.isUnit_iff_coprime _ _).2 (coprime_evenShift twoPower last k)
  refine ⟨(power,(⟨⟨firstVal,bounded⟩,unit⟩,last)),?_⟩
  exact sourceEq.trans (((Nat.mod_modEq k period).symm.mul_left 2).add_right last.val.val)

/-- A split label ends at the last source. -/
@[simp] theorem endsAt_finish (k : ℕ) : (endsAt divides twoPower last k).finish = last := rfl

/-- The power of the label ending at `k` is `k mod period`. -/
@[simp] theorem endsAt_power (k : ℕ) : (endsAt divides twoPower last k).power.val = k % period := rfl

/-- A split label of `k` arms starts at `2 k` plus the last source modulo the period. -/
@[simp] theorem endsAt_start (k : ℕ) :
    (endsAt divides twoPower last k).start.val.val = (2*k+last.val.val) % period := rfl

/-- Reducing the degree modulo the fixed period changes neither
of the two original sources nor the selected current label. -/
@[simp] theorem endsAt_mod (k : ℕ) :
    endsAt divides twoPower last (k % period) = endsAt divides twoPower last k := by
  apply Subtype.ext
  refine Prod.ext (Fin.ext (Nat.mod_mod _ _)) (Prod.ext ?_ rfl)
  apply Subtype.ext
  apply Fin.ext
  simp only [endsAt_start]
  exact ((Nat.mod_modEq k period).mul_left 2).add_right last.val.val

/-- The ordered binary split uses precisely the first source
of the right child as the last source of its left child. -/
def splitAtDegrees (a b : ℕ) : Adjacent period phasePeriod :=
  let right := endsAt divides twoPower last b
  ⟨(endsAt divides twoPower right.start a,right),rfl⟩

/-- The left label of the split at degrees `a, b` is the label of degree `a` that ends where the
    label of degree `b` ending at the last source starts. -/
@[simp] theorem splitAtDegrees_left (a b : ℕ) :
    (splitAtDegrees divides twoPower last a b).val.1 =
      endsAt divides twoPower (endsAt divides twoPower last b).start a := rfl

/-- The right part of a split at degrees is the split label of the second degree. -/
@[simp] theorem splitAtDegrees_right (a b : ℕ) :
    (splitAtDegrees divides twoPower last a b).val.2 = endsAt divides twoPower last b := rfl

/-- The split at degrees depends on the right degree only modulo the period. -/
@[simp] theorem splitAtDegrees_mod_right (a b : ℕ) :
    splitAtDegrees divides twoPower last a (b % period) = splitAtDegrees divides twoPower last a b := by
  simp only [splitAtDegrees,endsAt_mod]

/-- The paid coupon selected at the sum degree has the original
two outside sources and the prescribed left-then-right order. -/
theorem joined_splitAtDegrees (a b : ℕ) :
    joined (splitAtDegrees divides twoPower last a b) = endsAt divides twoPower last (a+b) := by
  apply Subtype.ext
  refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ rfl)
  · simp only [joined_power,splitAtDegrees_left,splitAtDegrees_right,endsAt_power]
    exact (Nat.add_mod a b period).symm
  · apply Subtype.ext
    apply Fin.ext
    simp only [joined_start,splitAtDegrees_left,endsAt_start,Nat.add_mod_mod,Nat.mul_add,Nat.add_assoc]

/-- The i-th split emits one original unit-degree socket and
retains the remaining original suffix ending at the same source. -/
def tailSplitNode (m i : ℕ) : Adjacent period phasePeriod :=
  splitAtDegrees divides twoPower last 1 (m-(i+1))

/-- Every split is on the original suffix of the declared degree. -/
theorem tailSplitNode_parent {m i : ℕ} (h : i < m) :
    joined (tailSplitNode divides twoPower last m i) = endsAt divides twoPower last (m-i) := by
  rw [tailSplitNode,joined_splitAtDegrees,show 1+(m-(i+1)) = m-i by omega]

/-- In the original left-to-right order, the retained suffix of
one split is exactly the parent of the next split. -/
theorem tailSplitNode_sameSuffix {m i : ℕ} (h : i+1 < m) :
    (tailSplitNode divides twoPower last m i).val.2 =
      joined (tailSplitNode divides twoPower last m (i+1)) := by
  rw [tailSplitNode_parent divides twoPower last h]
  rfl

/-- Print the bounded tags in the original left-to-right split order. -/
def tailSplitNodes (m : ℕ) : List (Adjacent period phasePeriod) :=
  (List.range (m-1)).map (tailSplitNode divides twoPower last m)

/-- A tail of `m` sites has `m - 1` split nodes. -/
@[simp] theorem tailSplitNodes_length (m : ℕ) :
    (tailSplitNodes divides twoPower last m).length = m-1 := by
  rw [tailSplitNodes,List.length_map,List.length_range]

/-- The final retained suffix is the last original unit-degree socket. -/
theorem tailSplitNode_last {m : ℕ} (h : 2 ≤ m) :
    (tailSplitNode divides twoPower last m (m-2)).val.2 = endsAt divides twoPower last 1 := by
  rw [tailSplitNode,splitAtDegrees_right,show m-(m-2+1) = 1 by omega]

end SymPlGH.TwoSorted.RightCarryLabel
