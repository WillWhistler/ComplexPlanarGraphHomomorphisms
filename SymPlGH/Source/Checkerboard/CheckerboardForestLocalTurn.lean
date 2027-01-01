module

public import SymPlGH.Source.Checkerboard.CheckerboardForestDartSwap
public import SymPlGH.Source.Permutation.PermutationMarkedSegmentSwap

/-!
# Local turns within a forest contour

Between consecutive tree crossings or external ports, a contour
advances in one original row. Each of its intervening flags is
absent from both the kept forest and the active ports.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation

private theorem pow_after_right_rewire {A : Type*} (p rewire : Perm A) (start : A) (length : ℕ)
    (fixed : ∀ k : ℕ, 0 < k → k < length → rewire (((p * rewire) ^ k) start) = ((p * rewire) ^ k) start) :
    ∀ k : ℕ, 0 < k → k ≤ length → (p ^ k) (rewire start) = ((p * rewire) ^ k) start := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro _ before
    by_cases first : k = 0
    · subst k
      rw [pow_one,pow_one,Equiv.Perm.mul_apply]
    · have positive : 0 < k := Nat.pos_of_ne_zero first
      rw [pow_succ',Equiv.Perm.mul_apply,ih positive (by omega),pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,fixed k positive (by omega)]

variable {source : MapCode} (well : source.WellFormed)

/-- The departure after the displayed previous crossing and the
next crossing lie in one original successor row. No other kept
port occurs strictly between them in that row. -/
theorem checkerboardForestContour_localSegment {D : Type*}
    (p : Perm (Fin source.dartCount)) (used : Set source.CanonicalEdgeDart)
    (origin : D → Fin source.dartCount) (d : D) (length first last : ℕ)
    (ordered : first < last) (inside : last ≤ length)
    (skip :
      ∀ n : ℕ, 0 < n → n < length → ∀ e, ((p * checkerboardForestDartSwap well used) ^ n) (origin d) ≠ origin e)
    (gap :
      ∀ n : ℕ, first < n → n < last →
        source.checkerboardEdgeName well (((p * checkerboardForestDartSwap well used) ^ n) (origin d)) ∉ used) :
    let rewire := checkerboardForestDartSwap well used
    let read (k : ℕ) := ((p * rewire) ^ k) (origin d)
    FirstReturnSegment p
      ({a | source.checkerboardEdgeName well a ∈ used} ∪ Set.range origin) (rewire (read first)) (read last) := by
  let rewire := checkerboardForestDartSwap well used
  let read (k : ℕ) := ((p * rewire) ^ k) (origin d)
  have shift (k : ℕ) : ((p * rewire) ^ k) (read first) = read (k + first) := by
    rw [show read (k+first) = ((p * rewire) ^ (k+first)) (origin d) from rfl,pow_add,Equiv.Perm.mul_apply]
  have route := pow_after_right_rewire p rewire (read first) (last-first) (fun k pos early => by
    rw [shift,checkerboardForestDartSwap_apply,ite_eq_right (gap (k+first) (by omega) (by omega))])
  refine ⟨last-first,by omega,?_,?_⟩
  · change (p ^ (last-first)) (rewire (read first)) = read last
    rw [route _ (by omega) le_rfl,shift,Nat.sub_add_cancel ordered.le]
  · intro k positive early marked
    change (p ^ k) (rewire (read first)) ∈
      ({a | source.checkerboardEdgeName well a ∈ used} ∪ Set.range origin) at marked
    rw [route k positive early.le,shift] at marked
    rcases marked with forest | ⟨e,live⟩
    · exact gap (k+first) (by omega) (by omega) forest
    · exact skip (k+first) (by omega) (by omega) e live.symm

end SymPlGH.Source.MapCode
