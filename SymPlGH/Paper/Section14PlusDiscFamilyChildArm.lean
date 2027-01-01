module

public import SymPlGH.Paper.Section14PlusDiscC1Codes
public import SymPlGH.Paper.Section14PlusDiscList

/-! Paths of the holes read off the finite arrangement code of a C1 body. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs

variable {n : ℕ}

/-- Every item takes one right step to reach its suffix. A hole contributes
its own left step before the remaining paths. -/
def childArmPaths : List (ArrItem n) → List (List Step)
  | [] => []
  | .hole _ _ _ _ :: l => [Step.tens_l] :: (childArmPaths l).map (Step.tens_r :: ·)
  | .leg _ _ :: l => (childArmPaths l).map (Step.tens_r :: ·)

theorem childArmPaths_length (S : CouponSignature n) :
    ∀ (l : List (ArrItem n)) (t : List (List (Fin n))),
    (childArmPaths l).length = (decodeArr S l t).2.2.holes
  | [], _ => rfl
  | .hole _ _ _ _ :: l, t => by
    change (_ :: (childArmPaths l).map _).length = 1 + (decodeArr S l t).2.2.holes
    rw [List.length_cons, List.length_map, childArmPaths_length S l t, Nat.add_comm]
  | .leg _ _ :: l, t => by
    change ((childArmPaths l).map _).length = 0 + (decodeArr S l t).2.2.holes
    rw [List.length_map, childArmPaths_length S l t, Nat.zero_add]

theorem childArmPaths_nonempty :
    ∀ (l : List (ArrItem n)) (p : List Step), p ∈ childArmPaths l → p ≠ []
  | [], _, h => absurd h List.not_mem_nil
  | .hole _ _ _ _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      simp
  | .leg _ _ :: _, _, h => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    simp


end SymPlGH.Paper.Section14Record
