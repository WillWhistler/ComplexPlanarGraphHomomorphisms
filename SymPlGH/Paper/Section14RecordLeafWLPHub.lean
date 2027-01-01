module

public import SymPlGH.Paper.Section14RecordMoveWLP

/-!
# The tree of the hub of the unshaded doubled leaf, on its tokens (Lemma 14.11, proof of Lemma 14.23)

The cleared tree of the hub (`hubSplit`) is read off the first tokens of the tree: an equality tensor whose first leg
is a corner leaf, crossed or not, or a corner leaf crossed or not (`hubSplitCode_eq`); the further legs are kept as
their number and their tokens. The tree of the hub after the move (`hubAfter`) has the tokens of the readout leaf of
(B2), when there is one, before those of the further legs (`hubAfter_code`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH

/-- **The cleared tree of the hub, read off its tokens**: the string `U`, the name of the corner and the further legs
(their number and their tokens). -/
def hubSplitCode (c : List ℕ) : Option (Option (ℕ × ℕ × Bool) × ℕ × (ℕ × List ℕ)) :=
  if c.getD 0 9 = 0 ∧ 1 ≤ c.getD 1 0 ∧ c.getD 2 9 = 1 ∧ c.getD 6 9 = 3 then
    some (some (c.getD 3 0, c.getD 4 0, decide (c.getD 5 0 = 1)), c.getD 7 0, (c.getD 1 0 - 1, c.drop 8))
  else if c.getD 0 9 = 0 ∧ 1 ≤ c.getD 1 0 ∧ c.getD 2 9 = 3 then
    some (none, c.getD 3 0, (c.getD 1 0 - 1, c.drop 4))
  else if c.getD 0 9 = 1 ∧ c.getD 4 9 = 3 ∧ c.length = 6 then
    some (some (c.getD 1 0, c.getD 2 0, decide (c.getD 3 0 = 1)), c.getD 5 0, (0, []))
  else if c.getD 0 9 = 3 ∧ c.length = 2 then some (none, c.getD 1 0, (0, []))
  else none

/-- The further legs read as their number and tokens. -/
def hubLegs (x : Option (ℕ × ℕ × Bool) × ℕ × RForest) : Option (ℕ × ℕ × Bool) × ℕ × (ℕ × List ℕ) :=
  (x.1, x.2.1, (x.2.2.length, x.2.2.code))

theorem code_head_ne_three_of_ne_corner (t : RTree) (h : ∀ c, t ≠ .corner c) : t.code.getD 0 9 ≠ 3 := by
  cases t with
  | equality cs => simp [RTree.code]
  | crossing => simp [RTree.code]
  | readout => simp [RTree.code]
  | corner c => exact absurd rfl (h c)

theorem toNat_eq_one (b : Bool) : decide (b.toNat = 1) = b := by cases b <;> rfl

/-- **The cleared tree of the hub on its tokens.** -/
theorem hubSplitCode_eq (t : RTree) : hubSplitCode t.code = (hubSplit t).map hubLegs := by
  cases t with
  | equality cs =>
    cases cs with
    | nil => simp [hubSplitCode, hubSplit, RTree.code, RForest.code, RForest.length]
    | cons t₁ th =>
      cases t₁ with
      | equality cs' => simp [hubSplitCode, hubSplit, RTree.code, RForest.code, RForest.length]
      | crossing k p inv c' =>
        by_cases hc : ∃ cz, c' = .corner cz
        · obtain ⟨cz, rfl⟩ := hc
          simp [hubSplitCode, hubSplit, RTree.code, RForest.code, RForest.length, hubLegs, toNat_eq_one]
        · push_neg at hc
          have h3 := code_head_ne_three_of_ne_corner c' hc
          have e : hubSplit (.equality (.cons (.crossing k p inv c') th)) = none := by
            cases c' with
            | corner cz => exact absurd rfl (hc cz)
            | _ => rfl
          rw [e]
          simp only [hubSplitCode, RTree.code, RForest.code, RForest.length, List.cons_append, Option.map_none]
          cases c' with
          | corner cz => exact absurd rfl (hc cz)
          | _ => simp_all [RTree.code]
      | readout => simp [hubSplitCode, hubSplit, RTree.code, RForest.code, RForest.length]
      | corner cz => simp [hubSplitCode, hubSplit, RTree.code, RForest.code, RForest.length, hubLegs]
  | crossing k p inv c' =>
    cases c' with
    | corner cz => simp [hubSplitCode, hubSplit, RTree.code, hubLegs, RForest.length, RForest.code, toNat_eq_one]
    | equality cs => simp [hubSplitCode, hubSplit, RTree.code]
    | crossing => simp [hubSplitCode, hubSplit, RTree.code]
    | readout => simp [hubSplitCode, hubSplit, RTree.code]
  | readout => simp [hubSplitCode, hubSplit, RTree.code]
  | corner cz => simp [hubSplitCode, hubSplit, RTree.code, hubLegs, RForest.length, RForest.code]

/-- **The tokens of the tree of the hub after the move**, from the further legs (their number and tokens). -/
def hubAfterCode : Option (ℕ × ℕ × ℕ) → ℕ → List ℕ → List ℕ
  | some (key, k, p), 0, _ => [2, key, k, p, 0]
  | some (key, k, p), n, l => 0 :: (n + 1) :: 2 :: key :: k :: p :: 0 :: l
  | none, n, l => if n = 1 then l else 0 :: n :: l

theorem hubAfter_code (ro : Option (ℕ × ℕ × ℕ)) (th : RForest) :
    (hubAfter ro th).code = hubAfterCode ro th.length th.code := by
  rcases ro with _ | ⟨key, k, p⟩
  · cases th with
    | nil => simp [hubAfter, hubAfterCode, RTree.code, RForest.length, RForest.code]
    | cons t rest =>
      cases rest with
      | nil => simp [hubAfter, hubAfterCode, RForest.length, RForest.code]
      | cons t' rest' => simp [hubAfter, hubAfterCode, RTree.code, RForest.length, RForest.code]
  · cases th with
    | nil => simp [hubAfter, hubAfterCode, RTree.code, RForest.length]
    | cons t rest => simp [hubAfter, hubAfterCode, RTree.code, RForest.length, RForest.code]

end SymPlGH.Paper.Section14Record
