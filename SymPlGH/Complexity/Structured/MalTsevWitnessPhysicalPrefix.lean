module

public import SymPlGH.Complexity.Structured.MalTsevWitnessPhysicalStepBridge
public import SymPlGH.Encoding.FinListUniformSize

/-!
# Semantic scan of physical Mal'tsev witness rows

This recursion composes the checked physical one-step machine over a
specified number of coordinates. It proves exact agreement with the
certified witness-table membership recursion when the base and query
rows represent that table. A standard-TM2 outer fold and its uniform
intermediate-size bound remain separate.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

/-- Iterate the checked physical update over initial coordinates.
The range test makes the recursion total even when asked for more than
the declared arity. -/
noncomputable def physicalMalTsevMembershipPrefix
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target : Fin n → Fin d)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d)))
    (base : Option (List (Fin d))) :
    ℕ → Option (List (Fin d))
  | 0 => base
  | k + 1 =>
      (physicalMalTsevMembershipPrefix default operation target
        keys rows base k).bind fun current =>
        if h : k < n then
          physicalMalTsevMembershipStep default operation target
            keys rows ⟨k, h⟩ current
        else some current

/-- The physically interpreted scan is exactly the list form of the
semantic certified membership prefix, for every requested length. -/
theorem physicalMalTsevMembershipPrefix_eq_semantic
    {d n : ℕ} {relation : (Fin n → Fin d) → Prop}
    (table : MalTsevWitnessTable relation)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d)))
    (hquery : ∀ (i : Fin n) (value : Fin d),
      table.query i value =
        physicalMalTsevWitnessQuery n keys rows i.val value)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target : Fin n → Fin d)
    (base : Option (List (Fin d)))
    (hbase : base = table.base.map List.ofFn)
    (length : ℕ) :
    physicalMalTsevMembershipPrefix default operation target
        keys rows base length =
      (table.membershipPrefix operation target length).map
        List.ofFn := by
  induction length with
  | zero =>
      simpa [physicalMalTsevMembershipPrefix,
        MalTsevWitnessTable.membershipPrefix] using hbase
  | succ length ih =>
      by_cases h : length < n
      · rw [physicalMalTsevMembershipPrefix,
          MalTsevWitnessTable.membershipPrefix, ih]
        simp only [dite_eq_left h]
        cases hprevious : table.membershipPrefix operation target length with
        | none => simp
        | some current =>
            simp only [Option.map_some, Option.bind_some]
            exact physicalMalTsevMembershipStep_eq_semantic
              table keys rows hquery default operation target current
                ⟨length, h⟩
      · rw [physicalMalTsevMembershipPrefix,
          MalTsevWitnessTable.membershipPrefix, ih]
        simp only [dite_eq_right h]
        cases hprevious : table.membershipPrefix operation target length <;>
          simp

/-- The final physical validity answer agrees with the certified
semantic membership decision. -/
theorem physicalMalTsevMembershipPrefix_isSome
    {d n : ℕ} {relation : (Fin n → Fin d) → Prop}
    (table : MalTsevWitnessTable relation)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d)))
    (hquery : ∀ (i : Fin n) (value : Fin d),
      table.query i value =
        physicalMalTsevWitnessQuery n keys rows i.val value)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target : Fin n → Fin d)
    (base : Option (List (Fin d)))
    (hbase : base = table.base.map List.ofFn) :
    (physicalMalTsevMembershipPrefix default operation target
      keys rows base n).isSome =
        table.decideMembership operation target := by
  rw [physicalMalTsevMembershipPrefix_eq_semantic table keys rows
    hquery default operation target base hbase n]
  simp [MalTsevWitnessTable.decideMembership]

end SymPlGH.Complexity.Structured
