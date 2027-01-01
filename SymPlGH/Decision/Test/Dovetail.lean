module

public import SymPlGH.Decision.Run.SheetCode
public import SymPlGH.Assembly.FiniteType
public import Mathlib.Computability.Partrec

/-!
# Deciding finite raw type by two searches

See Section 41 and Theorem 45.2. At a code denoting a sheet, finite raw type is
decided by running two searches side by side: a search for a positive
certificate (Sections 41, 42, 43, 44 and 45), sound and complete for FRT, and a search for a negative
witness, sound and complete for its failure. At every code that passes a
computable test guaranteeing that it denotes a sheet, one of the two searches
succeeds, so the first success (an unbounded minimization over a computable
Boolean predicate) is a total computable function deciding FRT
(`exists_test`). Codes failing that test are answered `false` at once.
-/

@[expose] public section

namespace SymPlGH.Decision.Test

open SymPlGH.Assembly SymPlGH.Decision.Run

/-- A search for positive certificates (Theorem 43.4): computable,
sound for FRT with no FRT hypothesis, and complete at FRT. -/
structure PositiveSearch where
  /-- Whether the certificate with number `k` passes at a code. -/
  pos : SheetCode → ℕ → Bool
  computable : Computable₂ pos
  sound : ∀ c S k, Denotes c S → S.IsSheet → pos c k = true → S.FRT
  complete : ∀ c S, Denotes c S → S.IsSheet → S.FRT → ∃ k, pos c k = true

/-- A search for negative witnesses (Section 41): computable, sound
for the failure of FRT, and complete when FRT fails. -/
structure NegativeSearch where
  /-- Whether the witness with number `k` is found at a code. -/
  neg : SheetCode → ℕ → Bool
  computable : Computable₂ neg
  sound : ∀ c S k, Denotes c S → S.IsSheet → neg c k = true → ¬ S.FRT
  complete : ∀ c S, Denotes c S → S.IsSheet → ¬ S.FRT → ∃ k, neg c k = true

variable (gate : SheetCode → Bool) (P : PositiveSearch) (N : NegativeSearch)

/-- One step of the combined search: stop at once on a code failing the gate,
and otherwise at the first success of either search. -/
def step (c : SheetCode) (k : ℕ) : Bool :=
  !gate c || P.pos c k || N.neg c k

/-- If every code passing the gate denotes a sheet, every code has a dovetailing step at which the
    test answers. -/
theorem exists_step (hgate : ∀ c, gate c = true → ∃ T, Denotes c T ∧ T.IsSheet)
    (c : SheetCode) : ∃ k, step gate P N c k = true := by
  by_cases hc : gate c = true
  · obtain ⟨T, hT, hs⟩ := hgate c hc
    by_cases hf : T.FRT
    · obtain ⟨k, hk⟩ := P.complete c T hT hs hf
      exact ⟨k, by simp [step, hk]⟩
    · obtain ⟨k, hk⟩ := N.complete c T hT hs hf
      exact ⟨k, by simp [step, hk]⟩
  · exact ⟨0, by simp [step, hc]⟩

end SymPlGH.Decision.Test
