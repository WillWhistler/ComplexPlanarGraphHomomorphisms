module

public import SymPlGH.Paper.OrderEightFamily.PhasesBase

public import SymPlGH.Paper.OrderEightFamily.DiagonalH2
public import SymPlGH.Paper.OrderEightFamily.DiagonalHyp
public import SymPlGH.Paper.OrderEightFamily.DiagonalI2
public import SymPlGH.Paper.OrderEightFamily.DiagonalZ4
public import SymPlGH.Paper.OrderEightFamily.DiagonalZ4bar
public import SymPlGH.Paper.OrderEightFamily.DiagonalR
public import SymPlGH.Paper.OrderEightFamily.DiagonalZ
public import SymPlGH.Paper.OrderEightFamily.DiagonalE0
public import SymPlGH.Paper.OrderEightFamily.DiagonalE1
public import SymPlGH.Paper.OrderEightFamily.DiagonalE2
public import SymPlGH.Paper.OrderEightFamily.DiagonalE3

/-!
# The phases over the twelve cores

For each of the twelve cores and each order `n ≤ 8` at which it occurs: every `D K D` with
`δ 0 = 0` of finite type is of group type or equivalent to a matrix of the family (the lemmas on
the phases of Section 46.4 and Section 50.10 of the paper, with the lists of Lemma 50.32).
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper

/-- The conclusion over the core `b` with `m` classes at order `n`. -/
def PhasesConclusion (b : List (ZMod 4)) (m n : ℕ) [NeZero n] : Prop :=
  ∀ δ : Fin n → ZMod 4, δ 0 = 0 → FiniteType (ofExponents (dkdExponent (coreKx b m n) δ)) →
    IsOfGroupType (ofExponents (dkdExponent (coreKx b m n) δ)) ∨
      ∃ e j k l, EquivalentHere (ofExponents (dkdExponent (coreKx b m n) δ)) (family e j k l)

theorem phasesJ1 : PhasesConclusion [0, 0, 0, 0, 0, 0] 1 1 := fun δ _ _ => Or.inl (isOfGroupType_J δ)

theorem phasesJ2 : PhasesConclusion [0, 0, 0, 0, 0, 0] 1 2 := fun δ _ _ => Or.inl (isOfGroupType_J δ)

theorem phasesJ3 : PhasesConclusion [0, 0, 0, 0, 0, 0] 1 3 := fun δ _ _ => Or.inl (isOfGroupType_J δ)

theorem phasesJ4 : PhasesConclusion [0, 0, 0, 0, 0, 0] 1 4 := fun δ _ _ => Or.inl (isOfGroupType_J δ)

theorem phasesJ5 : PhasesConclusion [0, 0, 0, 0, 0, 0] 1 5 := fun δ _ _ => Or.inl (isOfGroupType_J δ)

theorem phasesJ6 : PhasesConclusion [0, 0, 0, 0, 0, 0] 1 6 := fun δ _ _ => Or.inl (isOfGroupType_J δ)

theorem phasesJ7 : PhasesConclusion [0, 0, 0, 0, 0, 0] 1 7 := fun δ _ _ => Or.inl (isOfGroupType_J δ)

theorem phasesJ8 : PhasesConclusion [0, 0, 0, 0, 0, 0] 1 8 := fun δ _ _ => Or.inl (isOfGroupType_J δ)

theorem phasesH22 : PhasesConclusion [2, 0, 0, 0, 0, 0] 2 2 :=
  phases_of_diag (by funext x y; revert x y; decide +kernel) diagH22 (by decide +kernel)

theorem phasesH24 : PhasesConclusion [2, 0, 0, 0, 0, 0] 2 4 :=
  phases_of_diag (by funext x y; revert x y; decide +kernel) diagH24 (by decide +kernel)

theorem phasesH26 : PhasesConclusion [2, 0, 0, 0, 0, 0] 2 6 :=
  phases_of_diag (by funext x y; revert x y; decide +kernel) diagH26 (by decide +kernel)

theorem phasesH28 : PhasesConclusion [2, 0, 0, 0, 0, 0] 2 8 :=
  phases_of_diag (by funext x y; revert x y; decide +kernel) diagH28 (by decide +kernel)

theorem phasesHyp4 : PhasesConclusion [0, 2, 0, 0, 0, 0] 4 4 :=
  phases_of_diag (by funext x y; revert x y; decide +kernel) diagHyp4 (by decide +kernel)

theorem phasesHyp8 : PhasesConclusion [0, 2, 0, 0, 0, 0] 4 8 :=
  phases_of_diag (by funext x y; revert x y; decide +kernel) diagHyp8 (by decide +kernel)

theorem phasesI24 : PhasesConclusion [2, 2, 0, 0, 0, 0] 4 4 :=
  phases_of_diag (by funext x y; revert x y; decide +kernel) diagI24 (by decide +kernel)

theorem phasesI28 : PhasesConclusion [2, 2, 0, 0, 0, 0] 4 8 :=
  phases_of_diag (by funext x y; revert x y; decide +kernel) diagI28 (by decide +kernel)

theorem phasesZ44 : PhasesConclusion [1, 2, 0, 0, 0, 0] 4 4 :=
  phases_of_diag (by funext x y; revert x y; decide +kernel) diagZ44 (by decide +kernel)

theorem phasesZ48 : PhasesConclusion [1, 2, 0, 0, 0, 0] 4 8 :=
  phases_of_diag (by funext x y; revert x y; decide +kernel) diagZ48 (by decide +kernel)

theorem phasesZ4bar4 : PhasesConclusion [3, 2, 0, 0, 0, 0] 4 4 :=
  phases_of_diag (by funext x y; revert x y; decide +kernel) diagZ4bar4 (by decide +kernel)

theorem phasesZ4bar8 : PhasesConclusion [3, 2, 0, 0, 0, 0] 4 8 :=
  phases_of_diag (by funext x y; revert x y; decide +kernel) diagZ4bar8 (by decide +kernel)

theorem phasesR8 : PhasesConclusion [0, 0, 2, 2, 0, 0] 8 8 :=
  phases_of_diag (by funext x y; revert x y; decide +kernel) diagR8 (by decide +kernel)

theorem phasesZ8 : PhasesConclusion [1, 0, 2, 2, 0, 0] 8 8 :=
  phases_of_diag (by funext x y; revert x y; decide +kernel) diagZ8 (by decide +kernel)

theorem phasesE08 : PhasesConclusion [0, 1, 2, 2, 0, 0] 8 8 :=
  phases_of_diag (by funext x y; revert x y; decide +kernel) diagE08 (by decide +kernel)

theorem phasesE18 : PhasesConclusion [1, 1, 2, 2, 0, 0] 8 8 :=
  phases_of_diag (by funext x y; revert x y; decide +kernel) diagE18 (by decide +kernel)

theorem phasesE28 : PhasesConclusion [2, 1, 2, 2, 0, 0] 8 8 :=
  phases_of_diag (by funext x y; revert x y; decide +kernel) diagE28 (by decide +kernel)

theorem phasesE38 : PhasesConclusion [3, 1, 2, 2, 0, 0] 8 8 :=
  phases_of_diag (by funext x y; revert x y; decide +kernel) diagE38 (by decide +kernel)

/-- **The phases over the twelve cores.** -/
theorem phases_twelve (b : List (ZMod 4)) (m : ℕ) (hb : (b, m) ∈ twelveCores) (n : ℕ) [NeZero n]
    (hn : n ≤ 8) (hmn : m ∣ n) : PhasesConclusion b m n := by
  have hn0 : 0 < n := NeZero.pos n
  simp only [twelveCores, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · interval_cases n
    · exact phasesJ1
    · exact phasesJ2
    · exact phasesJ3
    · exact phasesJ4
    · exact phasesJ5
    · exact phasesJ6
    · exact phasesJ7
    · exact phasesJ8
  · interval_cases n
    · exact absurd hmn (by decide)
    · exact phasesH22
    · exact absurd hmn (by decide)
    · exact phasesH24
    · exact absurd hmn (by decide)
    · exact phasesH26
    · exact absurd hmn (by decide)
    · exact phasesH28
  · interval_cases n
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact phasesHyp4
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact phasesHyp8
  · interval_cases n
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact phasesI24
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact phasesI28
  · interval_cases n
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact phasesZ44
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact phasesZ48
  · interval_cases n
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact phasesZ4bar4
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact phasesZ4bar8
  · interval_cases n
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact phasesR8
  · interval_cases n
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact phasesZ8
  · interval_cases n
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact phasesE08
  · interval_cases n
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact phasesE18
  · interval_cases n
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact phasesE28
  · interval_cases n
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact phasesE38

end SymPlGH.Paper.OrderEightFamily
