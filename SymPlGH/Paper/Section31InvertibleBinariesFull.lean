module

public import SymPlGH.Paper.Section31TorsionTest

/-!
# Corollary 31.5 in full (invertible binaries; a pump is singular)

From Section 31 on, a pump is any even gadget value that is real, has nonnegative entries, is
positive semidefinite and has two distinct positive eigenvalues (`ClassActualPump`); the gadget
need not be connected and its terminals need only have even degrees. Corollary 31.5 says that the
invertible odd gadget values lie on finitely many lines, the invertible even gadget values lie on
finitely many lines, and no pump is invertible.

* `invertibleBinaries_full`: Corollary 31.5, with the pumps of Section 26 and with the pumps of
  Section 31.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section31

open SymPlGH SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Hardness.Ordinary
  PlanarCounting.Statement SymPlGH.GHStatement SymPlGH SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q}

/-- **Corollary 31.5**, every clause: if the problem is not `#P`-hard, the invertible odd gadget
values lie on finitely many lines, the invertible even gadget values lie on finitely many lines,
no pump of Section 26 is invertible, and no pump in the sense of Section 31 (an even gadget value
that is real, nonnegative, positive semidefinite, with two distinct positive eigenvalues) is
invertible. -/
theorem invertibleBinaries_full {L : OrdLift P} (hdiag : ∀ a, L.core a a = 1)
    (nh : ¬ IsTuringHard P) :
    (∃ F : Finset (Matrix (Fin L.order) (Fin L.order) P.field.K),
      ∀ Y ∈ oddMonoid P L, IsUnit Y → ∃ G ∈ F, Y ∈ scalarLine G) ∧
    (∃ F : Finset (Matrix (Fin L.order) (Fin L.order) P.field.K),
      ∀ X ∈ evenMonoid P L, IsUnit X → ∃ G ∈ F, X ∈ scalarLine G) ∧
    (∀ t ∈ ordinaryExactTables (edge P) L.period, ∀ (N : Matrix (Fin q) (Fin q) ℝ) (c : ℂ),
      c ≠ 0 → IsPump N → t.map P.field.complexEmbedding = c • N.map Complex.ofRealHom →
        ¬ IsUnit (res P L t)) ∧
    (∀ X : Matrix (Fin L.order) (Fin L.order) ℝ, ClassActualPump P L X → ¬ IsUnit X) := by
  obtain ⟨h1, h2, h3⟩ := invertibleBinaries_core hdiag nh
  exact ⟨h1, h2, h3, fun _ hX => pump_not_isUnit hdiag nh hX⟩

/-- **Corollary 31.5 (invertible binaries; a pump is singular).** The printed statement: `invertibleBinaries_full`. -/
alias invertibleBinaries := invertibleBinaries_full

end SymPlGH.Paper.Section31
