module

public import SymPlGH.Hardness.Ordinary.ScalarLines
public import SymPlGH.Hardness.Ordinary.ClassFormLifted
public import SymPlGH.Hardness.Ordinary.Chart.ClassSingular

/-!
# The torsion test and the invertible binaries (Lemma 31.4 and Corollary 31.5)

Lemma 31.4 and the first assertions of Corollary 31.5 of the paper, with the hypothesis that the
problem is not `#P`-hard alone: the scalar insertion, the binary column sums, the invertible
quotient and the grid structure are theorems (`Structure.Rectangular.scalarInsertion`,
`Structure.Rectangular.p96Binary`, `p97`, `Assembly.gridStructure`).

* `torsionTest`: Lemma 31.4, every gadget value with two terminals and no zero entry is torsion.
* `binaryTorsion`: the same, as `BinaryTorsion`.
* `invertibleBinaries`: Corollary 31.5, the invertible odd and even gadget values lie on finitely
  many lines, and no pump is invertible.
* `pump_not_isUnit`: Corollary 31.5, no pump on indices is invertible.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section31

open SymPlGH SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Hardness.Ordinary
  PlanarCounting.Statement SymPlGH.GHStatement SymPlGH SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q}

/-- **Lemma 31.4** (torsion test): if the problem is not `#P`-hard, the value of every gadget with
two terminals that has no zero entry is torsion. -/
theorem torsionTest (L : OrdLift P) (nh : ¬ IsTuringHard P) (t : (Fin 2 → Fin q) → P.field.K)
    (ht : t ∈ ordinaryMarkedTensors (Matrix.of P.interaction.table) 2) (zf : ∀ x, t x ≠ 0) :
    HasTorsionRatios t :=
  scalar_binary_torsion Structure.Rectangular.scalarInsertion Structure.Rectangular.p96Binary p97
    (gridTheorem_of_gridStructure gridStructure) P L nh t ht zf

/-- **Lemma 31.4** as `BinaryTorsion`. -/
theorem binaryTorsion (L : OrdLift P) (nh : ¬ IsTuringHard P) : BinaryTorsion P :=
  binaryTorsion_of L Structure.Rectangular.scalarInsertion Structure.Rectangular.p96Binary p97
    gridStructure nh

/-- **Corollary 31.5**, first assertions: if the problem is not `#P`-hard, the invertible odd
gadget values lie on finitely many lines, the invertible even gadget values lie on finitely many
lines, and no pump is invertible. -/
theorem invertibleBinaries_core {L : OrdLift P} (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P) :
    (∃ F : Finset (Matrix (Fin L.order) (Fin L.order) P.field.K),
      ∀ Y ∈ oddMonoid P L, IsUnit Y → ∃ G ∈ F, Y ∈ scalarLine G) ∧
    (∃ F : Finset (Matrix (Fin L.order) (Fin L.order) P.field.K),
      ∀ X ∈ evenMonoid P L, IsUnit X → ∃ G ∈ F, X ∈ scalarLine G) ∧
    (∀ t ∈ ordinaryExactTables (edge P) L.period, ∀ (N : Matrix (Fin q) (Fin q) ℝ) (c : ℂ),
      c ≠ 0 → IsPump N → t.map P.field.complexEmbedding = c • N.map Complex.ofRealHom →
        ¬ IsUnit (res P L t)) :=
  ordinary_item_two hdiag (binaryTorsion L nh)

/-- **Corollary 31.5**: no pump on indices is invertible. -/
theorem pump_not_isUnit {L : OrdLift P} (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : ClassActualPump P L X) : ¬ IsUnit X :=
  classActualPump_not_isUnit hdiag nh hX

end SymPlGH.Paper.Section31
