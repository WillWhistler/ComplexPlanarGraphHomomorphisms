module

public import SymPlGH.Hardness.Ordinary.Chart.Assemble
public import SymPlGH.Hardness.Ordinary.Chart.CommonActive
public import SymPlGH.Hardness.Ordinary.ClassAdjoinableReal
public import SymPlGH.Hardness.Ordinary.Channel.FactorModel
public import SymPlGH.Hardness.Ordinary.ScalarLines
public import SymPlGH.Structure.Rectangular.JointInsertion
public import SymPlGH.Structure.Rectangular.BinaryColumnSums
public import SymPlGH.Structure.Rectangular.QuotientInvertible
public import SymPlGH.Structure.Cross.OrdinaryTranslation

/-!
# Theorem 35.1 from the factor form, the top channel level and the separation

See Theorem 35.1. The inputs of
`separatedChartTheorem_of` other than the factor form (Lemma 35.3), the top
channel level of the failed-channel argument (Theorem 33.4) and the separation of
the middle blocks (Lemma 35.8) are proved theorems: the common active matrix
(Lemma 34.6) from the planar nonnegative theorem for actual class binaries,
commuting triangle slices from the top channel level, and binary torsion
from the scalar insertion, Lemma 19.3, Theorem 19.7 and the grid structure.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Channel
open scoped BigOperators Matrix

/-- The planar nonnegative theorem for actual class binaries
(`nonnegativeClass_of_classActual`). -/
theorem class_actual_nonneg_theorem : ClassActualNonnegTheorem :=
  fun _ _ nh _ hY hnn hsym => nonnegativeClass_of_classActual nh hY hnn hsym

/-- The planar nonnegative theorem in the positive semidefinite form used for
the common active matrix. -/
theorem actual_nonnegative_class_theorem : ActualNonnegativeClassTheorem :=
  fun _ _ _ nh _ hX hnn psd =>
    nonnegativeClass_of_classActual nh hX hnn fun a b => (psd_symm psd a b).symm

/-- **(Lemma 34.6)**: the common active matrix. -/
theorem commonActiveTheorem : CommonActiveTheorem :=
  fun _ _ hdiag nh _ hN F => commonActiveMatrix_of actual_nonnegative_class_theorem hdiag nh hN F

/-- **(Theorem 35.1)** (`SeparatedChartTheorem`) from the factor form, the
top channel level (Theorem 33.4) and the separation of the middle blocks
Lemma 35.8. -/
theorem separatedChartTheorem_of_three (hFF : FactorFormTheorem)
    (hTop : ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P) (_ : ∀ a, L.core a a = 1),
      ¬ IsTuringHard P → ∃ Top : ChannelLevel (Fin L.order), Top.H = L.core ∧
        ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (F : Factor Top α), F.UniversalAt)
    (hsep : ∀ {q : ℕ} {P : Presentation q} {L : OrdLift P}
      {X : Matrix (Fin L.order) (Fin L.order) ℝ} (D : DiagonalHiddenLaw P L X),
        (∀ a, L.core a a = 1) → IsExtremalPump P L X → BinaryTorsion P → ColumnSeparation D) :
    SeparatedChartTheorem :=
  separatedChartTheorem_of hFF commonActiveTheorem
    (fun P L hdiag nh c d => by
      obtain ⟨Top, hT, univ⟩ := hTop P L hdiag nh
      exact triangleSlices_commute_of_top L hdiag Top hT univ c d)
    class_actual_nonneg_theorem
    (fun P L hdiag _ nh X hX D => hsep D hdiag hX
      (binaryTorsion_of L SymPlGH.Structure.Rectangular.scalarInsertion
        SymPlGH.Structure.Rectangular.p96Binary p97 gridStructure nh))

end SymPlGH.Hardness.Ordinary.Chart
