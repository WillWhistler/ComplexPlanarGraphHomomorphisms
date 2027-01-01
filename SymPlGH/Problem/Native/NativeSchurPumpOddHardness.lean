module

public import SymPlGH.Problem.Paid.PaidReturnSeries
public import SymPlGH.Problem.Paid.PaidOppositeDiamond
public import SymPlGH.Problem.Paid.PaidNeutralPumpOddHardness
public import SymPlGH.Problem.Flat.FlatReturnBlockSize
public import SymPlGH.Problem.NonnegativeConstantDiagonalForm
public import SymPlGH.Problem.RealNonnegativePublicDichotomy
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import SymPlGH.Problem.OppositeDiamond
public import Mathlib.Analysis.Matrix.Order
public import SymPlGH.Problem.TwoSorted.TwoSortedPhysicalBoundary
public import SymPlGH.Problem.HadamardBlowupRows
public import SymPlGH.Problem.Source.SourceDomainAliasBatch
public import SymPlGH.Problem.Native.NativeOddPeriod
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Native Schur pump hardness on an odd square block

A neutral return can have zero rows. Its positive support has one
row sum in a nonhard host. A suitable series power inserted into an
opposite-shore diamond then gives a paid pump with positive diagonal
everywhere. The odd-order parity obstruction applies to that label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom PlanarHom.PrescribedDomains PlanarHom.Complexity.MixedCode
open PlanarHom.HomogeneousSourceOrientation
open scoped BigOperators Classical Matrix

variable {q c d : ℕ} {F : ExactFieldPresentation}

private def oppositeTag (tag : Fin 2) : Fin 2 :=
  if tag = 0 then 1 else 0

namespace TwinPhaseCompletionData

local notation "Dom" => crossDomains q q

private def squareColour (q : ℕ) (tag : Fin 2) (i : Fin q) : Fin (q + q) :=
  finSumFinEquiv (if tag = 0 then Sum.inl i else Sum.inr i)

private def squareShoreColours (q : ℕ) (tag : Fin 2) : Fin q ≃ crossDomains q q tag :=
  Equiv.ofBijective (fun i => ⟨squareColour q tag i, by
    apply (nativeColourTag_eq_iff _ _).mp
    fin_cases tag
    · exact nativeColourTag_finSumFinEquiv (.inl i : Fin q ⊕ Fin q)
    · exact nativeColourTag_finSumFinEquiv (.inr i : Fin q ⊕ Fin q)⟩) (by
      constructor
      · intro a b same
        have h := finSumFinEquiv.injective (congrArg Subtype.val same)
        fin_cases tag <;> simpa [squareColour] using h
      · intro x
        obtain ⟨a, read⟩ := finSumFinEquiv.surjective x.val
        have placed := (nativeColourTag_eq_iff _ _).mpr x.property
        rw [← read, nativeColourTag_finSumFinEquiv] at placed
        fin_cases tag
        · rcases a with a | a
          · exact ⟨a, Subtype.ext read⟩
          · exact False.elim ((by decide : (1 : Fin 2) ≠ 0) placed)
        · rcases a with a | a
          · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) placed)
          · exact ⟨a, Subtype.ext read⟩)

variable (D : TwinPhaseCompletionData F q q c d)

private def chart (tag : Fin 2) : Matrix (Fin q) (Fin q) F.K :=
  fun a j => D.nativeTable (squareShoreColours q tag a).val
    (squareShoreColours q (oppositeTag tag) j).val

private theorem chart_one (a j : Fin q) : D.chart 1 a j = D.originalPresentation.block j a := by
  change symmetricBlock D.originalPresentation.block (Fin.natAdd q a) (Fin.castAdd q j) = _
  exact symmetricBlock_right_left _ _ _

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
