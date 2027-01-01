module

public import SymPlGH.Hardness.Sorted.PumpOneIdem
public import SymPlGH.Hardness.Sorted.PumpNative
public import SymPlGH.Hardness.Sorted.PumpCubeForm
public import SymPlGH.Hardness.Sorted.PumpStationaryCube
public import SymPlGH.Problem.Paid.PaidReturnScale
public import SymPlGH.Problem.Paid.PaidQuotientWidthMoments
public import SymPlGH.Problem.Paid.PaidNeutralQuotientParity
public import SymPlGH.Problem.Paid.PaidDiamondStationaryQuery
public import SymPlGH.Problem.Paid.PaidSupportedReturnClassification
public import SymPlGH.Structure.Sheet.Extension

/-!
# The fixed pump of the actual pump is a weighted cube

Section 28 and the cube form of the fixed pump, with Lemma 19.1, for
the actual pump `t` of a nonhard sorted sheet (an exact table at two row
marks of degree `h` whose image is a multiple of a real pump `N`).

* The class-level reading of `t` is `c₀ Y` with `Y` a normalized pump
  (Section 28: `Y` is normalized by its positive diagonal on nonzero rows,
  constant by Theorem 26.1): the diagonal and the row sums are constant
  where positive by the paid uniform readouts of Theorem 26.1
  (`paidNeutralClassReturn_positive_readouts_constant`) applied to the
  native interaction of the gadget of `t`.
* Some `l ≥ 1` makes `R = Π(Y^{∘l})` a pump with constant diagonal and
  row sums (`Channel.exists_fixedPump`).
* `R` is paid: the parallel power `Y^{∘l}` is paid with its native
  roster (`hadamardPowerPayment`), and the limit of its double-diamond
  iterates, which is `Π(Y^{∘l})` (`limit_eq_piMat`), is paid by the
  stationary chord (`exists_jointPaidDiamondStationaryQuery_withLimit`).
  This is the availability of `R` "as an ordinary edge by neutral
  substitution"; the nonnegative theorem then classifies `R`
  (`nonnegativeClass_of_paidClassReturn`).
* The weighted cube: `R = δ (I_k ⊗ ⊗ W(ρ_t) ⊗ J_a)`, `0 < ρ_t < 1`, `e ≥ 1`, with
  the ratio cube of Section 28 for the core `H` of the dephased data
  (`exists_ratioCube_of_nonnegativeClass`). The parameters `ρ_t` are
  algebraic: they are quotients of entries of `R`, which lie in the exact
  field.

`exists_fixedCube_of_actualPump` is the combined statement.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.PumpOne

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData Channel
open PlanarHom PlanarHom.PrescribedDomains PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open scoped BigOperators Classical Matrix

variable {l r : ℕ}

/-- The quotient class of a row colour is its lift class. -/
theorem quotientClass_castAdd {F : ExactFieldPresentation} {q : ℕ}
    (D : TwinPhaseCompletionData F l r q q) (i : Fin l) :
    D.quotientClass (Fin.castAdd r i) = D.leftClass i := by
  rw [← finSumFinEquiv_apply_left]
  simp [TwinPhaseCompletionData.quotientClass, phasedBlockClass]

/-- The last matrix of a family with one matrix appended is that matrix. -/
theorem appendOne_last_apply {F : ExactFieldPresentation} {α : Type} {n : ℕ}
    (T : Fin n → Matrix α α F.K) (M : Matrix α α F.K)
    (i j : α) : appendOne T M (Fin.last n) i j = M i j := by
  rw [appendOne_aux]

end SymPlGH.Hardness.Sorted.PumpOne
