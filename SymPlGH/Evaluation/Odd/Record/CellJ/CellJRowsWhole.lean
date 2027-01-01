module

public import SymPlGH.Evaluation.Odd.Record.HeadCutRowSupport
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodePairRelations
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeftDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagOfWhole
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSubCodeCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartLamLegPremises

/-!
# The relative unit of the copied pair on the comparison codes of the whole bundle

See Lemma 15.17.

For an isometry `E` of a code into coordinates `(t, v)` and a matrix `P` of the code with `E P = Π_o E` (`Π_o` the
cut to the rows at the pin `o`), `P` is the compression `Eᴴ Π_o E`, so it is self-adjoint
(`relCut_conjTranspose`) and idempotent (`relCut_idem`), and its rows read the code at `o`
(`relCut_star_sum`). The compression `E P Eᴴ` read at the pin `o` is a projection on the word coordinates at `o`
(`relPinRange_idem`) keeping the rows of `E` at `o` (`relPinRange_mul_emb`).

The coefficient of a matrix `D X` along `D`, `tr(Dᴴ D X) / tr(Dᴴ D)` (`rowCoeff`), is the scalar `c` of any
row form `D X = c D` (`rowCoeff_spec`), and `0` when `D = 0`.

At the cell, on the comparison codes of the whole bundle (`CellDiagData.ofWhole`), the left multiplication by the
relative unit of the copied point pair (`wholeRelUnit`) satisfies `E P = Π_(t₀) E` (`whole_relUnit_rows`), so the
middle actions of the scaled legs of the chart of the host letters are supported on it
(`whole_middle_rowSupport`, from `cellLegs_middle_rowSupport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {X : Type} [Fintype X] [DecidableEq X]

variable {T V H : Type} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]

variable (E : Matrix (T × V) H ℂ) (hE : Eᴴ * E = 1) (Pm : Matrix H H ℂ) (o : T)
  (hEP : ∀ w k, (E * Pm) w k = if w.1 = o then E w k else 0)

end Generic

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {Y : RNatCell S C finite}

set_option quotPrecheck false
set_option hygiene false in
local notation "DtW" => (cellCodes Y (Y.sortsLeftD hper sc (fun j => (sc (.comp j)).K.code.P.rank)
  (fun j => CellDiagData.ofWhole (sc (.comp j)).Hd)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
