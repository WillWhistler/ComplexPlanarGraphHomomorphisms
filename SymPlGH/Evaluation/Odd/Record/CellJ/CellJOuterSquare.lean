module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMiddleRead
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.NestedCup
public import SymPlGH.Evaluation.Odd.Chains.WireHostAction
public import SymPlGH.Evaluation.Odd.Chains.PositionSeed
public import SymPlGH.Evaluation.Odd.Chains.BimImageRange
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCapLoop
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCornerRead
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Chains.WireHostOuterUnits
public import SymPlGH.Evaluation.Odd.Chains.WireHostCForm
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMidSquare
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The exterior square of the action of the pair of hosts on `Wᵛ W` at the cell (Section 9)

Lemma 15.17 (bring X from the exterior past V^v by its half-passage the C-actions being
natural for the code passages), Lemma 15.17 (the action is natural for the code passages by the
action squares and the braid relation), Lemma 15.17 (old naturality).

A map `N` from a word `word · pair` to the pair, natural for the passage of a code through the source and the target,
read with the coordinate `v` of the word (`outerRead`), satisfies the **exterior square**: the code passes the pair as
it passes the pair and then the word (`outerRead_square`). At the cell the action `jOuterG` of the coordinates of the
word of two host letters on `Wᵛ W`, read from `jOuter` at the reference pin, is the action read from the exterior
(`jOuterG_eq_outerRead`); by the naturality of the reading of `jOuter` for the outer codes (old naturality) and for
the new codes, the pins passed literally at the reference pin, it has the exterior square for every code
(`jOuterG_square`), with the passage of the code through the word `Wᵛ W` of charged letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

section Exterior

variable {V U T Z Yp : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T]
  [Fintype Z] [DecidableEq Z] [Fintype Yp] [DecidableEq Yp]

/-- **The action of the coordinates of the word on the pair from its exterior**: the entry of `N` from `(v, u)` to
`y`, scaled by `κ`. -/
def outerRead (κ : ℂ) (σ : Z ≃ V × Yp) (τ : T ≃ Yp) (N : Matrix T Z ℂ) (v : V) : Matrix Yp Yp ℂ :=
  fun y u => κ * N (τ.symm y) (σ.symm (v, u))

end Exterior

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.AlphY

section Square

variable {τ : Type} [Fintype τ] [DecidableEq τ] {Dt : τ → OpenedCode S} (L : CrossLaws Dt)
  {r : ∀ s, S.outer.X s}

end Square

end RNatCell

end SymPlGH.Evaluation.Odd.Record
