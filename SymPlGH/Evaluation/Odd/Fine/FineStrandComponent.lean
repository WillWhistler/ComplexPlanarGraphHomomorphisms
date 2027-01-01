module

public import SymPlGH.Evaluation.Odd.Fine.FineReaderEnds
public import SymPlGH.Evaluation.Odd.Fine.ComponentFusion
public import SymPlGH.Evaluation.Odd.Fine.BalRead

/-!
# The opened fine strand at a component as a strand component (Lemma 15.16)

Lemma 15.16. At a passing component of the fine reference the
opened fine strand is a special dagger Frobenius algebra of the balanced word category
(`FineCodeData.fineAlgebra`, an instance of `readerAlgebra`), its opened readers at the slots are self-adjoint orthogonal
projections with sum `I` (`readerEnd_adjoint`, `readerEnd_mul`, `readerEnd_sum`) and satisfy the
exposed row `F(μ)(Π_a ⊗ I)F(μ)^* = I / s` (`readerEnd_exposed`), with `s` the number of atoms. The
closed arrows are read by the normalized trace of the corner (`balPositiveRead`). The other
identities of Lemma 15.16 at the component (the closure, the vacuum row, the unit in the vacuum
reader, and the finite rays of the cup table, of the Gram table and of the count of
commuting positions) are the hypotheses of `FineCodeData.strandComponent`, which assembles the
`StrandComponent` of the strand as an instance of `readerStrandComponent`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure
open SymPlGH.TwoSorted

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))
  (hk : 0 < (cornerRefFrobenius hV).k) (p : Bool)

/-- The balanced word category of the opened fine strands at the component. -/
abbrev fineDagger := BalObj.monoidalDagger (openedLetters (d.strandLetters R hV hp pass))

/-- The normalized trace of the closed arrows at the component. -/
abbrev fineRead : PositiveRead (d.fineDagger R hV hp pass) :=
  balPositiveRead (openedLetters (d.strandLetters R hV hp pass)) hk

/-- The opened fine strand at the component. -/
abbrev fineAlgebra : FrobeniusAlgebra (d.fineDagger R hV hp pass) :=
  readerAlgebra R d.strandCarrier hV hp d.strandCarrier_magic d.strandCarrier_rowUnit pass p

/-- The opened readers of the strand at its slots. -/
abbrev fineProj (i : Fin (d.codeFamily.slotCount sort p)) :
    (d.fineAlgebra R hV hp pass p).obj ⟶ (d.fineAlgebra R hV hp pass p).obj :=
  d.readerEnd R hV hp pass p i

/-- The fine strand has at least one block. -/
theorem atoms_pos : 0 < (d.D p).blockCount :=
  Fin.pos (d.root p)

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
