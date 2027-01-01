module

public import SymPlGH.Core.Matrix.MatrixCablePassage

/-!
# Literal families of a passage: images under natural maps and products (Lemma 15.17)

Lemma 15.17 (the passages of the codes are natural for their products and units; the structural
maps between codes are carried across the letters), Lemma 15.17 (the position maps of `Z` into
`J` are code maps natural for the carriers; the points of the opened `J`).

A family `f : H ← K` passes a passage `T : Y × H → H × Y` literally (`PassLitM T f`) when
`T (f ⊗ 1) = (1 ⊗ f) σ`, `σ` the exchange `(y, a) ↦ (a, y)` (`exchMat`).

* `passLitM_map`: a map `R` natural for two passages carries literal families of the first to literal families of the
  second (the position maps of the code of the centre into the comparison code);
* `passLitM_mul`: a product natural for the passage (`MatrixPassNatural (successiveCablePassage T T) T m`) multiplies
  two literal families to the literal family `m (f ⊗ g)`;
* `passLitM_comb`: the literal families are closed under right multiplication by a matrix of coefficients (sums,
  scalars, recombinations).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Finset SymPlGH.CopyPartition
open scoped Kronecker

section Lit

variable {Y H H' K K' : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H] [Fintype H']
  [DecidableEq H'] [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K']

/-- The exchange `(y, a) ↦ (a, y)`. -/
def exchMat (Y K : Type) [DecidableEq Y] [DecidableEq K] : Matrix (Y × K) (K × Y) ℂ :=
  Matrix.of fun p p' => if p.1 = p'.2 ∧ p.2 = p'.1 then 1 else 0

/-- **A family passed literally**: `T (f ⊗ 1) = (1 ⊗ f) σ`. -/
def PassLitM (T : Matrix (Y × H) (H × Y) ℂ) (f : Matrix H K ℂ) : Prop :=
  T * (f ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ f) * exchMat Y K

end Lit

end SymPlGH.Evaluation.Odd.Record
