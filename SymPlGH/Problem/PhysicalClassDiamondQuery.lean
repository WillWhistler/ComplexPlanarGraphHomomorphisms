module

public import SymPlGH.Problem.ClassDiamondValue
public import SymPlGH.Problem.ClassDiamondAgreement
public import SymPlGH.Problem.NonnegativeConstantDiagonalForm
/-!
# A paid class diamond with a powered-column chord

The powered-column square is the inserted chord of the existing
opposite-shore diamond. Its two private centres have unit weight.
All vertices meet the original residue law with empty mark words,
and the planar substitution remains in the original exact field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ShoreTyped

open PlanarHom.Complexity (numberFieldEncoding)
open SymPlGH.Reduction.Exact
open scoped Classical Matrix

private abbrev fieldBits {q r : ℕ} (P : Presentation r q) :=
  (numberFieldEncoding P.field.planarHomBasis).toFinEncoding

end SymPlGH.TwoSorted.ShoreTyped
