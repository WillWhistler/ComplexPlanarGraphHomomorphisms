module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJRange
public import SymPlGH.Evaluation.Odd.Structure.BlockUnits

/-!
# The end cuts by `Z` and the range of the comparison code (Lemma 15.17)

Lemma 15.17 (both ends of the first letter carry one position `i` of `Z` and both ends of the
second one position `j`, with no relation between `i` and `j`; the ordinary end cuts select the diagonal part, since
multiplication on either side by a block unit preserves loops; the block units `p_i` of the vacuum; without this
condition the full loop projection can retain off-diagonal terms).

At a cut with crossings and a vacuum on the range of its vacuum projection, for a family of states `p_i` of the host
(the block units of the vacuum, Lemma 15.17; the laws of the cuts use that they are orthogonal idempotents, central in
the vacuum, with self-adjoint left multiplications, summing to the unit):

* `CutVacuumCentre.endCut`: **the end cut of one host letter**, `x ↦ ∑_i p_i x p_i` in the host product, with the
  scale `k` of the product of the vacuum on each side (`ν`-normalised block units);
* `CutVacuumCentre.jCutRange`: **the range `J` of the comparison code**, the end cuts on both letters after the range
  `J′` before the end cuts (`jUncutRange`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)
  {ι : Type} [Fintype ι]

/-- **The end cut of one host letter by a family of states** (Lemma 15.17): `x ↦ ∑_i p_i x p_i`, the left and the
right multiplication by each state in the host product, scaled by the scale `k` of the product of the vacuum. -/
def endCut (p : ι → (𝟙_ C ⟶ K.hostObj)) : K.hostObj ⟶ K.hostObj :=
  ∑ i, ((W.k : ℂ) • stateLMul K.hostMul (p i)) ≫ ((W.k : ℂ) • stateRMul K.hostMul (p i))

/-- **The range of the comparison code** (Lemma 15.17): the end cuts by the family on both host letters after the
range before the end cuts. -/
def jCutRange (p : ι → (𝟙_ C ⟶ K.hostObj)) : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  (W.endCut p ⊗ₘ W.endCut p) ≫ W.jUncutRange

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
