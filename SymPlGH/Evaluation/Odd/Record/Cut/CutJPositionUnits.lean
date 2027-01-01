module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutJBlockGrades
public import SymPlGH.Evaluation.Odd.Fine.HostVacuumGrade
public import SymPlGH.Evaluation.Odd.Record.Cut.CutLoopCentre
public import SymPlGH.Evaluation.Odd.Structure.LiteralCentre
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import SymPlGH.Evaluation.Odd.Structure.BlockUnits
public import SymPlGH.Evaluation.Odd.Structure.PairBlockCuts
public import SymPlGH.Evaluation.Odd.Structure.StateTwoSidedCuts
/-!
# The block units of the opened vacuum as positions of the comparison code (Lemma 15.17)

Lemma 15.17 (both ends of the first letter carry one position `i` of `Z` and both ends of the
second one position `j`; the `Z` controls are kept by the crossings, by naturality for the actions of `B` and the code
passage acting literally on copies; the product is zero between different pairs `(i, j)`; the block
units of the vacuum, orthogonal idempotents summing to the unit; the crossed centralizer, `λ = κ`; the block units
need not be central in the host).

At a cut with crossings and a vacuum `W` on the range of its vacuum projection (the opening at a matching cut), for
complete block units `p_i` of the vacuum (`W.V.BlockUnits`):

* `posState i := k p_i`: **orthogonal idempotents for the host product summing to the unit of the host**
  (`posState_idem`, `posState_orth`, `posState_sum`), of grade zero (`posState_grade`) and fixed by the loop
  projection `Λ` (`posState_lam`); the left cuts `L_i` sum to the identity and commute with `Λ` and with the grades;
* `posPair (i, j) := L_i ⊗ L_j`: **the positions of the pair of host letters**, commuting with the range `J′`
  (`posPair_jUncutRange`);
* given that the passage of the host through the host passes the states literally on both legs (`hlitL`, `hlitR`;
  "the code passage acting literally on copies"): on the range of `Λ` the left and the right cuts agree
  (`lambda_posCut_eq`, from the crossed centrality `λ = κ`), the passage of a pair through the third letter carries the
  two-sided cuts, and **the product of the comparison code is zero between different position pairs and keeps a
  position pair** (`posPair_mul_zero`, `posPair_mul_keep`);
* `jRangeFrob_posBlockGrades`: **the position blocks and grades of the opened comparison code at the block units**
  (`jRangeFrob_blockGrades` at `posPair`).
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

attribute [local instance] StrandComponent.positionGroup

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)
  {ι : Type} [Fintype ι] [DecidableEq ι] (U : W.V.BlockUnits ι (𝟙 (𝟙_ C)))

/-- **The block unit `p_i` as a state of the host**, scaled by the scale `k` of the product of the vacuum. -/
def posState (i : ι) : 𝟙_ C ⟶ K.hostObj := (W.k : ℂ) • (U.p i ≫ W.V.e)

/-- The left cut of a host letter by the block unit `p_i`. -/
abbrev posCut (i : ι) : K.hostObj ⟶ K.hostObj := stateLMul K.hostMul (W.posState U i)

/-- **The positions of the pair of host letters**: the left cuts by `p_i` on the first letter and by `p_j` on the
second. -/
def posPair (x : ι × ι) : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj := W.posCut U x.1 ⊗ₘ W.posCut U x.2

variable {U}

variable (hU : U.Complete)
include hU

omit hU

/-! ### The literal passage of the block units -/

/-! ### The product of the comparison code between positions -/

variable (hP : Cr.PairsPass) (n : ℕ) (hn : 0 < n) (hgram : D.adjoint W.jMul ≫ W.jMul = (n : ℂ) • W.jUncutRange)
  (hfrob : ((K.hostObj ⊗ K.hostObj) ◁ D.adjoint W.jMul) ≫
    (α_ (K.hostObj ⊗ K.hostObj) (K.hostObj ⊗ K.hostObj) (K.hostObj ⊗ K.hostObj)).inv ≫
      (W.jMul ▷ (K.hostObj ⊗ K.hostObj)) = W.jMul ≫ D.adjoint W.jMul)
  (hlitL : ∀ i, (λ_ K.hostObj).inv ≫ (W.posState U i ▷ K.hostObj) ≫ Cr.hostCable =
    (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ W.posState U i))
  (hlitR : ∀ i, (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ W.posState U i) ≫ Cr.hostCable =
    (λ_ K.hostObj).inv ≫ (W.posState U i ▷ K.hostObj))

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
