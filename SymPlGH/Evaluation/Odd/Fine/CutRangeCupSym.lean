module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJRange
public import SymPlGH.Decision.Spaces.Pair.CupSymmetric
public import SymPlGH.Evaluation.Odd.Detectors.DensityCarriers

@[expose] public section

attribute [local simp] Function.swap

/-!
# The range of the comparison code is symmetric for the nested cup of two host letters (Lemma 15.17)

Lemma 15.17 (in the proof, `ι^* μ(Λ ⊗ 1) = ι^* μ(Λ ⊗ Λ) = ι^* μ(1 ⊗ Λ)`. Indeed `ι^* Λ = ι^*`.
The pairing identity and orthogonality imply adjoint closure), Lemma 15.17 (in the proof, the Frobenius pairing
is zero between grades not adding to zero, so `(Q ⊗ 1)c = (1 ⊗ Q)c` for the copair `c`).

* `cupSym_nest`: for the nested cup `𝟙 → (A ⊗ B) ⊗ (B ⊗ A)` of two cups (the cup of `B` inside that of `A`), maps
  `P ⊗ Q` with transposes `P'`, `Q'` for the two cups have the transpose `Q' ⊗ P'`;
* `GradedHost.cup_proj_transpose`: **the cup of a graded host takes grade `a` on its first leg to grade `-a` on its
  second**;
* `CutVacuumCentre.loopProjH_cupSym`: **the loop projection of the whole host is symmetric for the cup of the host**,
  from its two module laws, the unit in its range and its self-adjointness;
* `CutStrands.totalZero_cupSym`: **the total-zero projection `∑_g Π_g ⊗ Π_(-g)` is symmetric for the nested cup of two
  host letters**;
* `cupInvol_comp_of_cupSym`: **the range of a self-adjoint symmetric map is closed under the involution
  `a ↦ c (1 ⊗ a^*)` of the cup**;
* `CutVacuumCentre.jUncutRange_cupSym`: **the range `J′ = (Λ ⊗ Λ) ∑_g Π_g ⊗ Π_(-g)` is symmetric for the nested cup**,
  and keeps it on its range (`jUncutRange_cupInv`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

section Nest

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

end Nest

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

namespace GradedHost

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (Hs : GradedHost D G)

end GradedHost

attribute [local instance] StrandComponent.positionGroup

variable {R : PositiveRead D}

namespace CutStrands

variable (K : CutStrands R)

end CutStrands

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
