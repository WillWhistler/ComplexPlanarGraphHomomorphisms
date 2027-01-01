module

public import SymPlGH.Paper.OddWeightUnitInjectiveFull
public import SymPlGH.Evaluation.Odd.Record.OddRNatDatum

/-!
# The lifted unit of a fine wire is injective on the whole numbering algebra, at the datum of the odd branch

At the datum of the odd branch at a sheet (`OddRNatDatum`), the supply of the sorted odd branch (`pairOddSupplyAt`,
called by `rnatOddSupplyAt`) takes the corner `V = 1` (`OddRNatDatum.cornerV`), the whole reference of the joint
opening, the numbering algebra `N`. There the last clause of (Z5) of Section 44.4 holds as printed, with no hypothesis
on the corner: for the lifted unit `u_P` of the lift of the single wire of every shore, `η ↦ η · u_P(1)` is injective
for every `η` of `N` (`oddRNatDatum_shore_unit_injective_numbering`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Paper.OddWeight

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Branch (PrimaryData)

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {P : PrimaryData F B}

/-- **The last clause of (Z5) on the whole numbering algebra, at the datum of the odd branch**: at the corner `V = 1`
of the supply, for the lifted unit `u_P` of the lift of the single wire of every shore, the map `η ↦ η · u_P(1)` is
injective on the whole reference of the joint opening. -/
theorem oddRNatDatum_shore_unit_injective_numbering (X : OddRNatDatum P)
    (c₀ : Fin (X.M.pairFam X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_dr X.pass_al X.pass_ar X.pass_l1 X.pass_lv X.pass_r1
        X.pass_rv).hL ×
      Fin (X.M.pairFam X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_dr X.pass_al X.pass_ar X.pass_l1 X.pass_lv X.pass_r1
        X.pass_rv).hR)
    (k : Fin (X.M.pairFam X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_dr X.pass_al X.pass_ar X.pass_l1 X.pass_lv X.pass_r1
        X.pass_rv).hR ⊕
      Fin (X.M.pairFam X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_dr X.pass_al X.pass_ar X.pass_l1 X.pass_lv X.pass_r1
        X.pass_rv).hL) :
    Function.Injective (numberingVec X.cornerV
      (famSides X.M X.xfer X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_ar X.pass_l1 X.pass_lv X.pass_al X.pass_r1 X.pass_rv
        X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots X.hw c₀ k).probe.unit.hom) :=
  shore_unit_injective_numbering X.M X.xfer X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_ar X.pass_l1 X.pass_lv X.pass_al
    X.pass_r1 X.pass_rv X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots X.hw c₀ X.cornerV_proj k

end SymPlGH.Paper.OddWeight
