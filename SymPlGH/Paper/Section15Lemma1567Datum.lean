module

public import SymPlGH.Paper.Section15Lemma1567
public import SymPlGH.Evaluation.Odd.Record.OddRNatDatum

@[expose] public section

/-!
# Lemma 15.67 at the datum of the odd branch

* `lemma_15_67_at_datum`: **Lemma 15.67** at the datum of the odd branch (Sections 15 and 44), whose fields supply
  the transfers of the banks, the square roots, the conjugation, the fine code data and the number of colours.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record

variable {l r : ℕ} {F : PlanarCounting.Statement.ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- **Lemma 15.67 ((5c) The bundles, and one numbering)** at the datum of the odd branch at the odd replica of an
outcome of Lemma 45.1, at every place of `𝒪`. -/
theorem lemma_15_67_at_datum {P : SymPlGH.Decision.Branch.PrimaryData F B} (X : OddRNatDatum P)
    {pc : (shoreFamily X.M).Tup bundleSort → ℂ} (hpc : IsPlace X.M bundleSort pc) :
    type_of% (lemma_15_67_printed X.M X.xfer X.roots X.conj X.keep OddRNatDatum.colours_pos X.d hpc X.lxfer) :=
  lemma_15_67_printed X.M X.xfer X.roots X.conj X.keep OddRNatDatum.colours_pos X.d hpc X.lxfer

end SymPlGH.Paper.Section15Steps
