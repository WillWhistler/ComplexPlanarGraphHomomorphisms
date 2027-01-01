module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJDiagPoint
public import SymPlGH.Evaluation.Odd.Record.FineCutCarriers

@[expose] public section

attribute [local simp] Function.swap

/-!
# The diagonal of the centre of the vacuum on the carriers of a fine cut (Lemmas 13.19 and 15.17)

Lemmas 13.19 and 15.17 (the opening of natural maps at a cut).

At a fine cut the diagonal `w (Λ ⊗ 1)` of the centre of the vacuum opens the carrier map `cJDiag` built from the
vacuum product, unit and loop projection on the carriers (`FineCut.opens_jDiag`). The opening being faithful, its laws
hold on the carriers: it lies in the range (`cJDiag_range`), the unit of the comparison code is
`cJDiag (d_B⁻¹ (1 ⊗ η^* η))` (`cJDiag_unit`), it is idempotent (`cJDiag_mul_self`) and central (`cJDiag_central`)
for the product of the comparison code.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The diagonal of the centre of the vacuum on the carriers** (Lemma 15.17). -/
def cJDiag : c.cw .empty ⟶ c.cHost ⊗ c.cHost :=
  (c.cVUnit ≫ PassedCarrier.adj c.cVMul) ≫ (c.cLoop ▷ c.cHost)

/-- The diagonal of the comparison code opens to the carrier map `cJDiag`. -/
theorem opens_jDiag : c.Op c.vacuum.jDiag c.cJDiag := by
  unfold CutVacuumCentre.jDiag FineCut.cJDiag
  have hh := (c.opens_VUnit.comp c.opens_VMul.adjoint).comp (c.opens_loop.whiskerRight c.strands.hostObj)
  exact hh

/-- **The diagonal lies in the range of the comparison code**, on the carriers. -/
theorem cJDiag_range : c.cJDiag ≫ c.cJRange = c.cJDiag :=
  Opens.eq c.r_pos (c.opens_jDiag.comp c.opens_jUncutRange) c.opens_jDiag c.vacuum.jDiag_range

/-- **The unit of the comparison code from the diagonal**, on the carriers. -/
theorem cJDiag_unit : c.cJUnit =
    c.cJDiag ≫ (((c.vacuum.V.dB : ℂ))⁻¹ • (c.cHost ◁ (PassedCarrier.adj c.cVUnit ≫ c.cVUnit))) := by
  have h := c.opens_jDiag.comp (((c.opens_VUnit.adjoint.comp c.opens_VUnit).whiskerLeft c.strands.hostObj).smul
    ((c.vacuum.V.dB : ℂ))⁻¹)
  exact Opens.eq c.r_pos c.opens_jUnit h c.vacuum.jDiag_unit

/-- **The diagonal is idempotent for the product of the comparison code**, on the carriers. -/
theorem cJDiag_mul_self : c.cJDiag ≫ (λ_ (c.cHost ⊗ c.cHost)).inv ≫ (c.cJDiag ▷ (c.cHost ⊗ c.cHost)) ≫ c.cJMul =
    c.cJDiag := by
  have h := c.opens_jDiag.comp ((Opens.leftUnitor_inv (c.strands.hostObj ⊗ c.strands.hostObj)).comp
    ((c.opens_jDiag.whiskerRight (c.strands.hostObj ⊗ c.strands.hostObj)).comp c.opens_jMul))
  exact Opens.eq c.r_pos h c.opens_jDiag c.vacuum.jDiag_mul_self

/-- **The diagonal is central for the product of the comparison code**, on the carriers. -/
theorem cJDiag_central : (λ_ (c.cHost ⊗ c.cHost)).inv ≫ (c.cJDiag ▷ (c.cHost ⊗ c.cHost)) ≫ c.cJMul =
    (ρ_ (c.cHost ⊗ c.cHost)).inv ≫ ((c.cHost ⊗ c.cHost) ◁ c.cJDiag) ≫ c.cJMul := by
  have h1 := (Opens.leftUnitor_inv (c.strands.hostObj ⊗ c.strands.hostObj)).comp
    ((c.opens_jDiag.whiskerRight (c.strands.hostObj ⊗ c.strands.hostObj)).comp c.opens_jMul)
  have h2 := (Opens.rightUnitor_inv (c.strands.hostObj ⊗ c.strands.hostObj)).comp
    ((c.opens_jDiag.whiskerLeft (c.strands.hostObj ⊗ c.strands.hostObj)).comp c.opens_jMul)
  exact Opens.eq c.r_pos h1 h2 c.vacuum.jDiag_central

/-- **The diagonal on the carriers written with the host**: `η m^* (e ⊗ e) (Λ ⊗ 1)`. -/
theorem cJDiag_eq_host : c.cJDiag =
    (c.cHostUnit ≫ PassedCarrier.adj c.cHostMul ≫ (c.cVacE ⊗ₘ c.cVacE)) ≫ (c.cLoop ▷ c.cHost) := by
  have h1 := c.opens_VUnit.comp c.opens_VMul.adjoint
  have h2 := c.opens_hostUnit.comp (c.opens_hostMul.adjoint.comp (c.opens_vacE.tensor c.opens_vacE))
  have e := Opens.eq c.r_pos h1 h2 (by
    have v := c.vacuum.vac_cup
    simp only [Category.assoc] at v
    exact v.trans (Category.assoc _ _ _).symm)
  exact congrArg (· ≫ (c.cLoop ▷ c.cHost)) e

end FineCut

end SymPlGH.Evaluation.Odd.Fine
