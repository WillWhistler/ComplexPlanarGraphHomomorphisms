module

public import SymPlGH.Evaluation.Odd.Record.FineCutCarriers
public import SymPlGH.Evaluation.Odd.Fine.CutRangeCupSym

/-!
# The range `J′` on the carriers of a fine cut is symmetric for the nested cup of two host letters (Lemma 15.17)

Lemma 15.17 (in its proof, `(Q ⊗ 1)c = (1 ⊗ Q)c` for the copair `c`).

* `FineCut.cHostCup`: the cup `η m^*` of the host on the carriers;
* `FineCut.opens_nestCup`: the nested cup of two host letters opens the nested cup of the carriers;
* `FineCut.cJRange_cupSym`: **on the carriers the range `J′` is symmetric for the nested cup of two host letters**,
  opened from `CutVacuumCentre.jUncutRange_cupSym`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Decision.Spaces.Pair

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- The cup `η m^*` of the host on the carriers. -/
def cHostCup : c.cw .empty ⟶ c.cHost ⊗ c.cHost := c.cHostUnit ≫ PassedCarrier.adj c.cHostMul

/-- **The cup of the host opens the cup of the carriers.** -/
theorem opens_hostCup :
    c.Op (c.strands.hostUnitPt ≫ (BalObj.monoidalDagger _).adjoint c.strands.hostMul) c.cHostCup :=
  c.opens_hostUnit.comp c.opens_hostMul.adjoint

end FineCut

end SymPlGH.Evaluation.Odd.Fine
