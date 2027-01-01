module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutPassMaps
public import SymPlGH.Evaluation.Odd.Record.FineCutCupSym

/-!
# Both cup inputs at the fine carrier (Lemma 15.17)

Lemma 15.17 (the controlled cup with both legs in the vacuum).

On the carriers of a fine cut the host cup is supported in the vacuum on both legs, and the vacuum loop slides across
the vacuum cup (`vacuumCup_inputs`).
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

/-- The two cup inputs at the fine carrier: projecting one leg of the host cup by the vacuum is projecting both legs,
and on the doubly projected cup the vacuum loop acts the same on either leg. -/
theorem vacuumCup_inputs :
    c.cHostCup ≫ (c.cHost ◁ c.cVacE) = c.cHostCup ≫ (c.cVacE ⊗ₘ c.cVacE) ∧
    ((c.cHostCup ≫ (c.cVacE ⊗ₘ c.cVacE)) ≫ (c.cHost ◁ (c.cVacE ≫ c.cLoop)) =
     (c.cHostCup ≫ (c.cVacE ⊗ₘ c.cVacE)) ≫ ((c.cVacE ≫ c.cLoop) ▷ c.cHost)) := by
  have h := c.opens_hostCup.comp (c.opens_vacE.tensor c.opens_vacE)
  have hf := c.opens_vacE.comp c.opens_loop
  constructor
  · exact Opens.eq c.r_pos (c.opens_hostCup.comp (c.opens_vacE.whiskerLeft _)) h c.vacuum.cup_vac_right
  · refine Opens.eq c.r_pos (h.comp (hf.whiskerLeft _)) (h.comp (hf.whiskerRight _)) ?_
    have hs := c.vacuum.vacCup_sepMorW_symm.symm
    rw [c.vacuum.sepMorW_eq_vac_loopProjH, c.vacuum.vacCup_eq, ← Category.assoc] at hs
    exact hs

end FineCut
end SymPlGH.Evaluation.Odd.Fine
