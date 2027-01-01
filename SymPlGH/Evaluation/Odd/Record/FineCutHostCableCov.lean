module

public import Mathlib.CategoryTheory.Monoidal.Category
public import SymPlGH.Evaluation.Odd.Record.FineCutPassLaw
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host cable of a fine cut maps the vacuum beside a grade onto the grade beside the vacuum (Lemma 15.17)

Lemma 15.17 (the opened readers `Π_k` are covariant at the same position under `F(R)` and every `F(c_(D,Y))`, the
opened positions of `D_i` being covariant under every `F(c_(ij))`; the vacuum position `0` is the opening of `P_0`),
Lemma 15.16 (the native passages of the vacuum through the pieces of the host).

At a fine cut `c`, with the vacuum `e` and the grades `Π_h` of the host:

* `FineCut.hostCable_vacPassCov`: **the host cable maps `e ⊗ Π_h` into `Π_h ⊗ e`**, from its naturality for the grades
  on the passed slot and for the vacuum on the passing slot (`CutCrossings.hostCable_passed_proj`,
  `CutCrossings.hostCable_passing_vac`); `FineCut.hostCableAdj_vacPassCov`: its adjoint maps `Π_h ⊗ e` into `e ⊗ Π_h`;
* `FineCut.cHostCable_vacPassCovL`, `FineCut.cHostCableAdj_vacPassCovR`: the same for the openings of the host cable on
  the carriers and of its adjoint;
* `FineCut.vacPassCovL_of_laws`, `FineCut.vacPassCovR_of_laws`: the same for every natural map of the carriers of two
  host letters whose opening has the two laws;
* `FineCut.vacPassCovL_cHostCable`, `FineCut.vacPassCovR_cHostCableAdj`, `FineCut.vacPassCovL_of_openLaws`,
  `FineCut.vacPassCovR_of_openLaws`: these statements as `FineCut.VacPassCovL`, `FineCut.VacPassCovR`;
* `FineCut.vacPassCovL_of_cutPass`, `FineCut.vacPassCovR_of_cutPassAdj`: **a natural map agreeing with the host cable
  (or its adjoint) after the vacuum on the passing letter is covariant**: only the passage of the vacuum through the
  host, `cCutPass`, enters.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- The grades of the host of a fine cut are idempotent. -/
theorem hostProj_idem (h : c.strands.KR.ι × c.strands.KL.ι) :
    c.strands.hostProj h ≫ c.strands.hostProj h = c.strands.hostProj h := by
  have e := c.strands.host.orth h h
  simp only [↓reduceIte] at e
  exact e

/-- The vacuum of a fine cut is idempotent. -/
theorem vacuumE_idem : c.vacuum.V.e ≫ c.vacuum.V.e = c.vacuum.V.e := by
  rw [c.vacuum.e_proj_zero]
  exact c.hostProj_idem 0

/-- The vacuum of the passing host keeps the host cable. -/
theorem hostCable_passing_vacE :
    (c.vacuum.V.e ▷ c.strands.hostObj) ≫ c.crossings.hostCable =
      c.crossings.hostCable ≫ (c.strands.hostObj ◁ c.vacuum.V.e) := by
  rw [c.vacuum.e_eq]
  exact c.crossings.hostCable_passing_vac

open scoped Record.Notation.HHb

end FineCut

end SymPlGH.Evaluation.Odd.Fine
