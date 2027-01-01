module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacPassD
public import SymPlGH.Evaluation.Odd.Detectors.PassNaturalTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The vacuum passes the unit and the product of the host (Section 15)

Lemma 15.17 (the passage of the vacuum through the host), Lemma 15.16 (the
anchor rule: an actual map of words carrying the anchor state to the anchor state is natural for the passages of every
detector), Section 15 (the lifts realized in words in `W`, `Wᵛ`).

At the cell (`RNatCell`), the passage `V` of the vacuum letters `X_t ⊗ X_f` through the host `C = Q ⊗ P`
(`cellJVacCable`) is the passage of the tensor product of the two vacuum lifts through the word `Q P` of the realized
alphabet. The realized states of the probe letters are the units of the probes, so the anchor rule applies to the maps
of the host carrying `η_C` to `η_C`:

* `twistedMul_unit_unit`: `m_C (η_C ⊗ η_C) = η_C`;
* `cellJVacCable_passUnit`: **the vacuum passes the unit of the host literally**;
* `cellJVacCable_passMul`: **the vacuum is natural for the product of the host** (`m_C (η_C ⊗ η_C) = η_C`);
* `cellJVacCable_passRange`: **the vacuum is natural for `J′`**, given that `J′` fixes `η_C ⊗ η_C`;
* `cJRange_fixes_unit`: `J′` fixes `η_C ⊗ η_C`, the unit `ι ⊗ ι` of the comparison code lying in its range;
* `cellVacRD_transparent_of`: **the separability element cut to `J′` passes `D` through its two legs by `r_D`**, with
  the naturality premises proved.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.QPY_2 Notation.CrossEY Notation.EDagCY Notation.JRgY Notation.etaY Notation.dltY
  Notation.muCY Notation.ShcY_ActcY Notation.RlY Notation.RCoY_2 Notation.dBY Notation.LiftsY_2 Notation.RvY
  Notation.VIY Notation.VpY Notation.VY Notation.LawY Notation.FamY_2 Notation.VCY_RwY Notation.wQP

set_option maxHeartbeats 2000000 in
/-- **`J′` fixes `η_C ⊗ η_C`**: the unit `ι ⊗ ι` of the comparison code lies in its range (Lemma 15.17). -/
theorem cJRange_fixes_unit (c : FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c n) :
    ((λ_ (𝟙_ _)).inv ≫ ((etaY) ⊗ₘ (etaY))) ≫ (JRgY) = (λ_ (𝟙_ _)).inv ≫ ((etaY) ⊗ₘ (etaY)) := by
  have hu := congrArg InducedCategory.Hom.hom (Y.jCode c n h).unit_supp
  have hs : (Y.jUnit₀ c n h).hom ≫ (Y.jCode c n h).e.hom = (Y.jUnit₀ c n h).hom := by
    change (Y.jScale n • (Y.jCode c n h).unit.hom) ≫ _ = Y.jScale n • (Y.jCode c n h).unit.hom
    rw [Linear.smul_comp]
    congr 1
  have he : (Y.jCode c n h).e.hom = (JRgY) := rfl
  rw [Y.jUnit₀_hom c n h, he] at hs
  exact hs

end RNatCell

end SymPlGH.Evaluation.Odd.Record
