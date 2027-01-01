module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyCutPins
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutPieces
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# Relabelling the reading of copies, and the copies stated on the pair word (Section 15, Lemma 15.17)

Section 15; Lemma 15.17.

`CopyCentralRead.transport` and `CopyCentralReads.transport` carry the reading by the central cuts of the copies along a
relabelling of the pins and of the centre images. `RNatCell.cellCopyCentralReads_copyVectors_word` states
`cellCopyCentralReads_copyVectors` with the joint copies, their commutation with the joint head blocks and the slice
scalars on the pair word before the matching.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Structure (rightMulM)
open scoped Kronecker

section Transport

variable {r Y Z T T' : Type} [Fintype r] [DecidableEq r] [Fintype Y] [DecidableEq Y] [DecidableEq T] [DecidableEq T']

/-- **The reading by the central cut of a copy along a relabelling of the pins and the centre images.** -/
theorem CopyCentralRead.transport {H H' : Type} {F' : T' → Matrix r r ℂ} {R' : H' → Matrix r r ℂ}
    {Θ : Matrix (r × Y) Z ℂ} (eT : T ≃ T') (F : T → Matrix r r ℂ) (hF : ∀ t, F t = F' (eT t)) (eH : H → H')
    (R : H → Matrix r r ℂ) (hR : ∀ h, R h = R' (eH h)) (hO : CopyCentralRead F' R' Θ) : CopyCentralRead F R Θ := by
  obtain ⟨u, Zc, h1, h2, h3⟩ := hO
  refine ⟨eT.symm u, fun h => Zc (eH h), fun t => ?_, fun h => ?_, fun t h => ?_⟩
  · rw [hF t, h1 (eT t)]
    by_cases ht : t = eT.symm u
    · subst ht
      simp
    · have hu : eT t ≠ u := fun e => ht (by rw [← e, Equiv.symm_apply_apply])
      simp only [ht, hu, ite_false]
  · rw [hR h]
    exact h2 _
  · rw [hF t]
    exact h3 _ _

/-- **A sum of pieces read by the central cuts of their copies along a relabelling of the pins and the centre
images.** -/
theorem CopyCentralReads.transport {H H' : Type} [Fintype T] [Fintype T'] {F' : T' → Matrix r r ℂ}
    {R' : H' → Matrix r r ℂ} {Θ : Matrix (r × Y) Z ℂ} (eT : T ≃ T') (F : T → Matrix r r ℂ)
    (hF : ∀ t, F t = F' (eT t)) (eH : H → H') (R : H → Matrix r r ℂ) (hR : ∀ h, R h = R' (eH h))
    (hO : CopyCentralReads F' R' Θ) : CopyCentralReads F R Θ := by
  obtain ⟨n, Θs, rfl, hs⟩ := hO
  exact ⟨n, Θs, rfl, fun i => (hs i).transport eT F hF eH R hR⟩

end Transport

section CellCut

open SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd
  SymPlGH.Decision.Spaces
open SymPlGH.Even.Record (pointReaders)

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))

open scoped Notation.imLk_imRk Notation.Wq

set_option hygiene false in
local notation "PtLRc" => ((openedNewCodes Dt L).family.code (Sum.inl false)).H ×
  ((openedNewCodes Dt L).family.code (Sum.inl true)).H

/-- **The joint head block of a pin on the pair word of the letter**: `cellCopiedHeadPin` with the indices of the pair
word of `X`. -/
abbrev cellCopiedHeadPinWord (j : Fin 2) (t : PtLRc) : Matrix Wq Wq ℂ := cellCopiedHeadPin Dt L j t

end RNatCell

end CellCut

end SymPlGH.Evaluation.Odd.Record
