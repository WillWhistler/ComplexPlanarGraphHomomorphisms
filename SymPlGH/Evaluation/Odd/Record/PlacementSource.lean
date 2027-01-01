module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedExtended
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreRightLetters
public import SymPlGH.Evaluation.Odd.Structure.AlgebraChartR
public import SymPlGH.Evaluation.Odd.Structure.OuterTransit

@[expose] public section

attribute [local simp] Function.swap

/-!
# The source identification of the new codes at both charged grades (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17 (the source convention: `W = F(V)` is identified with `F(V_(R,-1))` through
the opening of the source `U`).

A placement of the new codes carries the source clause `source`: the core `H` intertwines the passages of the new codes
through the right and the left carriers of grade one. With the mates of the new passages at the dual grades
(`NewCodes.mateV`, `NewCodes.mateW`) and the unitarity of `H / √q`, the conjugate core intertwines them at grade
`N − 1` (`NewCodes.Placement.source_dual`). Together with the source identifications of the matrices of the shores for
the outer codes (`srcR1_hom`, `srcRv_hom`), the core and its conjugate are maps of the carriers of the extended family
(`NewCodes.Placement.source_family`, `NewCodes.Placement.source_dual_family`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] {N : NewCodes S}

/-- **The core is a map of the carriers of grade one of the extended family** (Lemmas 15.16 and 15.17): the source
identification `srcR1_hom` for the outer codes and the source clause of the placement for the new codes. -/
theorem NewCodes.Placement.source_family (Np : N.Placement) (M : pair.ShoreMatrices C finite S.charts) :
    Carrier.Hom (N.V' 1) (N.W' 1) (core D.presentation) := by
  rintro (s | t) a b
  · have h := M.srcR1_hom s a b
    rw [rightR1_eq M, leftL1_eq M] at h
    exact h
  · exact Np.source t a b

end SymPlGH.Evaluation.Odd.Record
