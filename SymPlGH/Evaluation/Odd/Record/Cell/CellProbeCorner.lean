module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJProbeLiteral
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostMulWActual
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadTensor
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corner of the two probe letters at the copied point pair (Lemma 15.17)

Lemma 15.17 (`l := p_L ⊗ 1` and `p := 1 ⊗ p_R` the copied points and `e := l p`, so that
`eA = k e`; the double cut: `S := e F_A(V)`, `C := S Sᵛ`, with the subalgebras `e calA_A e` and `e calD_A e`),
Lemma 15.17 (the two legs act at the matching cut).

At the cell of a support pair (`RNatCell`), with `ι` the realization of the two probe letters `Q P` in their wire twin
`X = Wᵛ W Wᵛ W ⊗ Wᵛ W Wᵛ W`:

* `ltensor_rtensor_collapse`: the tensor rule of a reading at a point collapses to the Kronecker product of the two
  readings at that point when the second factor reads only at the point and the first is fixed by the cut of the
  points returning past its target;
* `probeCornerE`: **the corner projection** `E = (i_B ⊗ i_A)(i_B ⊗ i_A)^*` of the probe letters onto the corners
  `e calD ⊗ e calA`, as a map of words; it is the action of the position `e` of the cell (`probeCornerE_eq`), so it is
  actual (`probeCornerE_actual`);
* `probeCut := E ≫ ι`: the realization of the corners; it is fixed by `e` on the left and on the right of `X`
  (`probeCut_lact`, `probeCut_ract`), so **it reads as zero off the copied point pair** (`probeCut_read_off`, (P1′))
  and **its reading at the copied point pair is fixed by the cut of the points returning past `X`**
  (`probeCut_read_fix`, (P2′));
* `pairReadAll_probeCut_tensor`: the reading of `probeCut ⊗ probeCut` at the copied point pair is the Kronecker
  product of the readings of `probeCut`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair

section Collapse

variable {X Z Y W W' : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Y]
  [DecidableEq Y] [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

end Collapse

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

/-- **Two corners with range projections the action of a central projection** `e`: the range projection of their
tensor product is the action of `e` on the product (Lemma 15.17: `e = l p`). -/
theorem adjoint_tensor_comp_eq_unitLeft {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e) {B A Q P : C} (iB : B ⟶ Q)
    (iA : A ⟶ P) (hQ : lact e Q = ract e Q) (hB : d.adjoint iB ≫ iB = unitLeft e Q)
    (hA : d.adjoint iA ≫ iA = unitLeft e P) : d.adjoint (iB ⊗ₘ iA) ≫ (iB ⊗ₘ iA) = unitLeft e (Q ⊗ P) := by
  have hT : d.adjoint (iB ⊗ₘ iA) = d.adjoint iB ⊗ₘ d.adjoint iA := by
    rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft]
    exact (MonoidalCategory.tensorHom_def' _ _).symm
  rw [hT, MonoidalCategory.tensorHom_comp_tensorHom, hB, hA]
  change lact e Q ⊗ₘ lact e P = lact e (Q ⊗ P)
  rw [MonoidalCategory.tensorHom_def, whiskerLeft_lact, ← hQ, ← MonoidalCategory.comp_whiskerRight, lact_comp, he,
    lact_tensor]

end Generic

namespace RNatCell


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW

/-! ### The position on the probe letters -/

open scoped Notation.JCY

open scoped Notation.CrossEY Notation.MuCY Notation.cSY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
