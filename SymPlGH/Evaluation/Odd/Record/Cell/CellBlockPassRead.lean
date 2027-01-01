module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockPassReturnNat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedSideLifts
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading of the return passage of a vacuum block in the bimodules (Lemmas 15.16 and 15.17)

Lemma 15.16 (the passage of the host is the cable of the strands of its two vacua),
Lemma 15.17 (the passage of the vacuum through the host), Lemma 15.17 (one supported vacuum block
`B` with its passage `r_{B,C}`).

For passages `p`, `q` of `A`, `B` through `Z` and a normalized state `u` of `B` passed literally by `q`, the passage
`V = tensorLeft p q` of `A ⊗ B` compressed to `A` by `w = ρ⁻¹ (A ◁ u)` is `p` (`tensorLeft_unitRangeL`); so the
reverse of `V` restricted to `A` is the reverse of `p` (`reverse_restrict_unitRangeL`); the same on `B`
(`tensorLeft_unitRangeR`, `reverse_restrict_unitRangeR`). The adjoint of the passage of a detector through `T ⊗ T'` is
the cable of the adjoints (`adjoint_pass_tensor`).

At the cell (`RNatCell`), with the reading `cellBimRead` of the words over the alphabet of the cell in the bimodules:

* `cellBimRead_blockWord`: **the word of the vacuum `b` reads as the letter of the lift `b`**, the domain of the range
  `cellBlockRange b` of the block;
* `cellBlockRetC`: the return passage of the strand of the lift `b` over a word, inverse to its passage;
* `cellBimRead_retQP`: **the return passage of the strand of the lift `b` through the host letters reads as the
  passage `r_D` of the host through the range of the block** (`cellVacRD (cellBlockRange b)`);
* `cellBimRead_retC`: the return passage through the host letters and a letter is the cable of the two;
* `blockPass_hpfR_cell`: **the compressed reading of the return passage of the block `b` over a letter is natural for
  a left action `T` on the range of `j` through `r_D`**, when the reading of the map `f` of words is the lift
  `(C ◁ j^*) T j`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

universe v u

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure LiftDagger

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The adjoint of the passage of a detector through a product is the cable of the adjoints.** -/
theorem adjoint_pass_tensor (X : SymPlGH.Decision.Spaces.Pair.DetectorPassage d) (T T' : C) :
    d.adjoint (X.pass (T ⊗ T')) = (α_ T T' X.obj).hom ≫ (T ◁ d.adjoint (X.pass T')) ≫ (α_ T X.obj T').inv ≫
      (d.adjoint (X.pass T) ▷ T') ≫ (α_ X.obj T T').hom := by
  rw [X.tensor T T']
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_associator_hom,
    adjoint_associator_inv, Category.assoc]

end Generic

end SymPlGH.Evaluation.Odd.Detectors


namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.FamY Notation.StrandY_2 Notation.EActY Notation.EDagCY Notation.ShcY_ActcY Notation.RlY
  Notation.RCoY_2 Notation.dBY Notation.LawY

set_option hygiene false in
local notation "FamLY" => cellLastFamily Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (LawY)


set_option hygiene false in
local notation "CabY" b:max => Structure.Passage.cable ((FamLY).letters b (.inr (.inl true)))
  ((FamLY).letters b (.inr (.inl false)))

open scoped Notation.CoW


end RNatCell

end SymPlGH.Evaluation.Odd.Record
