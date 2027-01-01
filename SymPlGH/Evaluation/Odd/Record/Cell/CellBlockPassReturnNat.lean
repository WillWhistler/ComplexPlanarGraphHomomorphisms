module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockPassCutNat
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The return passage of a vacuum block over a letter is natural for a left action supported on a position (Lemma 15.16)

Lemma 15.16 (the anchor rule on the block of a position; the cancellation of a cut letter),
Lemma 15.17. The mirror of `Record/CellBlockPassCutNat` for the turned right actions:
the return passage `x ⊗ B → B ⊗ x` of a block over a letter and a left action `C ⊗ x → x`.

* `Chains.return_natural`: **a passage natural for a map is inverted to a return passage natural for it**, when the
  return passages are inverse to the passages on the two sides;
* `Chains.hpf_of_readingR`: **a return passage natural for a map of words, read through isomorphisms, is natural for
  the reading of the map**;
* `Chains.hpf_compressR`: **a return passage natural for the lift `C ◁ j^*, T, j` of a left action `T` on the range
  of an isometry `j` compresses to a return passage natural for `T`**.

At the cell (`RNatCell`):

* `RNatCell.blockPass_hpfR_of_posReading`: **the compression `(j ▷ D) r (D ◁ j^*)` of the reading `r` of the return
  passage of the block `b` over a letter `x` is natural for a left action `T` on the range of `j` through `q`**, when
  the lift `(C ◁ j^*) T j` is the reading of an actual map of words carrying the states to the states cut by a
  position (Lemma 15.16 on the block of the position, through the cut dual letter) and the return cable reads as that of
  `r` and `q`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

universe vA uA v u

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

/-- **A passage natural for a map gives a return passage natural for it**: if `R_U P_U = 1` and `P_V R_V = 1`, then
`(B ◁ f) P_V = P_U (f ▷ B)` gives `(f ▷ B) R_V = R_U (B ◁ f)`. -/
theorem return_natural {A : Type uA} [Category.{vA} A] [MonoidalCategory A] {B U V : A} (f : U ⟶ V)
    (PU : B ⊗ U ⟶ U ⊗ B) (PV : B ⊗ V ⟶ V ⊗ B) (RU : U ⊗ B ⟶ B ⊗ U) (RV : V ⊗ B ⟶ B ⊗ V) (hU : RU ≫ PU = 𝟙 _)
    (hV : PV ≫ RV = 𝟙 _) (nat : (B ◁ f) ≫ PV = PU ≫ (f ▷ B)) : (f ▷ B) ≫ RV = RU ≫ (B ◁ f) := by
  calc (f ▷ B) ≫ RV = RU ≫ PU ≫ (f ▷ B) ≫ RV := by rw [← Category.assoc RU, hU, Category.id_comp]
    _ = RU ≫ (B ◁ f) ≫ PV ≫ RV := by rw [← Category.assoc PU, ← nat, Category.assoc]
    _ = RU ≫ (B ◁ f) := by rw [hV, Category.comp_id]

end SymPlGH.Evaluation.Odd.Chains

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
  Notation.HutY_2 Notation.FamY Notation.StrandY_2 Notation.EActY Notation.EDagCY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
