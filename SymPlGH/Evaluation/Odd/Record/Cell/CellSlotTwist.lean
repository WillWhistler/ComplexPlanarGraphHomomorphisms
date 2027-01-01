module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotReadings
public import SymPlGH.Evaluation.Odd.Fine.BaseWordTwistTransport
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The slot conjugates of the maps of the words of the cell as twisted conjugates (Lemmas 13.27 and 15.17)

Lemma 13.27, Lemma 15.17 (the slot conjugates of the
actual maps, the transported lifts).

At the cell, a map of words over the alphabet of the cell whose realization transported to the base words is the
conjugate `U_v φ U_uᴴ` of that of a map with opened transport `X`, by the twisted unitaries of the base words, has
opened transport the slot conjugate `α_g X α_gᴴ` (`OpenedTr.twist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.LObjY Notation.AlphY Notation.RngY Notation.CBaseY
  Notation.jCY Notation.TrWY

/-- **The opened transport of a twisted conjugate is the slot conjugate** (Lemma 13.27): if `F` has opened transport `X`
and the transport of the realization of `F'` to the base words is the conjugate of that of `F` by the twisted unitaries
of the base words, then `F'` has opened transport `α_g X α_gᴴ`. -/
theorem OpenedTr.twist (g : SlotPerm (S.outer.slotCount Y.O.sort)) {U V : Detectors.Alpha.AWords (LObjY)}
    {F F' : U ⟶ V}
    {X : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) V)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) ℂ}
    (h : OpenedTr Y F X)
    (hψ : BimCat.mat (ReadWords.extHom (jCY) ((AlphY).realize F'.hom)).hom =
      (baseWordTwist Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.h_vv g (PcY) (passcY)
          ((CBaseY) V)).U * BimCat.mat (ReadWords.extHom (jCY) ((AlphY).realize F.hom)).hom *
        ((baseWordTwist Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.h_vv g (PcY) (passcY)
          ((CBaseY) U)).U)ᴴ) :
    OpenedTr Y F' (kronConj (Y.O.res.α g) X) := by
  obtain ⟨hX, e⟩ := h
  exact ⟨_, twist_wordTransport Y.h_vv g hX e hψ⟩

end RNatCell

end SymPlGH.Evaluation.Odd.Record
