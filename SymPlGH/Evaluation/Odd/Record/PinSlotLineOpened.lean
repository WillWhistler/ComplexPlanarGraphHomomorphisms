module

public import SymPlGH.Evaluation.Odd.Record.PinLineCarry
public import SymPlGH.Evaluation.Odd.Record.PinCrossLine
public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpened
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlacesRight
public import SymPlGH.Evaluation.Odd.Record.LegLineProduct
public import SymPlGH.Evaluation.Odd.Record.PositionMapCentral
/-!
# The line of a comparison code at the opened readers and the pins it carries (Lemmas 13.19 and 15.17)

Lemmas 13.19 and 15.17.

At the readers of the fused letters from the action of the comparison codes (`extendedReadersOfOpened`), read on copy
images at their legs, the images of the tuples of coordinates at a slot pass the reference through the product of the
lines of the codes of the legs (`ResolvedChargedData.imgOpened_imagesPass`). The line of a new code carries the
twisted images of the old pins,
reindexed along any equivalence of the pins with the point pairs of the last two old slots
(`FrobNewCodes.lineCompress_pins_carried_equiv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word

section Opened

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
  (J : OpenedCompReaders Dt L R')

namespace ResolvedChargedData

end ResolvedChargedData

end Opened

section Carried

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **The line of a new code carries the twisted images of the old pins, along an equivalence of the pins**
(Lemmas 13.19, 13.27 and 15.17): for pins `ι ≃` the point pairs of the last two old slots and a matrix `A`
equal to the slot permutation `α_g`, the pins `b_s = A (K p_(e s))` are carried by the line of the new code `t` with
the conjugate entries of the passage of the last two old slots through `t`. -/
theorem FrobNewCodes.lineCompress_pins_carried_equiv (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ}
    (R' : Cd.FrameResolution k') (O : OuterOpening S.outer) (hP : ∀ s, (N.family.code s).P = 1) (t : N.τ)
    {ι : Type} [Fintype ι] (e : ι ≃ S.outer.Tup (Fine.lastTwo O.sort)) (A : Matrix (Fin k') (Fin k') ℂ)
    (g : Cd.SlotPerm) (hA : A = R'.α g) (s : ι) (z x : (N.G.code t).H) (u : Fin k') :
    ∑ w, (R'.lineCompress (Sum.inr t))ᴴ (u, x) (z, w) *
        (A *ᵥ fun r => ((FrameChain.frameChainOf S.outer N.G N.mixed Cd O R').K * Fine.pairPinCol O.res (e s)) r ())
          w =
      ∑ s', star (S.outer.framePassage (N.newCodeCarrier t) (Fine.lastTwo O.sort) (z, e s) (e s', x)) *
        (A *ᵥ fun r => ((FrameChain.frameChainOf S.outer N.G N.mixed Cd O R').K * Fine.pairPinCol O.res (e s')) r ())
          u := by
  subst hA
  have h := N.lineCompress_pins_carried R' O hP t g (e s) z x u
  have hv : ∀ (c : S.outer.Tup (Fine.lastTwo O.sort)) (w : Fin k'),
      (R'.α g *ᵥ fun r => ((FrameChain.frameChainOf S.outer N.G N.mixed Cd O R').K * Fine.pairPinCol O.res c) r ())
        w = (R'.α g * ((FrameChain.frameChainOf S.outer N.G N.mixed Cd O R').K * Fine.pairPinCol O.res c)) w () := by
    intro c w
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  simp only [hv]
  rw [h]
  exact (Equiv.sum_comp e (fun s' => star (S.outer.framePassage (N.newCodeCarrier t) (Fine.lastTwo O.sort)
    (z, e s) (s', x)) * (R'.α g * ((FrameChain.frameChainOf S.outer N.G N.mixed Cd O R').K *
      Fine.pairPinCol O.res s')) u ())).symm

end Carried

end SymPlGH.Evaluation.Odd.Record
