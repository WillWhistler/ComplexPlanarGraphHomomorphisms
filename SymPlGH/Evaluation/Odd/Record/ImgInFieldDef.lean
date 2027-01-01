module

public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpenedImage

/-!
# The images of the coordinates at the slots in the field of the record (Lemma 15.17)

See Lemmas 15.17 and 13.19.

`RNatCell.ImgInField`: every entry of the image of a coordinate of the code of a leg of a fused pair at a slot of the
sort of the leg is the image of an element of the field of the record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {N : FrobNewCodes S} {Cd : N.family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

/-- **The images of the coordinates at the slots lie in the field of the record**: every entry of the image of a
coordinate of the code of a leg of a fused pair at a slot of the sort of the leg is the image of an element of the
field. -/
def ImgInField : Prop :=
  ∀ (j : Fin 2) (t : Fin (E.rs j).w.length) (i : Fin (X.base.slots ((E.rs j).w.get t))) (x : E.Λ j t)
    (r : Fin X.base.rdim), E.img j t i x r ∈ X.L.complexEmbedding.range

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
