module

public import SymPlGH.Evaluation.Odd.Record.FrobNewCodes
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Evaluation.Frames.CodeOpeningFamily

/-!
# A new code as a carrier passed by the old codes (Lemmas 15.17 and 13.19)

Lemma 15.17 (the passages of the old codes through the new codes and back), Lemma 13.19
(carriers passed by the codes).

* `oldCodePass_magic`: the passage of an old code through a new code, natural for the COPY product and unit, is a
  magic array of blocks;
* `newCodeCarrier`: **a new code `t` is a carrier of the old codes**, by the mixed crossings `mix s t`, with the
  braid of two old codes and the new code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

variable (N : FrobNewCodes S)

/-- **The passage of an old code through a new code is a magic array of blocks**: it is unitary and natural for the
COPY product and unit. -/
theorem oldCodePass_magic (s : Bool) (t : N.τ) : CheckerboardBlockProjections (N.mixed.mix s t) := by
  have L := N.mixed.laws s t
  refine checkerboardBlockProjections_of_copyNatural _ L.iso L.coiso ?_ ?_
  · have h := L.mul
    rwa [show (S.outer.toFrob.code s).m = (coordinateCopy (C := S.outer.X s))ᴴ from
      copyProduct_eq_coordinateCopy (S.outer.X s)] at h
  · intro a
    exact passageBlock_rowSum_of_unitNatural _ L.unit a

/-- **A new code as a carrier of the old codes** (Lemma 15.17): the old code `s` passes the new code `t` by the mixed
crossing `mix s t`. -/
def newCodeCarrier (t : N.τ) : S.outer.Carrier (N.G.code t).H where
  pass s := N.mixed.mix s t
  unitary s := ⟨(N.mixed.laws s t).iso, (N.mixed.laws s t).coiso⟩
  magic s := N.oldCodePass_magic s t
  braid s s' := N.mixed.braid_oon s s' t

end FrobNewCodes

end SymPlGH.Evaluation.Odd.Record
