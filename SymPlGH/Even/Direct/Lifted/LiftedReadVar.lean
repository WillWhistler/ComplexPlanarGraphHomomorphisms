module

public import SymPlGH.Even.Direct.Lifted.LiftedReadLayer
public import SymPlGH.Even.Direct.Lifted.LiftedElimTensor

/-!
# The read variable of a read layer at the lifts

Lemma 14.34, read at the lifts.

The letter of a row read at a right lift at a letter of one of its ports is the letter of the decorated word of the
port read at the lift after the letters before it, the port read from the left lift of its right end
(`getElem?_rowDenL_mid`). A read variable holding the slot of that decorated letter at that lift holds the position of
the row there (`posOf_rowDenL_mid`), as a read layer asks of its variable (`readsAtL_readLayer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] (mr : MemberReading R₀ RT)
  (P : DecoProgram) (outP : CExpr R₀.signature → H) (addr : ℕ → ℕ) (pl : H → ℕ × Bool → mr.Lift)
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (ev : AccTerm → mr.M) (ρ : H)

/-- **The lift of the read of a port of a row at a right lift**: after the letters before the read, the port read
from the left lift of its right end. -/
def readLiftL (post : List (ℕ × Bool)) (q0 : ℕ × Bool) (n : ℕ) : mr.Lift :=
  mr.after (pl (permLift (rowPermL outP addr post) ρ) q0)
    ((((segDecoWord P (portSegsAt segsAt addr q0)).take n).map Prod.fst).map mr.lo)

/-- **The row read at a right lift at a letter of a port** is the decorated letter of the port read at the lift of the
read. -/
theorem getElem?_rowDenL_mid (pre post : List (ℕ × Bool)) (q0 : ℕ × Bool) (mspre : List (List AccTerm))
    (ms0 : List AccTerm) (mspost : List (List AccTerm)) (hl : pre.length = mspre.length) (n : ℕ)
    (hn : n < (letterRefs P (portSegsAt segsAt addr q0) ms0).length) :
    (rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e))) ρ (pre ++ q0 :: post) (mspre ++ ms0 :: mspost)
        ev)[(rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e)))
          (permLift (rowPermL outP addr (q0 :: post)) ρ) pre mspre ev).length + n]? =
      (getElem? (decoWordAt P (letterRefs P (portSegsAt segsAt addr q0) ms0)[n].2.1
          (letterRefs P (portSegsAt segsAt addr q0) ms0)[n].2.2.2)
          (letterRefs P (portSegsAt segsAt addr q0) ms0)[n].2.2.1).map
        (mr.sel (readLiftL mr P outP addr pl segsAt ρ post q0 n)
          (ev (letterRefs P (portSegsAt segsAt addr q0) ms0)[n].1)) := by
  rw [rowDenL_append mr P outP addr pl _ ρ (q0 :: post) (ms0 :: mspost) ev hl,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  simp only [rowDenL, runSel_eq_segSel]
  have hlen := mr.length_letterRefs_reading P ev (pl (permLift (rowPermL outP addr post) ρ) q0)
    (portSegsAt segsAt addr q0) ms0
  rw [List.getElem?_append_left (by rw [← hlen]; exact hn), mr.getElem?_den_segSel_reading P ev _ _ ms0 n hn]
  rfl

/-- **A read variable holding the slot of the decorated letter of its read at the lift of the read holds the
position of the row there.** -/
theorem posOf_rowDenL_mid (pre post : List (ℕ × Bool)) (q0 : ℕ × Bool) (mspre : List (List AccTerm))
    (ms0 : List AccTerm) (mspost : List (List AccTerm)) (hl : pre.length = mspre.length) (n : ℕ)
    (hn : n < (letterRefs P (portSegsAt segsAt addr q0) ms0).length) (t' : DecoLetter)
    (ht' : (decoWordAt P (letterRefs P (portSegsAt segsAt addr q0) ms0)[n].2.1
      (letterRefs P (portSegsAt segsAt addr q0) ms0)[n].2.2.2)[(letterRefs P (portSegsAt segsAt addr q0) ms0)[n].2.2.1]?
        = some t') :
    RT.posOf (rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e))) ρ (pre ++ q0 :: post)
        (mspre ++ ms0 :: mspost) ev)
        ((rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e)))
          (permLift (rowPermL outP addr (q0 :: post)) ρ) pre mspre ev).length + n) =
      ((mr.sel (readLiftL mr P outP addr pl segsAt ρ post q0 n)
        (ev (letterRefs P (portSegsAt segsAt addr q0) ms0)[n].1) t').2 : ℕ) := by
  rw [RecordDatum.posOf, getElem?_rowDenL_mid mr P outP addr pl segsAt ev ρ pre post q0 mspre ms0 mspost hl n hn, ht']
  rfl

end SymPlGH.Record.Direct
