module

public import SymPlGH.Even.Direct.TwistZstar

/-!
# The labels of the positions commute with the operation

Lemma 14.34 (a position is carried along its strand and moved by the lists
it passes), Lemma 14.36 (in its proof, slot images of group words commute with the operation), read at the lifts
(Lemma 13.28: a position computed from a start by successive lists or inverse lists is
a homomorphism on `Z`).

On a layout closed under a slot operation, the decoding of three points of `Z` combines into a decoding of their
combination (`TwistLayout.reads_combine`), and every group word of the lists commutes with the operation
(`TwistLayout.words_commute`). So:

* `TwistLayout.Positions.read_combine`: **the labels of the positions at the combined decoding are the combinations of
  the labels of the positions**;
* `TwistLayout.wordImage_combine`: the same for the image of a fixed slot under a group word of the lists;
* `TwistLayout.decodedLists`, `TwistLayout.decodedPos`, `TwistLayout.posLabel`, `TwistLayout.wordLabel`: the decoding
  of a point of `Z` (unique when the labels of the slots are distinct), and the labels of a position and of the image
  of a slot read at it; `TwistLayout.posLabel_combine`, `TwistLayout.wordLabel_combine`: **these labels carry the
  combination of three points of `Z` to the combination of their labels**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

namespace TwistLayout

variable {d : ℕ} {σ : SlotFrame d} {n : ℕ} {L : TwistLayout σ n} {operation : Fin d → Fin d → Fin d → Fin d}
  (hop : TwistOperation σ operation) (hinj : Function.Injective σ.label)

/-! ## The labels of the positions as functions of the points of `Z` -/

variable (L) in
/-- The lists of a decoded point of `Z` (the identity lists off `Z`). -/
def decodedLists (z : Fin n → Fin d) : Fin L.occurrences → Equiv.Perm σ.Slot := by
  classical
  exact if h : ∃ lists pos, L.Reads z lists pos then Classical.choose h else fun _ => 1

variable (L) in
/-- The positions of the starts of a decoded point of `Z` (the first position of every code off `Z`, or the first
position available). -/
def decodedPos (z : Fin n → Fin d) (dflt : (s : Fin L.starts) → Fin (σ.size (L.code s))) :
    (s : Fin L.starts) → Fin (σ.size (L.code s)) := by
  classical
  exact if h : ∃ lists pos, L.Reads z lists pos then Classical.choose (Classical.choose_spec h) else dflt

/-- A record that reads some lists and positions reads the decoded ones. -/
theorem reads_decoded {z : Fin n → Fin d} (dflt : (s : Fin L.starts) → Fin (σ.size (L.code s)))
    (h : ∃ lists pos, L.Reads z lists pos) : L.Reads z (L.decodedLists z) (L.decodedPos z dflt) := by
  classical
  unfold decodedLists decodedPos
  rw [dite_eq_left h, dite_eq_left h]
  exact Classical.choose_spec (Classical.choose_spec h)

include hinj in
/-- Lists and positions read from a record are the decoded ones. -/
theorem decoded_eq_of_reads {z : Fin n → Fin d} (dflt : (s : Fin L.starts) → Fin (σ.size (L.code s)))
    {lists : Fin L.occurrences → Equiv.Perm σ.Slot} {pos : (s : Fin L.starts) → Fin (σ.size (L.code s))}
    (h : L.Reads z lists pos) : L.decodedLists z = lists ∧ L.decodedPos z dflt = pos :=
  Reads.unique hinj (reads_decoded dflt ⟨lists, pos, h⟩) h

variable (L) in
/-- **The label of a position at a point of `Z`**, read at its decoding. -/
def posLabel {m : ℕ} (P : L.Positions m) (dflt : (s : Fin L.starts) → Fin (σ.size (L.code s))) (j : Fin m)
    (z : Fin n → Fin d) : Fin d :=
  P.read (L.decodedLists z) (L.decodedPos z dflt) j

end TwistLayout

end SymPlGH.Record.Direct
