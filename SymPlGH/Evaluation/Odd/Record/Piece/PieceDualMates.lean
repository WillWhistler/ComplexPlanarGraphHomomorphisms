module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceDual

/-!
# The dual pieces from the genuine dual readers (Section 15)

See Section 15.

Let the pieces over the letters be the pieces of the reader slots (`pieceAt`) and the pieces of their genuine dual
readers (`mateAt`): the piece `mateAt a j` lies over the dual letter and its reader is the mate of the reader of the
slot `j`. Every letter having readers, every piece is of one of the two kinds. The dual piece of the piece of a slot is
the genuine dual piece of the slot, and the dual piece of a genuine dual piece of the slot `j` of `a` is the piece of
the slot `j` of `a^∨∨ = a` (`dualOfMates`). The reader of the dual piece is the mate of the reader, exactly and at
every component: for a slot piece by the definition of the genuine dual piece, for a genuine dual piece by the
involution of the mates at the readers, `mate_(a^∨)(mate_a Θ) = Θ` (`reader_dualOfMates`). With the spin spaces and
parities of the genuine dual pieces those of their slots, these are the dual pieces of the pieces
(`DualPieceData.ofMates`), with no condition at the components; when no genuine dual piece is a slot piece, the dual
of the dual piece is the piece (`dualOfMates_dualOfMates`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

section Mates

variable {pieces : ℕ} {base : Fin pieces → Fin R.letters} {spin : Fin pieces → ℕ}
  {parity : Fin pieces → ℕ → ZMod 2} {reader : R.PieceReaders base}
  {pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin pieces}
  {mateAt : (a : Fin R.letters) → Fin (R.readerCount a) → Fin pieces}
  (base_pieceAt : ∀ a i, base (pieceAt a i) = a)
  (base_mateAt : ∀ a j, base (mateAt a j) = R.dual a)
  (pieceAt_injective : ∀ a, Function.Injective fun i : Fin (R.readerCount a) => pieceAt a (some i))
  (piece_cover : ∀ p, 0 < R.readerCount (base p) →
    (∃ i, pieceAt (base p) (some i) = p) ∨ ∃ (a : Fin R.letters) (j : Fin (R.readerCount a)), mateAt a j = p)
  (hpos : ∀ a, 0 < R.readerCount a) (hdd : ∀ a, R.dual (R.dual a) = a)

/-- The slot of the doubled dual letter corresponding to a slot of a letter. -/
def ddSlot (hdd : ∀ a, R.dual (R.dual a) = a) (a : Fin R.letters) (j : Fin (R.readerCount a)) :
    Fin (R.readerCount (R.dual (R.dual a))) :=
  Fin.cast (congrArg R.readerCount (hdd a)).symm j

variable (base pieceAt mateAt) in
/-- **The dual piece** (Section 15): the genuine dual piece of the piece of a slot, the piece of the slot of the genuine
dual piece of a slot, and the piece itself otherwise. -/
def dualOfMates (hdd : ∀ a, R.dual (R.dual a) = a) (p : Fin pieces) : Fin pieces :=
  if h : ∃ i, pieceAt (base p) (some i) = p then mateAt (base p) h.choose
  else if h' : ∃ aj : Σ a, Fin (R.readerCount a), mateAt aj.1 aj.2 = p then
    pieceAt (R.dual (R.dual h'.choose.1)) (some (ddSlot hdd h'.choose.1 h'.choose.2))
  else p

include base_pieceAt pieceAt_injective in
/-- The dual of the piece at the slot `i` of `a` is the mate at `i`. -/
theorem dualOfMates_pieceAt (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    dualOfMates base pieceAt mateAt hdd (pieceAt a (some i)) = mateAt a i := by
  have hex : ∃ j, pieceAt (base (pieceAt a (some i))) (some j) = pieceAt a (some i) :=
    ⟨(base_pieceAt a (some i)).symm ▸ i, by
      have : ∀ (a' : Fin R.letters) (e : a = a'), pieceAt a' (some (e ▸ i)) = pieceAt a (some i) := by
        intro a' e; subst e; rfl
      exact this _ (base_pieceAt a (some i)).symm⟩
  have key : ∀ (b : Fin R.letters) (e : b = a) (j : Fin (R.readerCount b)),
      pieceAt b (some j) = pieceAt a (some i) → mateAt b j = mateAt a i := by
    intro b e j hj
    subst e
    rw [pieceAt_injective b hj]
  unfold dualOfMates
  rw [dite_eq_left hex]
  exact key _ (base_pieceAt a (some i)) _ hex.choose_spec

/-- The dual of a mate that is not a piece is the piece at the double-dual slot. -/
theorem dualOfMates_mateAt (a : Fin R.letters) (j : Fin (R.readerCount a))
    (hns : ¬ ∃ i, pieceAt (base (mateAt a j)) (some i) = mateAt a j)
    (hinj : ∀ (a' : Fin R.letters) (j' : Fin (R.readerCount a')),
      mateAt a' j' = mateAt a j → (⟨a', j'⟩ : Σ a, Fin (R.readerCount a)) = ⟨a, j⟩) :
    dualOfMates base pieceAt mateAt hdd (mateAt a j) = pieceAt (R.dual (R.dual a)) (some (ddSlot hdd a j)) := by
  have h' : ∃ aj : Σ a, Fin (R.readerCount a), mateAt aj.1 aj.2 = mateAt a j := ⟨⟨a, j⟩, rfl⟩
  have hc := hinj _ _ h'.choose_spec
  unfold dualOfMates
  rw [dite_eq_right hns, dite_eq_left h']
  have key : ∀ aj : Σ a, Fin (R.readerCount a), aj = ⟨a, j⟩ →
      pieceAt (R.dual (R.dual aj.1)) (some (ddSlot hdd aj.1 aj.2)) =
        pieceAt (R.dual (R.dual a)) (some (ddSlot hdd a j)) := by
    rintro _ rfl
    rfl
  exact key _ hc

include base_pieceAt base_mateAt piece_cover hpos in
/-- The base letter of the dual of a piece is the dual of its base letter. -/
theorem base_dualOfMates (p : Fin pieces) :
    base (dualOfMates base pieceAt mateAt hdd p) = R.dual (base p) := by
  unfold dualOfMates
  split_ifs with h h'
  · rw [base_mateAt]
  · rw [base_pieceAt]
    exact congrArg R.dual ((base_mateAt _ _).symm.trans (congrArg base h'.choose_spec))
  · rcases piece_cover p (hpos _) with ⟨i, hi⟩ | ⟨a, j, hj⟩
    · exact absurd ⟨i, hi⟩ h
    · exact absurd ⟨⟨a, j⟩, hj⟩ h'

/-- A slot of a letter, read at an equal letter. -/
theorem heq_oreader_ddSlot (a : Fin R.letters) (j : Fin (R.readerCount a)) :
    HEq (oreader laws (R.dual (R.dual a)) (ddSlot hdd a j)) (oreader laws a j) := by
  have key : ∀ (b : Fin R.letters) (e : b = a), HEq (oreader laws b (Fin.cast (congrArg R.readerCount e).symm j))
      (oreader laws a j) := by
    intro b e
    subst e
    rfl
  exact key _ (hdd a)

variable (reader_pieceAt : ∀ (a : Fin R.letters) (i : Fin (R.readerCount a)),
    reader (pieceAt a (some i)) =
      ocast R (congrArg (fun x => [x]) (base_pieceAt a (some i))).symm
        (congrArg (fun x => [x]) (base_pieceAt a (some i))).symm (oreader laws a i))
  (reader_mateAt : ∀ (a : Fin R.letters) (j : Fin (R.readerCount a)),
    reader (mateAt a j) =
      ocast R (congrArg (fun x => [x]) (base_mateAt a j)).symm (congrArg (fun x => [x]) (base_mateAt a j)).symm
        (mateLetter laws a (oreader laws a j)))
  (hmm : ∀ (a : Fin R.letters) (j : Fin (R.readerCount a)),
    mateLetter laws (R.dual a) (mateLetter laws a (oreader laws a j)) =
      ocast R (congrArg (fun x => [x]) (hdd a)).symm (congrArg (fun x => [x]) (hdd a)).symm (oreader laws a j))

include reader_pieceAt in
/-- The mate of the reader of the piece of a slot, read on the letter of the slot. -/
theorem heq_mateLetter_reader_pieceAt (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    HEq (mateLetter laws (base (pieceAt a (some i))) (reader (pieceAt a (some i))))
      (mateLetter laws a (oreader laws a i)) := by
  rw [reader_pieceAt, mateLetter_ocast laws (base_pieceAt a (some i)).symm]
  exact heq_ocast _ _ _

include base_pieceAt base_mateAt pieceAt_injective piece_cover hpos reader_pieceAt reader_mateAt hmm in
/-- **The reader of the dual piece is the mate of the reader** (Section 15), exactly. -/
theorem reader_dualOfMates (hinj : ∀ (a a' : Fin R.letters) (j : Fin (R.readerCount a)) (j' : Fin (R.readerCount a')),
      mateAt a j = mateAt a' j' → (⟨a, j⟩ : Σ a, Fin (R.readerCount a)) = ⟨a', j'⟩) (p : Fin pieces) :
    HEq (reader (dualOfMates base pieceAt mateAt hdd p)) (mateLetter laws (base p) (reader p)) := by
  rcases piece_cover p (hpos _) with ⟨i, hi⟩ | ⟨a, j, hj⟩
  · -- a slot piece: its dual piece is the genuine dual piece of the slot
    have key : ∀ (b : Fin R.letters) (q : Fin pieces) (k : Fin (R.readerCount b)), pieceAt b (some k) = q →
        HEq (reader (dualOfMates base pieceAt mateAt hdd q)) (mateLetter laws (base q) (reader q)) := by
      intro b q k hk
      subst hk
      rw [dualOfMates_pieceAt base_pieceAt pieceAt_injective hdd b k, reader_mateAt]
      exact (heq_ocast _ _ _).trans
        (heq_mateLetter_reader_pieceAt laws base_pieceAt reader_pieceAt b k).symm
    exact key _ p i hi
  · subst hj
    by_cases hns : ∃ i, pieceAt (base (mateAt a j)) (some i) = mateAt a j
    · -- a genuine dual piece that is a slot piece
      have key : ∀ (b : Fin R.letters) (k : Fin (R.readerCount b)), pieceAt b (some k) = mateAt a j →
          HEq (reader (dualOfMates base pieceAt mateAt hdd (pieceAt b (some k))))
            (mateLetter laws (base (pieceAt b (some k))) (reader (pieceAt b (some k)))) := by
        intro b k _
        rw [dualOfMates_pieceAt base_pieceAt pieceAt_injective hdd b k, reader_mateAt]
        exact (heq_ocast _ _ _).trans
          (heq_mateLetter_reader_pieceAt laws base_pieceAt reader_pieceAt b k).symm
      obtain ⟨k, hk⟩ := hns
      have e := key _ k hk
      rw [hk] at e
      exact e
    · rw [dualOfMates_mateAt hdd a j hns (fun a' j' h => hinj a' a j' j h), reader_pieceAt, reader_mateAt,
        mateLetter_ocast laws (base_mateAt a j).symm, hmm]
      refine (heq_ocast _ _ _).trans ?_
      refine (heq_oreader_ddSlot laws hdd a j).trans ?_
      refine HEq.symm ?_
      exact (heq_ocast _ _ _).trans (heq_ocast _ _ _)

end Mates

end SymPlGH.Evaluation.Odd.Record
