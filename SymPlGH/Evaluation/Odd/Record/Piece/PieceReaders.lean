module

public import SymPlGH.Evaluation.Odd.Record.Verification
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.Consistency
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCasts
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutProduct
public import SymPlGH.Evaluation.Odd.Record.VerificationPieces

/-!
# The projections onto the pieces are the readers

See Lemma 15.17.

The verification data identify the projection onto the piece at reader slot `i` of a letter with
the reader `Θ_i`, cut by `e` (`VerificationData.pieceProj_reader`). The readers are orthogonal
projections summing to the identity (`RecordDatum.Laws.reader_orth`, `reader_sum`); so are the
projections onto the pieces over a letter.

* `ocut_oreader_mul`, `sum_ocut_oreader`: the cut readers of a letter are orthogonal idempotents
  summing to the cut identity.
* `VerificationData.pieceProjAt`: the projection onto the piece at a slot, on the word of its letter.
* `VerificationData.pieceProjAt_mul`, `VerificationData.sum_pieceProjAt`: the slot form.
* `VerificationData.pieceProj_orth`, `VerificationData.pieceProj_sum`: the piece form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The readers of a letter are orthogonal idempotents on the word of the letter. -/
theorem wordReader_mul (laws : R.Laws) (a : Fin R.letters) (i j : Fin (R.readerCount a)) :
    R.wordReader a i * R.wordReader a j = if i = j then R.wordReader a i else 0 := by
  unfold wordReader
  rw [Matrix.submatrix_mul_equiv, laws.reader_orth]
  split_ifs <;> simp

/-- The opened readers are bimodule maps on the left: left-linear, and their value at the unit
commutes with left multiplication. -/
theorem leftComm_oreader (a : Fin R.letters) (i : Fin (R.readerCount a)) (x : R.Reg → L.K) :
    (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim [a]) (WordIdx R.letterDim [a]) L.K)) *
      atUnit (R.regAlgebra laws) (oreader laws a i) =
    atUnit (R.regAlgebra laws) (oreader laws a i) * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim [a]) (WordIdx R.letterDim [a]) L.K)) := by
  rw [oreader, atUnit_leftExtend]
  have h := R.wordReader_twisted laws a i x
  rw [laws.slotAction_one, Matrix.one_mulVec] at h
  exact h.symm

variable {z : R.Reg → L.K}

/-- A letter without readers has no coordinates (`RecordDatum.Laws.reader_sum`). -/
theorem isEmpty_of_readerCount (laws : R.Laws) (a : Fin R.letters) (h : R.readerCount a = 0) :
    IsEmpty (R.Reg × WordIdx R.letterDim [a]) := by
  refine ⟨fun x => ?_⟩
  have hs : ∑ i, R.reader a i = 0 := by
    refine Finset.sum_eq_zero fun i _ => absurd i.2 ?_
    have h' : (R.readerSys a).n = 0 := h
    omega
  rw [laws.reader_sum] at hs
  have := congrFun (congrFun hs (x.1, x.2.1)) (x.1, x.2.1)
  simp at this

/-! ### The reader slots of the pieces at the reader slots -/

section SlotOf

variable {p : ℕ} {base : Fin p → Fin R.letters} {pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin p}
  (base_pieceAt : ∀ a i, base (pieceAt a i) = a)
  (bij : ∀ a, 0 < R.readerCount a → Function.Bijective fun i : Fin (R.readerCount a) =>
    (⟨pieceAt a (some i), base_pieceAt a (some i)⟩ : {q : Fin p // base q = a}))

open Classical in
/-- **The reader slot of a piece**, from the pieces at the reader slots (Lemma 15.17): the slot whose piece it is, the
one slot of a letter without readers. -/
noncomputable def slotOfPieceAt (q : Fin p) : Fin (max 1 (R.readerCount (base q))) :=
  if h : 0 < R.readerCount (base q) then Fin.castLE (le_max_right _ _) (Classical.choose ((bij (base q) h).2 ⟨q, rfl⟩))
  else ⟨0, lt_max_of_lt_left Nat.one_pos⟩

/-- Every piece whose base letter has readers is the piece at a slot of its base, and that slot is
its slot index. -/
theorem pieceAt_slotOfPieceAt (q : Fin p) (h : 0 < R.readerCount (base q)) :
    ∃ i : Fin (R.readerCount (base q)), pieceAt (base q) (some i) = q ∧
      slotOfPieceAt base_pieceAt bij q = Fin.castLE (le_max_right _ _) i := by
  refine ⟨Classical.choose ((bij (base q) h).2 ⟨q, rfl⟩),
    congrArg Subtype.val (Classical.choose_spec ((bij (base q) h).2 ⟨q, rfl⟩)), ?_⟩
  unfold slotOfPieceAt
  split_ifs
  rfl

/-- The piece at the reader slot of a piece is the piece. -/
theorem pieceAt_slotOfPieceAt_val (q : Fin p) (h : 0 < R.readerCount (base q)) :
    pieceAt (base q) (some ⟨(slotOfPieceAt base_pieceAt bij q).val,
      lt_of_lt_of_eq (slotOfPieceAt base_pieceAt bij q).isLt (max_eq_right h)⟩) = q := by
  obtain ⟨i, hi, hs⟩ := pieceAt_slotOfPieceAt base_pieceAt bij q h
  have e : (⟨(slotOfPieceAt base_pieceAt bij q).val,
      lt_of_lt_of_eq (slotOfPieceAt base_pieceAt bij q).isLt (max_eq_right h)⟩ :
        Fin (R.readerCount (base q))) = i := by
    ext
    rw [hs]
    rfl
  rw [e, hi]

/-- Distinct pieces over a letter with readers have distinct slots. -/
theorem slotOfPieceAt_injective (q q' : Fin p)
    (he : (⟨base q, slotOfPieceAt base_pieceAt bij q⟩ : R.SlotPiece) = ⟨base q', slotOfPieceAt base_pieceAt bij q'⟩)
    (h : 0 < R.readerCount (base q)) : q = q' := by
  obtain ⟨hb, hs⟩ := Sigma.mk.inj_iff.mp he
  have h' : 0 < R.readerCount (base q') := hb ▸ h
  obtain ⟨i, hi, hqi⟩ := pieceAt_slotOfPieceAt base_pieceAt bij q h
  obtain ⟨j, hj, hqj⟩ := pieceAt_slotOfPieceAt base_pieceAt bij q' h'
  rw [← hi, ← hj]
  have key : ∀ (a b : Fin R.letters) (hab : a = b) (i : Fin (R.readerCount a)) (j : Fin (R.readerCount b)),
      HEq (Fin.castLE (le_max_right 1 (R.readerCount a)) i) (Fin.castLE (le_max_right 1 (R.readerCount b)) j) →
        HEq (pieceAt a (some i)) (pieceAt b (some j)) := by
    rintro a b rfl i j hij
    have := Fin.castLE_injective _ (eq_of_heq hij)
    rw [this]
  exact eq_of_heq (key _ _ hb i j (hqi ▸ hqj ▸ hs))

/-- The reader of a piece is the reader of its letter at its slot. -/
theorem reader_slotOfPieceAt (laws : R.Laws) {rd : ∀ q : Fin p, R.OMap [base q] [base q]}
    (rd_pieceAt : ∀ (a : Fin R.letters) (i : Fin (R.readerCount a)), rd (pieceAt a (some i)) =
      ocast R (congrArg (fun x => [x]) (base_pieceAt a (some i))).symm
        (congrArg (fun x => [x]) (base_pieceAt a (some i))).symm (oreader laws a i)) (q : Fin p) :
    rd q = R.readerOfSlot laws ⟨base q, slotOfPieceAt base_pieceAt bij q⟩ := by
  by_cases h : 0 < R.readerCount (base q)
  · obtain ⟨i, hi, hqi⟩ := pieceAt_slotOfPieceAt base_pieceAt bij q h
    have h1 : HEq (rd q) (rd (pieceAt (base q) (some i))) := by rw [hi]
    have e1 : HEq (rd q) (oreader laws (base q) i) :=
      h1.trans ((heq_of_eq (rd_pieceAt (base q) i)).trans (heq_ocast _ _ _))
    rw [eq_of_heq e1, hqi]
    unfold readerOfSlot
    split_ifs with hlt
    · rfl
    · exact absurd i.isLt hlt
  · ext x
    exact ((isEmpty_of_readerCount laws (base q) (Nat.eq_zero_of_not_pos h)).false x).elim

end SlotOf

end RecordDatum

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

namespace VerSlots

open RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerSlots R laws)

/-- The slot of a piece over a letter. -/
theorem exists_slot (b : Fin R.letters) (hb : 0 < R.readerCount b) (q : {p : Fin V.pieces // V.base p = b}) :
    ∃ i, (⟨V.pieceAt b (some i), V.base_pieceAt b (some i)⟩ : {p : Fin V.pieces // V.base p = b}) = q :=
  (V.pieceAt_bijective b hb).2 q

end VerSlots

namespace VerificationData

open RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
