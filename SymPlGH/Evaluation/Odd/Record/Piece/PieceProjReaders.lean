module

public import SymPlGH.Evaluation.Odd.Record.InsertReaders
public import SymPlGH.Evaluation.Odd.Record.BendingDensityCap

/-!
# The projection onto a word of pieces as a product of readers

Lemma 15.17 (the action of the point is the orthogonal projection; the projection onto the selected word is the product
of the projections of its letters; the cut by the component `e` passes the letters).

The value at the unit of the projection onto a word of pieces `U` is the cut by `e` times the product
of the readers at the positions of `U`, each at the reader slot of its piece (`slotOf`, `pieceSlots`,
`atUnit_pieceProj`). The slot of the piece moved by a slot permutation `g` is the slot moved by `g`
(`slotOf_moved`). A state `X` twisted by `g` and right-linear, inserted after the letters of `Wl`,
moves the selecting readers of `Wl` to those of the moved pieces and keeps those of `Wr`
(`growOp_pieceReaders`); so the product of the selecting readers of `Wl' Um Wr` after the insertion is
the product of the readers of `Um` after the insertion applied to the product of the selecting
readers of `Wl Wr` (`pieceReaders_growOp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Kron

variable {T T' W Y : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']
  [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]

omit [Fintype T] [Fintype T'] in
/-- Reindexing `M ⊗ 1` along an equivalence of the second factor gives `M ⊗ 1`. -/
theorem kronOne_submatrix (M : Matrix R.Reg R.Reg L.K) (e : T' ≃ T) :
    (M ⊗ₖ (1 : Matrix T T L.K)).submatrix (Equiv.prodCongr (Equiv.refl _) e)
        (Equiv.prodCongr (Equiv.refl _) e) = M ⊗ₖ (1 : Matrix T' T' L.K) := by
  ext ⟨r, t⟩ ⟨r', t'⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, e.apply_eq_iff_eq]

omit [Fintype T] [Fintype T'] [DecidableEq T'] [Fintype W] [Fintype Y] [DecidableEq Y] in
/-- Extending `M ⊗ 1` to the right gives `M ⊗ 1` on the larger factor. -/
theorem extendRight_kronOne (M : Matrix R.Reg R.Reg L.K) :
    R.extendRight (M ⊗ₖ (1 : Matrix T T L.K)) W = M ⊗ₖ (1 : Matrix (T × W) (T × W) L.K) := by
  ext ⟨r, v, w⟩ ⟨b, y, w'⟩
  simp only [extendRight, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    Prod.mk.injEq]
  by_cases h1 : v = y <;> by_cases h2 : w = w' <;> simp [h1, h2]

omit [Fintype T] [Fintype T'] in
/-- The inverse first-factor passage undoes the passage. -/
theorem passFirstInv_mul_passFirst (P : RefPassage R.Reg Y L.K) :
    passFirstInv P W * passFirst P W = 1 := by
  have e : (Y × (R.Reg × W)) ≃ (R.Reg × (Y × W)) :=
    { toFun := fun p => (p.2.1, (p.1, p.2.2)), invFun := fun p => (p.2.1, (p.1, p.2.2)),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact (Matrix.mul_eq_one_comm_of_equiv e).mp (passFirst_mul_inv P)

omit [Fintype T] [Fintype T'] in
/-- **The loop of a map on `R` intertwined by the passage is the map itself.** -/
theorem loopMap_kronOne (P : RefPassage R.Reg Y L.K) (M : Matrix R.Reg R.Reg L.K)
    (hP : R.SlotComm P M) :
    R.loopMap P (M ⊗ₖ (1 : Matrix W W L.K)) = M ⊗ₖ (1 : Matrix (Y × W) (Y × W) L.K) := by
  have h1 : passFirst P W * (M ⊗ₖ (1 : Matrix (Y × W) (Y × W) L.K)) =
      kronFirst ((1 : Matrix Y Y L.K) ⊗ₖ M) W * passFirst P W :=
    passFirst_mul_kron P M _ hP
  have h2 : kronFirst ((1 : Matrix Y Y L.K) ⊗ₖ M) W = onSecond Y (M ⊗ₖ (1 : Matrix W W L.K)) := by
    ext ⟨y, s, w⟩ ⟨y', s', w'⟩
    simp only [kronFirst, onSecond, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases hy : y = y' <;> by_cases hw : w = w' <;> simp [hy, hw]
  rw [loopMap, Matrix.mul_assoc, ← h2, ← h1, ← Matrix.mul_assoc, passFirstInv_mul_passFirst,
    Matrix.one_mul]

end Kron

end RecordDatum

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

namespace VerShared

open RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- The reader slot of a piece over a letter with readers is a reader slot of the letter. -/
theorem slotOf_lt (p : Fin V.pieces) (h : 0 < R.readerCount (V.base p)) :
    ((V.slotOf p : ℕ)) < R.readerCount (V.base p) :=
  lt_of_lt_of_eq (V.slotOf p).isLt (max_eq_right h)

/-- The positions of a word of pieces with the reader slots of their pieces. -/
def pieceSlots : List (Fin V.pieces) → List (ℕ × ℕ)
  | [] => []
  | p :: U => (0, (V.slotOf p : ℕ)) :: (pieceSlots U).map fun x => (1 + x.1, x.2)

end VerShared

namespace VerificationData

open RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The selection of positions on `b :: w` is the selection shifted past the head, reindexed. -/
theorem selL_shift (b : Fin R.letters) (w : List (Fin R.letters)) : ∀ ps : List (ℕ × ℕ),
    R.selL laws ([b] ++ w) (ps.map fun x => (1 + x.1, x.2)) =
      (R.loopMap (wordPassage (R.refPassage laws) [b]) (R.selL laws w ps)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim [b] w))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim [b] w))
  | [] => by
    rw [List.map_nil, R.selL_nil, R.selL_nil, R.loopMap_one, Matrix.submatrix_one_equiv]
  | p :: ps => by
    have hp := R.posReader_append_right laws [b] w p.1 p.2
    simp only [List.length_singleton] at hp
    rw [List.map_cons, R.selL_cons, R.selL_cons, selL_shift b w ps, hp,
      Matrix.submatrix_mul_equiv, R.loopMap_mul]

/-- The positional reader at the head of `b :: w` is the reader of `b` tensored with the identity,
reindexed. -/
theorem posReader_head (b : Fin R.letters) (w : List (Fin R.letters)) (i : ℕ)
    (hi : i < R.readerCount b) :
    R.posReader laws ([b] ++ w) 0 i =
      (R.extendRight (atUnit (R.regAlgebra laws) (oreader laws b ⟨i, hi⟩)) (WordIdx R.letterDim w)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim [b] w))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim [b] w)) := by
  rw [R.posReader_append_left laws [b] w 0 i (by simp), atUnit_oreader laws,
    R.posReader_zero_of_lt laws b [] hi]
  congr 2
  ext ⟨r, y, ⟨⟩⟩ ⟨r', y', ⟨⟩⟩
  simp [extendRight, wordReader]

end VerificationData

namespace VerSlots

open RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerSlots R laws)

/-- The pieces at slots transported along an equality of letters agree. -/
theorem pieceAt_cast {a a' : Fin R.letters} (e : a = a') (j : Fin (R.readerCount a')) :
    V.pieceAt a (some (Fin.cast (congrArg R.readerCount e.symm) j)) = V.pieceAt a' (some j) := by
  subst e
  rfl

/-- **The reader slot of a piece is the slot it is read at.** -/
theorem slotOf_of_pieceAt (p : Fin V.pieces) (a : Fin R.letters) (j : Fin (R.readerCount a))
    (h : V.pieceAt a (some j) = p) : (V.slotOf p : ℕ) = j.val := by
  have hb : V.base p = a := h ▸ V.base_pieceAt a (some j)
  have hpos : 0 < R.readerCount (V.base p) := by rw [hb]; exact j.pos
  have h1 := V.pieceAt_slotOf p hpos
  have h2 : V.pieceAt (V.base p) (some (Fin.cast (congrArg R.readerCount hb.symm) j)) = p := by
    rw [V.pieceAt_cast hb j, h]
  have hinj := (V.pieceAt_bijective (V.base p) hpos).1
    (a₁ := ⟨(V.slotOf p : ℕ), V.slotOf_lt p hpos⟩) (a₂ := Fin.cast (congrArg R.readerCount hb.symm) j)
    (Subtype.ext (h1.trans h2.symm))
  exact congrArg Fin.val hinj

end VerSlots

namespace VerificationData
open VerShared (pieceSlots slotOf)

open RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

namespace VerShared

open RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
open VerificationData (posReader_head selL_shift)

/-- **The readers of a word of pieces are the product of its selecting readers** (Lemma 15.17). -/
theorem atUnit_readerWord : ∀ U : List (Fin V.pieces),
    atUnit (R.regAlgebra laws) (readerWord laws V.reader U) =
      R.selL laws (U.map V.base) (V.pieceSlots U)
  | [] => by
    show atUnit (R.regAlgebra laws) (oid laws []) = _
    rw [atUnit_oid laws]
    rfl
  | p :: U => by
    show atUnit (R.regAlgebra laws) (otensor laws (V.reader p) (readerWord laws V.reader U)) = _
    by_cases hpos : 0 < R.readerCount (V.base p)
    · rw [atUnit_otensor laws, R.tensorConj_eq_loop laws,
        V.reader_eq_oreader_slotIdx p hpos, VerShared.slotIdx, atUnit_readerWord U]
      simp only [pieceSlots]
      rw [R.selL_cons]
      erw [posReader_head (laws := laws) (V.base p) (U.map V.base) (V.slotOf p) (V.slotOf_lt p hpos),
        selL_shift (laws := laws) (V.base p) (U.map V.base) (V.pieceSlots U), Matrix.submatrix_mul_equiv]
    · have := isEmpty_of_readerCount laws (V.base p) (Nat.eq_zero_of_not_pos hpos)
      ext x
      exact (IsEmpty.false ((x.1, (x.2.1, ())) : R.Reg × WordIdx R.letterDim [V.base p])).elim

end VerShared

namespace VerificationData
open VerShared (pieceSlots)

open RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
