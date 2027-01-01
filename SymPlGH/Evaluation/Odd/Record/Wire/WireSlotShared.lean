module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPieces
public import SymPlGH.Evaluation.Odd.Record.Wire.WireMapPass
public import SymPlGH.Evaluation.Odd.Record.Wire.WireTermMap
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefix
public import SymPlGH.Evaluation.Odd.Record.LetterAtomReadings
public import SymPlGH.Evaluation.Odd.Record.ReadingAtom
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReach

/-!
# The core verification data on the slot pieces at the wire datum

Lemma 15.17 (the pieces are the reader slots of the letters, each read at its slot),
Lemma 15.17 (the wire letter and its dual adjoined in front of the old letters), Lemma 15.16 (the atom of the scalars
passing the letters, the readings at the atoms below it), Theorem 15.1 (the start at the root and the atom).

At the datum with the wire letters adjoined (`RecordDatum.adjoinWire`), a slot piece of the datum sits over the embedded
letter at the same slot (`RecordDatum.wembSlot`; distinct slot pieces stay distinct: `wembSlot_injective`). On an old
letter, the slot piece selected by the reader slots (`RecordDatum.wireSlotPieceOf`) lies over that letter
(`slotPieceBase_wireSlotPieceOf`). Read at its slot, each slot piece gives the reader of a piece
(`RecordDatum.wireSlotReader`), and the slot pieces carry the core verification data with given spins, parities and
blocks (`RecordDatum.wireSlotShared`): distinct slot pieces sit at distinct slots, and the reader of a piece is the
reader of its letter at its slot. Read in the wire datum, the reader of a letter at a slot is the reader of the
embedded letter at the same slot (`RecordDatum.adjoinWire_map_readerOfSlot`,
`RecordDatum.adjoinWire_map_slotPieceReader`), and a central element passing every letter of the datum passes the
embedded letters (`RecordDatum.letterCentralOn_range_wemb`; for the root `letterCentralOn_root_adjoinWire`). The words
of the spine of a test of the domain at the wire datum are words of embedded letters
(`RecordDatum.spinePrefix_mem_range_wemb`, from `spinePrefix_wembExpr`).

The atom of the scalars passing the letters of a set read as `1` lies below the unit of their algebra
(`WholeLifts.exists_scalarLetterAtom_reads`); with a central idempotent scalar `h` read as `1` it gives the start
`e = h c`, a nonzero self-adjoint central idempotent scalar below both, read as `1` (`WholeLifts.rootAtomCut`). The atom
lies below the incidence of every type above a projection `P` with `e ≤ P` (`WholeLifts.prod_inc_of_scalarLetterAtom`:
minimality in the algebra), and the atoms of the whole lifts below it carry readings with one parity
(`WholeLifts.exists_atomReadings_belowAtom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Bend (castExpr)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters)

/-- **A slot piece of the datum as a slot piece of the wire datum**: the embedded letter at the same slot. -/
def wembSlot (s : R.SlotPiece) : (R.adjoinWire W).SlotPiece := ⟨wemb s.1, s.2⟩

/-- The embedding of slots is injective. -/
theorem wembSlot_injective : Function.Injective (wembSlot W) := by
  intro s t h
  have h1 : wemb s.1 = wemb t.1 := congrArg Sigma.fst h
  exact Sigma.ext (Fin.succ_injective _ (Fin.succ_injective _ h1)) (Sigma.mk.inj_iff.1 h).2

variable (laws' : (R.adjoinWire W).Laws)

/-- **The reader of a slot piece at the wire datum**: the reader of the embedded letter at the slot. -/
def wireSlotReader : (R.adjoinWire W).PieceReaders (wemb ∘ R.slotPieceBase) := fun p =>
  (R.adjoinWire W).readerOfSlot laws' (wembSlot W (R.slotPieceEquiv.symm p))

/-- **The core verification data on the slot pieces at the wire datum** (Lemma 15.17): the slot pieces of the datum
over their embedded letters, each read at its slot, with the given spins, parities and blocks. -/
def wireSlotShared (spin : Fin R.slotPieces → ℕ) (spin_pos : ∀ a, 0 < spin a) (parity : Fin R.slotPieces → ℕ → ZMod 2)
    (blockCount : ℕ) (blockSites : Fin blockCount → List (Fin R.slotPieces))
    (blockCoeff : Fin blockCount → List ℕ → ℂ) :
    VerShared (R.adjoinWire W) laws' where
  pieces := R.slotPieces
  base := wemb ∘ R.slotPieceBase
  spin := spin
  spin_pos := spin_pos
  parity := parity
  reader := wireSlotReader W laws'
  slotOf p := (R.slotPieceEquiv.symm p).2
  slot_injective p p' h _ := by
    have h' : wembSlot W (R.slotPieceEquiv.symm p) = wembSlot W (R.slotPieceEquiv.symm p') := h
    exact R.slotPieceEquiv.symm.injective (wembSlot_injective W h')
  reader_slotOf _ := rfl
  blockCount := blockCount
  blockSites := blockSites
  blockCoeff := blockCoeff

section Reading

variable {W}

/-- **The reader of a letter at a slot is carried** to the reader of the embedded letter at the same slot. -/
theorem adjoinWire_map_readerOfSlot (laws : R.Laws) (hW : W.Laws) (s : R.SlotPiece) :
    adjoinWireMap W [s.1] [s.1] (R.readerOfSlot laws s) =
      (R.adjoinWire W).readerOfSlot (adjoinWire_laws laws hW) (wembSlot W s) := by
  obtain ⟨a, i⟩ := s
  by_cases h : i.val < R.readerCount a
  · have h' : (wembSlot W ⟨a, i⟩).2.val < (R.adjoinWire W).readerCount (wembSlot W ⟨a, i⟩).1 := h
    rw [readerOfSlot, readerOfSlot, dite_eq_left h, dite_eq_left h']
    exact adjoinWire_map_oreader laws hW a ⟨i.val, h⟩
  · have h' : ¬ (wembSlot W ⟨a, i⟩).2.val < (R.adjoinWire W).readerCount (wembSlot W ⟨a, i⟩).1 := h
    rw [readerOfSlot, readerOfSlot, dite_eq_right h, dite_eq_right h']
    exact adjoinWire_map_oid laws hW [a]

/-- **The reader of a slot piece is carried** to the reader of the slot piece at the wire datum. -/
theorem adjoinWire_map_slotPieceReader (laws : R.Laws) (hW : W.Laws) (p : Fin R.slotPieces) :
    adjoinWireMap W [R.slotPieceBase p] [R.slotPieceBase p] (R.slotPieceReader laws p) =
      wireSlotReader W (adjoinWire_laws laws hW) p :=
  adjoinWire_map_readerOfSlot laws hW (R.slotPieceEquiv.symm p)

/-- **A central element passing the embedded letters of the wire datum passes every letter of the datum**: the reading
in `R⁺` is injective. -/
theorem letterCentral_of_range_wemb (laws : R.Laws) (hW : W.Laws) {z : R.Reg → L.K}
    (hz : (R.adjoinWire W).LetterCentralOn (adjoinWire_laws laws hW) (Set.range wemb) z) : R.LetterCentral laws z := by
  refine ⟨hz.1, fun b _ => (adjoinWireMap W [b] [b]).injective ?_⟩
  rw [adjoinWire_map_ocut, adjoinWire_map_rcut laws hW, adjoinWire_map_oid laws hW]
  exact hz.2 _ ⟨b, rfl⟩

end Reading

section Words

variable {W}
/-- **The words of the spine of a cast expression** are those of the expression. -/
theorem spinePrefix_castExpr_fst {R' : RecordDatum L} {u v u' v' : List (Fin R'.letters)} (hu : u = u') (hv : v = v')
    (e : Expr R'.signature u v) (j : ℕ) : (R'.spinePrefix (castExpr hu hv e) j).1 = (R'.spinePrefix e j).1 := by
  subst hu hv
  rfl

/-- **The words of the spine of the image of an expression in the wire datum** are the images of its words. -/
theorem spinePrefix_wembExpr : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (j : ℕ),
    ((R.adjoinWire W).spinePrefix (wembExpr W e) j).1 = (R.spinePrefix e j).1.map wemb
  | _, _, .coupon k, j => by
    show ((R.adjoinWire W).spinePrefix (castExpr (input_wembCoupon W k) (output_wembCoupon W k)
      (.coupon (wembCoupon W k))) j).1 = _
    rw [spinePrefix_castExpr_fst]
    exact input_wembCoupon W k
  | _, _, .id _, _ => rfl
  | _, _, .read _, _ => rfl
  | _, _, .comp _ _, 0 => rfl
  | _, _, .comp _ g, j + 1 => spinePrefix_wembExpr g j
  | _, _, .tensor f g, j => by
    show ((R.adjoinWire W).spinePrefix (castExpr (List.map_append ..).symm (List.map_append ..).symm
      (.tensor (wembExpr W f) (wembExpr W g))) j).1 = _
    rw [spinePrefix_castExpr_fst]
    exact (List.map_append ..).symm

/-- **The words of the spine of a test of the domain at the wire datum are words of embedded letters**: the tree state
and the cap system are images of those of the datum. -/
theorem spinePrefix_mem_range_wemb (laws : R.Laws) (P : Fin R.signature.coupons → Prop)
    {w : List (Fin (R.letters + 2))} {t : Expr (R.adjoinWire W).signature [] w}
    {c : Expr (R.adjoinWire W).signature w []} (hd : WembDom W laws P t c) (j : ℕ) :
    ∀ b ∈ ((R.adjoinWire W).spinePrefix (Expr.comp (Bend.readAll t) c) j).1, b ∈ Set.range wemb := by
  obtain ⟨w₀, t₀, c₀, hw, rfl, rfl, -⟩ := hd
  subst hw
  intro b hb
  have he : Expr.comp (Bend.readAll (castExpr rfl rfl (wembExpr W t₀))) (castExpr rfl rfl (wembExpr W c₀)) =
      wembExpr W (Expr.comp (Bend.readAll t₀) c₀) := by
    show Expr.comp (Bend.readAll (wembExpr W t₀)) (wembExpr W c₀) = Expr.comp (wembExpr W (Bend.readAll t₀)) _
    rw [wembExpr_readAll]
  rw [he, spinePrefix_wembExpr] at hb
  obtain ⟨b₀, -, rfl⟩ := List.mem_map.1 hb
  exact ⟨b₀, rfl⟩


end Words

end RecordDatum

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {ls : Set (Fin R.letters)}

/-- **The atom of the scalars passing the letters of a set read as `1`** (Section 15): below the unit of the
algebra; it need not be available. -/
theorem exists_scalarLetterAtom_reads (hW : W.Laws) (ls : Set (Fin R.letters)) :
    ∃ c, (W.scalarLetterAlgebra hW ls).IsAtom c ∧ ∑ i, R.reading i * c i = 1 := by
  obtain ⟨c, hc, -, hζ⟩ := exists_letterAtom_below laws (W.scalarLetterAlgebra hW ls)
    (W.scalarLetterAlgebra hW ls).unit_mem (R.prod_unit_left' laws R.unit) laws.reading_unit
  exact ⟨c, hc, hζ⟩

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
