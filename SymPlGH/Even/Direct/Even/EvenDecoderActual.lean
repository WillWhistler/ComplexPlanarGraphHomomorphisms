module

public import SymPlGH.Even.Direct.DecoderActual
public import SymPlGH.Even.Direct.Even.EvenChartActual
public import SymPlGH.Even.Direct.Even.EvenReplayDecoders

/-!
# The decoders of the even table are actual

Lemma 14.20 (Section 14), Section 14
(Section 14). The straight wire of a shore (the placed identity of its encoder control) gives the
duplication of the strand (`dupGadget_of_wire`), whose bend is the decoder of every bank current
(`decoder_actual_of_dup`); the unit state of the shore is the constant decoder (`unitDecoder_actual`). On a replay
table carrying the coupon table of an even datum the decoders of the bank currents and the constant decoders are
therefore actual at their types (`EvenTableInputs.vacuumDecoder_actualAt`, `unitDecoder_actualAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.Evaluation.Odd.Typed
open scoped BigOperators

section Wire

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {embed : P.field.K →+* ℂ} {I : Type}
  [DecidableEq I]

/-- **The straight wire of a shore** (Theorem 14.1): the placed identity of an encoder control of the shore `s` is a
nonzero scalar exactly on equal colours of the shore. -/
theorem wireGadget_of_control {s : Bool} {colour : I ↪ Fin q ⊕ Fin q}
    (H : CheckerboardEncoderControl R s colour embed) :
    ∃ (G : MarkedRectangularOperator R (fun _ : Fin 1 => s) (fun _ : Fin 1 => s) 0 0) (c : P.field.K), c ≠ 0 ∧
      ∀ y x : Fin 1 → Fin q ⊕ Fin q, G.table y x = if y 0 = x 0 ∧ shoreSide (x 0) = s then c else 0 := by
  refine ⟨H.wire, H.wireScale, H.wireScale.ne_zero, fun y x => ?_⟩
  by_cases typed : shoreSide (x 0) = s ∧ shoreSide (y 0) = s
  · obtain ⟨i, hi⟩ := H.complete (x 0) typed.1
    obtain ⟨j, hj⟩ := H.complete (y 0) typed.2
    have hx : x = singleHostNumbering colour i := funext fun k => by
      rw [Subsingleton.elim k 0]; exact hi.symm
    have hy : y = singleHostNumbering colour j := funext fun k => by
      rw [Subsingleton.elim k 0]; exact hj.symm
    have e := H.readWire j i
    rw [← hx, ← hy] at e
    rw [e]
    by_cases hji : j = i
    · subst hji
      have h : y 0 = x 0 ∧ shoreSide (x 0) = s := ⟨by rw [← hi, ← hj], typed.1⟩
      simp [h]
    · have : ¬ y 0 = x 0 := by rw [← hi, ← hj]; exact fun h => hji (colour.injective h)
      simp [hji, this]
  · rw [table_eq_zero_of_untyped R H.wire x y (fun h => typed ⟨h.1 0, h.2 0⟩)]
    by_cases h : y 0 = x 0 ∧ shoreSide (x 0) = s
    · exact absurd ⟨h.2, h.1 ▸ h.2⟩ typed
    · simp [h]

end Wire

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat)

include DL DR in
omit [Nonempty (Fin q)] in
/-- The duplication of the strand of each shore of the even datum. -/
theorem dup_gadget (s : Bool) :
    ∃ (G : MarkedRectangularOperator D.residuePalette (fun _ : Fin 1 => s)
        (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s)) 0 (Fin.append (0 : Fin 1 → D.residuePalette.PortCurrent) 0))
      (c0 : D.presentation.field.K), c0 ≠ 0 ∧
        ∀ y x, G.table y x = if y 0 = x 0 ∧ y 1 = x 0 ∧ shoreSide (x 0) = s then c0 else 0 := by
  cases s
  · obtain ⟨G, c, hc, hG⟩ := wireGadget_of_control DL.control
    exact dupGadget_of_wire false G c hc hG
  · obtain ⟨G, c, hc, hG⟩ := wireGadget_of_control DR.control
    exact dupGadget_of_wire true G c hc hG

/-- On a replay table carrying the coupon table, a decoder label reads the coupon table. -/
theorem alphabet_coupon_decoder (R : ReplayTable E.K.K) (fit : I.TableFit R) (s : Bool) {l : ℕ}
    (hl : l ∈ R.decoders s) : R.alphabet.coupon l = I.tableCoupon l := by
  rw [R.alphabet_coupon_decoder hl, fit.coupon]

/-- The bank decoder entry is the embedding at the strand colours. -/
theorem bankDecoderEntry_colour (s : Bool) (M : TableBank DL DR s) (a : ℕ) (i : Fin q) :
    bankDecoderEntry E s M [a, i.val] = E.embed (E.bankN s M) a [strandColour s i, strandColour s i] := by
  cases s <;> simp [bankDecoderEntry, i.isLt] <;> rfl

/-- **The decoder of a bank current is actual** (Lemma 14.20): on a replay table carrying the coupon table, the decoder
of the inverse current of the vacuum of `M`, at its type `[(M, true), (A_s, false)]`, is a nonzero multiple of the
compression of the bent duplication of the strand. -/
theorem vacuumDecoder_actualAt (R : ReplayTable E.K.K) (fit : I.TableFit R)
    (hL : R.L = tablePhysicalLabels E.letterCount)
    (hdec : ∀ s, R.decoders s = TableLabel.decoderList (Bank := TableBank DL DR) (St := St) (Cat := Cat) s)
    (s : Bool) (M : TableBank DL DR s) :
    R.ActualAt D.residuePalette E.ι E.fine E.embed E.current
      (labelNumber (.vacuumDecoder s M : TableLabel (TableBank DL DR) St Cat))
      ([], [(E.bankN s M, true), (E.strandLetter s, false)]) := by
  have hlt := bankN_lt (E := E) s M
  have hn : E.bankN s M ≠ R.L.strandL ∧ E.bankN s M ≠ R.L.strandR := by
    rw [hL]; simp only [tablePhysicalLabels]; omega
  have hhost : E.bankN s M ≠ R.L.host := by rw [hL]; simp only [tablePhysicalLabels]; omega
  have hLR : R.L.strandL ≠ R.L.strandR := by rw [hL]; simp [tablePhysicalLabels]
  obtain ⟨G, c, hc, hG⟩ := decoder_actual_of_dup D.residuePalette E.ι R E.fine E.embed E.current (E.bankN s M) s
    (bank_fine (E := E) s M) (bank_current (E := E) s M) hn hLR (dup_gadget (DL := DL) (DR := DR) s)
  have hst : E.strandLetter s = R.L.strand s := (fit.strand s).symm
  have hmem : labelNumber (.vacuumDecoder s M : TableLabel (TableBank DL DR) St Cat) ∈ R.decoders s := by
    rw [hdec s]
    exact (TableLabel.mem_numbersWhere _ _).mpr ⟨.vacuumDecoder s M, by simp [TableLabel.IsDecoder], rfl⟩
  unfold ReplayTable.ActualAt
  rw [hst]
  refine ⟨G, c, hc, fun o i vo vi => ?_⟩
  cases vi
  obtain ⟨a, x, rfl, hx⟩ : ∃ a x, o = [a, x] ∧ x < q := by
    rcases vo with _ | ⟨_, _ | ⟨h2, _ | _⟩⟩
    refine ⟨_, _, rfl, ?_⟩
    rw [← fit.colours]
    cases s <;> simpa [ReplayTable.alphabet, physicalAlphabet, PhysicalLabels.strand] using h2
  rw [I.alphabet_coupon_decoder R fit s hmem]
  change I.tableCoupon _ [] [(E.bankN s M, true), (R.L.strand s, false)] [a, x] [] = _
  rw [labelNumber, I.tableCoupon_number]
  have e : I.tableEntry (.vacuumDecoder s M) [] [(E.bankN s M, true), (R.L.strand s, false)] [a, x] [] =
      bankDecoderEntry E s M [a, x] := by
    rw [I.tableEntry_vacuumDecoder]; simp [hst]
  rw [e, show bankDecoderEntry E s M [a, x] = bankDecoderEntry E s M [a, (⟨x, hx⟩ : Fin q).val] from rfl,
    bankDecoderEntry_colour, hG a ⟨x, hx⟩]

/-- **The constant decoder is actual** (Section 14): on a replay table carrying the coupon table, the constant
decoder at its type `[A_s]` is a nonzero multiple of the compression of the unit state of the strand. -/
theorem unitDecoder_actualAt (R : ReplayTable E.K.K) (fit : I.TableFit R)
    (hL : R.L = tablePhysicalLabels E.letterCount)
    (hdec : ∀ s, R.decoders s = TableLabel.decoderList (Bank := TableBank DL DR) (St := St) (Cat := Cat) s)
    (s : Bool) :
    R.ActualAt D.residuePalette E.ι E.fine E.embed E.current
      (labelNumber (.unitDecoder s : TableLabel (TableBank DL DR) St Cat)) ([], [(E.strandLetter s, false)]) := by
  have hLR : R.L.strandL ≠ R.L.strandR := by rw [hL]; simp [tablePhysicalLabels]
  obtain ⟨G, c, hc, hG⟩ := unitDecoder_actual D.residuePalette E.ι R E.fine E.embed E.current s hLR
  have hst : E.strandLetter s = R.L.strand s := (fit.strand s).symm
  have hmem : labelNumber (.unitDecoder s : TableLabel (TableBank DL DR) St Cat) ∈ R.decoders s := by
    rw [hdec s]
    exact (TableLabel.mem_numbersWhere _ _).mpr ⟨.unitDecoder s, by simp [TableLabel.IsDecoder], rfl⟩
  unfold ReplayTable.ActualAt
  rw [hst]
  refine ⟨G, c, hc, fun o i vo vi => ?_⟩
  cases vi
  obtain ⟨x, rfl, hx⟩ : ∃ x, o = [x] ∧ x < q := by
    rcases vo with _ | ⟨h1, _ | _⟩
    refine ⟨_, rfl, ?_⟩
    rw [← fit.colours]
    cases s <;> simpa [ReplayTable.alphabet, physicalAlphabet, PhysicalLabels.strand] using h1
  rw [I.alphabet_coupon_decoder R fit s hmem]
  change I.tableCoupon _ [] [(R.L.strand s, false)] [x] [] = _
  rw [labelNumber, I.tableCoupon_number]
  have e : I.tableEntry (.unitDecoder s) [] [(R.L.strand s, false)] [x] [] = 1 := by
    rw [I.tableEntry_unitDecoder]; simp [hst]
  rw [e]
  exact hG ⟨x, hx⟩

end EvenTableInputs

end SymPlGH.Record.Direct
