module

public import SymPlGH.Even.Direct.Even.EvenIslandCandidates
public import SymPlGH.Even.Direct.CopyRange
public import SymPlGH.Even.Direct.Even.EvenDecoderActual
public import SymPlGH.Even.Direct.Even.EvenChartActual
public import SymPlGH.Even.Direct.ShoreUnitState

/-!
# The inputs of the island candidates of an even datum

Lemmas 14.20 and 14.22. On the replay table of an even datum:
every old letter is actual (`replayTable_actualLetter`); with the straight wires of the two shores the
coordinates of the table with the strands hold (`replayTable_railCoords`); COPY of each strand is placed
(`replayTable_copyRange`); the vacuum and unit decoders are placed at their types and vanish elsewhere, and so do the
field decoders when they are actual (`replayTable_decoderRange`); the bank of each shore is nonempty. Hence the
equality candidate of every island exists in the bank (`replayTable_islandCandidates_of_fields`), the field decoders
being the one input (`FieldDecodersActual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle
open scoped BigOperators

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

/-- **Every old letter of the replay table is actual** (Theorem 14.1). -/
theorem replayTable_actualLetter (FD : I.FieldDecoderSquares) (typing : RouteTyping) (x : ℕ)
    (hx : x ∈ (I.replayTable FD typing).oldLetters) :
    ActualLetter D.residuePalette E.ι (I.replayTable FD typing) E.fine E.embed E.current x := by
  have fit := I.replayTable_fit FD typing
  obtain ⟨k, rfl⟩ := (E.mem_oldLetters x).mp hx
  exact (E.tableLetter k).actualLetter (I.replayTable FD typing) E.fine E.embed E.current _
    (by rw [fit.dim]; exact E.dim_index _) (E.fine_index _) rfl (E.current_index _)
    (fun s' o j i a b => by rw [fit.pass]; exact congrFun (congrFun (congrFun (congrFun
      (E.pass_index s' k o) j) i) a) b)

include DL DR in
omit [Nonempty (Fin q)] [∀ s, Fintype (St s)] [Fintype Cat] in
/-- The straight wire of each shore of the even datum (Theorem 14.1). -/
theorem strandWire (s : Bool) :
    ∃ (G : MarkedRectangularOperator D.residuePalette (fun _ : Fin 1 => s) (fun _ : Fin 1 => s) 0 0)
      (c : D.presentation.field.K), c ≠ 0 ∧
      ∀ y x : Fin 1 → Fin q ⊕ Fin q, G.table y x = if y 0 = x 0 ∧ shoreSide (x 0) = s then c else 0 := by
  cases s
  · exact wireGadget_of_control DL.control
  · exact wireGadget_of_control DR.control

/-- The two strand letters of the replay table are distinct. -/
theorem replayTable_strandsApart (FD : I.FieldDecoderSquares) (typing : RouteTyping) :
    (I.replayTable FD typing).L.strandL ≠ (I.replayTable FD typing).L.strandR := by
  simp [replayTable, tablePhysicalLabels]

/-- **The coordinates of the replay table with its strands** (Theorem 14.1). -/
theorem replayTable_railCoords (FD : I.FieldDecoderSquares) (typing : RouteTyping) :
    RailCoords D.residuePalette E.ι (I.replayTable FD typing) E.fine E.embed E.current
      ((I.replayTable FD typing).oldLetters ++ [(I.replayTable FD typing).L.strandL,
        (I.replayTable FD typing).L.strandR]) :=
  railCoords_of_actual (I.replayTable_strandsApart FD typing) rfl (I.replayTable_actualLetter FD typing)
    (strandWire (DL := DL) (DR := DR))

/-- **COPY of each strand of the replay table is placed on the ranges** (Theorem 14.1). -/
theorem replayTable_copyRange (FD : I.FieldDecoderSquares) (typing : RouteTyping) (s : Bool) (n : ℕ) :
    RangeMap D.residuePalette E.ι (tableRailFine (I.replayTable FD typing).L E.fine)
      (tableRailEmbed (I.replayTable FD typing).L E.embed)
      (tableRailCurrent D.residuePalette (I.replayTable FD typing).L E.current) (I.replayTable FD typing).alphabet.dim
      [] (List.replicate n ((I.replayTable FD typing).L.strand s, true))
      ((I.replayTable FD typing).alphabet.coupon (I.replayTable FD typing).L.copy []
        (List.replicate n ((I.replayTable FD typing).L.strand s, true))) :=
  copyRange (I.replayTable_strandsApart FD typing) rfl s (shoreUnitGadget D.residuePalette s)
    (dup_gadget (DL := DL) (DR := DR) s) _ (I.replayTable_railCoords FD typing) n

/-- **The field decoders are actual at their types** (Lemmas 14.13 and 14.21): the one input of the
island candidates. -/
def FieldDecodersActual (FD : I.FieldDecoderSquares) (typing : RouteTyping) : Prop :=
  ∀ s (m : St s), (I.replayTable FD typing).ActualAt D.residuePalette E.ι E.fine E.embed E.current
    (labelNumber (.fieldDecoder s m : TableLabel (TableBank DL DR) St Cat))
    ([], I.fieldWord s m ++ [(E.strandLetter s, false)])

/-- **Every decoder of the replay table is placed at the input word of a graft or vanishes there** (Lemma 14.20). -/
theorem replayTable_decoderRange (FD : I.FieldDecoderSquares) (typing : RouteTyping)
    (hfield : I.FieldDecodersActual FD typing) (s : Bool) (l : ℕ) (hl : l ∈ (I.replayTable FD typing).decoders s)
    (Z : Word) (hZ : ∀ a ∈ Z, a.1 ∈ (I.replayTable FD typing).oldLetters) :
    RangeMap D.residuePalette E.ι (tableRailFine (I.replayTable FD typing).L E.fine)
        (tableRailEmbed (I.replayTable FD typing).L E.embed)
        (tableRailCurrent D.residuePalette (I.replayTable FD typing).L E.current) (I.replayTable FD typing).alphabet.dim
        [] (Z ++ [((I.replayTable FD typing).L.strand s, false)])
        ((I.replayTable FD typing).alphabet.coupon l [] (Z ++ [((I.replayTable FD typing).L.strand s, false)])) ∨
      ∀ o, (I.replayTable FD typing).old.coupon l [] (Z ++ [((I.replayTable FD typing).L.strand s, false)]) o [] = 0 := by
  have fit := I.replayTable_fit FD typing
  have hc := I.replayTable_railCoords FD typing
  have hst : (I.replayTable FD typing).L.strand s = E.strandLetter s := fit.strand s
  have lV : ∀ a ∈ Z ++ [((I.replayTable FD typing).L.strand s, false)],
      a.1 ∈ (I.replayTable FD typing).oldLetters ++ [(I.replayTable FD typing).L.strandL,
        (I.replayTable FD typing).L.strandR] := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact List.mem_append_left _ (hZ a h)
    · rw [List.mem_singleton.mp h]; exact hc.strand s
  change l ∈ TableLabel.decoderList (Bank := TableBank DL DR) (St := St) (Cat := Cat) s at hl
  obtain ⟨x, hx, rfl⟩ := (TableLabel.mem_numbersWhere _ _).mp hl
  have entry : ∀ o, (I.replayTable FD typing).old.coupon (TableLabel.number x) []
      (Z ++ [((I.replayTable FD typing).L.strand s, false)]) o [] =
      I.tableEntry x [] (Z ++ [(E.strandLetter s, false)]) o [] := by
    intro o
    rw [fit.coupon, I.tableCoupon_number, hst]
  rcases x with ⟨s', M⟩ | _ | _ | _ | ⟨s', m⟩ | ⟨s', M⟩ | s' | _ | _
  all_goals simp only [TableLabel.IsDecoder, Bool.false_eq_true, beq_iff_eq] at hx
  · -- field decoder
    subst hx
    by_cases hZf : Z = I.fieldWord s' m
    · subst hZf
      left
      rw [hst]
      exact (hfield s' m).rangeMap hc (by simp) (by rw [← hst]; exact lV)
    · right
      intro o
      rw [entry]
      simp [tableEntry, hZf]
  · -- vacuum decoder
    subst hx
    by_cases hZv : Z = [(E.bankN s' M, true)]
    · subst hZv
      left
      rw [hst]
      exact (I.vacuumDecoder_actualAt _ fit rfl (fun _ => rfl) s' M).rangeMap hc (by simp)
        (by rw [← hst]; exact lV)
    · right
      intro o
      rw [entry]
      have : ¬ Z ++ [(E.strandLetter s', false)] = [(E.bankN s' M, true), (E.strandLetter s', false)] := by
        intro e
        exact hZv (List.append_cancel_right (by simpa using e))
      simp [tableEntry, this]
  · -- unit decoder
    subst hx
    by_cases hZu : Z = []
    · subst hZu
      left
      rw [hst]
      exact (I.unitDecoder_actualAt _ fit rfl (fun _ => rfl) s').rangeMap hc (by simp)
        (by rw [← hst]; exact lV)
    · right
      intro o
      rw [entry]
      have : ¬ Z ++ [(E.strandLetter s', false)] = [(E.strandLetter s', false)] := by
        intro e
        exact hZu (by simpa using e)
      simp [tableEntry, this]

/-- **The equality candidate of every island of the replay table exists in the bank** (Lemmas 14.13, 14.20 and 14.22),
when the field decoders are actual. -/
theorem replayTable_islandCandidates_of_fields (FD : I.FieldDecoderSquares) (typing : RouteTyping)
    (X : (I.replayTable FD typing).FoldedExtraction)
    (letter : ∀ s (M : TableBank DL DR s),
      X.vacLetter (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) = E.bankN s M)
    (hfield : I.FieldDecodersActual FD typing) (s : Bool) :
    (I.replayTable FD typing).IslandCandidates X s (I.replayTable_islandCompletion FD typing X letter s) :=
  I.replayTable_islandCandidates FD typing X letter (I.replayTable_railCoords FD typing)
    (fun x hx => List.mem_append_left _ hx) (I.replayTable_copyRange FD typing)
    (I.replayTable_decoderRange FD typing hfield)
    (fun s => by cases s; exacts [⟨DL.identityBankLabel⟩, ⟨DR.identityBankLabel⟩]) s

end EvenTableInputs

end SymPlGH.Record.Direct
