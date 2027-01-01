module

public import SymPlGH.Even.Direct.IslandGramPlaced
public import SymPlGH.Even.Direct.Even.EvenIslandInputs

/-!
# The ray table of the island messages of an even datum

Lemma 14.22 (finiteness and cost: the passage of each letter used here is actual by Lemma 14.21. The
construction uses only passages of strands, so finite type gives finitely
many rays), Lemma 14.20. On the replay table of an even datum the messages of the placed branches
are a family for the ray table of each shore (`replayTable_rayFamily`): the letters and their crossings are placed
(`replayTable_railCoords`), the unit and the duplication of each strand are placed, the decoders are placed at their
types and vanish elsewhere when the field decoders are actual (`replayTable_decoderRange`), and the mirror of the shore
`L` gives the placed adjoints (`EvenTableLetters.placed_adjoints`). Every decoder reads one input word, its type word, and has the
symbol of zero on every other word (`replayTable_decoderRay_offType`).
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

/-- **The placed maps of an even datum have placed adjoints**: the mirror placement of the shore `L` with its
conjugate labels. -/
theorem EvenTableLetters.placed_adjoints (E : EvenTableLetters D DL DR C) : PlacedAdjoints D.residuePalette E.ι :=
  placedAdjoints_of_mirror E.K.complexEmbedding_injective E.star_emb E.ι_emb DL.control.mirror DL.control.edge
    DL.control.left DL.control.right

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat)

/-- **The messages of the placed branches of the replay table are a family for the ray table of each shore**
(Lemma 14.22), when the field decoders are actual and FRT holds for the palette of the datum. -/
theorem replayTable_rayFamily [DecidableEq E.K.K] (FD : I.FieldDecoderSquares) (typing : RouteTyping)
    (hfield : I.FieldDecodersActual FD typing)
    (finite : ∀ (n : ℕ) (w : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette w).Finite) (s : Bool) :
    (I.replayTable FD typing).RayFamily s
      ((I.replayTable FD typing).placedGrams D.residuePalette E.ι E.fine E.embed E.current s) :=
  ReplayTable.rayFamily_placed (I.replayTable_railCoords FD typing) (fun _ hx => List.mem_append_left _ hx) rfl s
    (shoreUnitGadget D.residuePalette s) (dup_gadget (DL := DL) (DR := DR) s) E.placed_adjoints finite
    (fun dec hd Z hZ => I.replayTable_decoderRange FD typing hfield s dec hd Z hZ)

/-- **Every decoder of the replay table vanishes off its type word** (Theorem 14.1: every coupon is fixed at one type):
the field decoder off the word of its vertex state, the decoder of a vacuum off its bank letter, the constant decoder
off the empty word. -/
theorem replayTable_decoder_offType (FD : I.FieldDecoderSquares) (typing : RouteTyping) (s : Bool) (l : ℕ)
    (hl : l ∈ (I.replayTable FD typing).decoders s) :
    ∃ W : Word, ∀ Z : Word, Z ≠ W → ∀ o,
      (I.replayTable FD typing).old.coupon l [] (Z ++ [((I.replayTable FD typing).L.strand s, false)]) o [] = 0 := by
  have fit := I.replayTable_fit FD typing
  have hst : (I.replayTable FD typing).L.strand s = E.strandLetter s := fit.strand s
  change l ∈ TableLabel.decoderList (Bank := TableBank DL DR) (St := St) (Cat := Cat) s at hl
  obtain ⟨x, hx, rfl⟩ := (TableLabel.mem_numbersWhere _ _).mp hl
  have entry : ∀ (Z : Word) (o : List ℕ), (I.replayTable FD typing).old.coupon (TableLabel.number x) []
      (Z ++ [((I.replayTable FD typing).L.strand s, false)]) o [] =
      I.tableEntry x [] (Z ++ [(E.strandLetter s, false)]) o [] := by
    intro Z o
    rw [fit.coupon, I.tableCoupon_number, hst]
  rcases x with ⟨s', M⟩ | _ | _ | _ | ⟨s', m⟩ | ⟨s', M⟩ | s' | _ | _
  all_goals simp only [TableLabel.IsDecoder, Bool.false_eq_true, beq_iff_eq] at hx
  · -- field decoder
    subst hx
    refine ⟨I.fieldWord s' m, fun Z hZf o => ?_⟩
    rw [entry]
    simp [tableEntry, hZf]
  · -- vacuum decoder
    subst hx
    refine ⟨[(E.bankN s' M, true)], fun Z hZv o => ?_⟩
    rw [entry]
    have : ¬ Z ++ [(E.strandLetter s', false)] = [(E.bankN s' M, true), (E.strandLetter s', false)] := by
      intro e
      exact hZv (List.append_cancel_right (by simpa using e))
    simp [tableEntry, this]
  · -- unit decoder
    subst hx
    refine ⟨[], fun Z hZu o => ?_⟩
    rw [entry]
    have : ¬ Z ++ [(E.strandLetter s', false)] = [(E.strandLetter s', false)] := by
      intro e
      exact hZu (by simpa using e)
    simp [tableEntry, this]

end EvenTableInputs

end SymPlGH.Record.Direct
