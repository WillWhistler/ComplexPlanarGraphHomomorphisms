module

public import SymPlGH.Paper.Witnesses.PinnedMachines
public import SymPlGH.Paper.Witnesses.PinnedSheetBridge

/-!
# Recolouring the pins of a pinned plane input in polynomial time

The input word of a pinned plane input is a nested pair of the graph code,
the rotation rows, the face dart and the pin list. A polynomial-time machine
splits a bitized pair word into its two bitized fields
(`fp_splitPair`) and joins two bitized fields into the bitized pair word
(`fp_joinPair`). Reading the pins, changing their colours by a fixed table
and writing them back recolours the pins of the input
(`fp_mapPins`: `PinnedFaceInput.mapPins` is computed in polynomial time on
`pinnedBits`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Bridge

/-- The bitized form of an injective statement-alphabet encoding. -/
abbrev bz {α : Type} (A : α → List Alphabet) (hA : Function.Injective A) :
    PlanarHom.Complexity.BitEncoding α :=
  BitEncoding.ofLocal (bitizedEncoding A hA)

/-! ### Splitting and joining pair words -/

section Pairs

variable {α β : Type} (A : α → List Alphabet) (B : β → List Alphabet)
  (hA : Function.Injective A) (hB : Function.Injective B)

/-- A bitized pair word is split into its two bitized fields. -/
theorem fp_splitPair (hAB : Function.Injective (encodePair A B))
    (wA : ∀ a, WrappedBracketWord (A a)) (wB : ∀ b, WrappedBracketWord (B b)) :
    FP (bz (encodePair A B) hAB)
      (BitEncoding.ofLocal (SymPlGH.prodBitEncoding (bitizedEncoding A hA) (bitizedEncoding B hB)))
      id := by
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness (encodePair A B) hAB⟩
    (WrappedPairUnpacker.bothFields_polytime A B hA hB wA wB)
  exact tm2_pullback h id (fun _ => rfl) (fun _ => rfl)

/-- The first field of a split pair. -/
theorem fp_pairFirst :
    FP (BitEncoding.ofLocal (SymPlGH.prodBitEncoding (bitizedEncoding A hA) (bitizedEncoding B hB)))
      (bz A hA) Prod.fst :=
  FP.ofLocalProgram (SymPlGH.Complexity.Structured.projectFirst _ _)

/-- The second field of a split pair. -/
theorem fp_pairSecond :
    FP (BitEncoding.ofLocal (SymPlGH.prodBitEncoding (bitizedEncoding A hA) (bitizedEncoding B hB)))
      (bz B hB) Prod.snd :=
  FP.ofLocalProgram (SymPlGH.Complexity.Structured.projectSecond _ _)

/-- Two bitized fields are joined into the bitized pair word. -/
theorem fp_joinPair (hAB : Function.Injective (encodePair A B)) :
    FP (PlanarHom.LocalProductRecode.localProductEncoding (bz A hA) (bz B hB))
      (bz (encodePair A B) hAB) id := by
  exact tm2_pullback ⟨RecoveryPairMachine.pairWitness⟩ (fun p : α × β => (A p.1, B p.2))
    (fun _ => rfl) (fun _ => rfl)

/-- Two polynomial-time maps into the fields give a polynomial-time map into
the bitized pair word. -/
theorem fp_intoPair {γ : Type} {e : PlanarHom.Complexity.BitEncoding γ}
    (hAB : Function.Injective (encodePair A B))
    {f : γ → α} {g : γ → β} (hf : FP e (bz A hA) f) (hg : FP e (bz B hB) g) :
    FP e (bz (encodePair A B) hAB) (fun c => (f c, g c)) :=
  ((hf.pair hg).comp (PlanarHom.LocalProductRecode.fp_recode _ _)).comp (fp_joinPair A B hA hB hAB)

end Pairs

/-! ### The fields of the input record -/

theorem tailWord_eq : tailWord = encodePair dartWord pinsWord := rfl

theorem restWord_eq : restWord = encodePair rowsWord tailWord := rfl

theorem recordWord_eq : recordWord = encodePair encodeGraphCode restWord := rfl

theorem dartWord_injective : Function.Injective dartWord := selfDelimiting_dartWord.injective

theorem rowsWord_injective : Function.Injective rowsWord := selfDelimiting_rowsWord.injective

theorem pinsWord_injective : Function.Injective pinsWord := selfDelimiting_pinsWord.injective

/-- The record type of a pinned plane input. -/
abbrev PinRecord :=
  PlanarCounting.Statement.GraphCode × (List (List (ℕ × Bool)) × ((ℕ × Bool) × List (ℕ × ℕ)))

/-- Change the second component of every pin by a function. -/
def mapRecordPins (t : ℕ → ℕ) (r : PinRecord) : PinRecord :=
  (r.1, (r.2.1, (r.2.2.1, r.2.2.2.map fun p => (p.1, t p.2))))

private abbrev pinTriples := BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)

/-- The bitized pin list is read as a list of pairs of natural numbers. -/
theorem fp_readPins : FP (bz pinsWord pinsWord_injective)
    (BitEncoding.nat.prod BitEncoding.nat).list id := by
  have h₁ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness pinsWord pinsWord_injective⟩
    publicEdgeList_to_planarHomMixed_polytime
  have h₂ : FP pinTriples.list (BitEncoding.nat.prod BitEncoding.nat).list
      (List.map fun t : ℕ × (ℕ × ℕ) => (t.1, t.2.1)) :=
    PlanarHom.ListMapMachines.fp_map pinTriples _ _
        ((fp_fst _ _).pair ((fp_snd _ _).comp (fp_fst _ _)))
  have h₃ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses h₁ h₂
  refine tm2_pullback h₃ id (fun _ => rfl) (fun pins => ?_)
  congr 1
  simp [Function.comp_def]

/-- A list of pairs of natural numbers is written as the bitized pin list. -/
theorem fp_writePins : FP (BitEncoding.nat.prod BitEncoding.nat).list
    (bz pinsWord pinsWord_injective) id :=
  planarHomEdgeList_to_publicBitized_polytime

/-! ### The fields of a record -/

/-- The graph code of a record is read in polynomial time. -/
theorem fp_recordGraphWord : FP (bz recordWord recordWord_injective)
    (bz encodeGraphCode encodeGraphCode_injective) (fun r : PinRecord => r.1) := by
  have hRec := fp_splitPair encodeGraphCode restWord encodeGraphCode_injective restWord_injective
    recordWord_injective wrapped_encodeGraphCode wrapped_restWord
  exact (hRec.comp (fp_pairFirst _ _ encodeGraphCode_injective restWord_injective)).congr
    fun _ => rfl

/-- The rest of a record (rows, face dart and pins) is read in polynomial time. -/
theorem fp_recordRestWord : FP (bz recordWord recordWord_injective)
    (bz restWord restWord_injective)
    (fun r : PinRecord => r.2) := by
  have hRec := fp_splitPair encodeGraphCode restWord encodeGraphCode_injective restWord_injective
    recordWord_injective wrapped_encodeGraphCode wrapped_restWord
  exact (hRec.comp (fp_pairSecond _ _ encodeGraphCode_injective restWord_injective)).congr
    fun _ => rfl

/-- The rotation rows of a record are read in polynomial time. -/
theorem fp_recordRowsWord : FP (bz recordWord recordWord_injective)
    (bz rowsWord rowsWord_injective)
    (fun r : PinRecord => r.2.1) := by
  have hRest := fp_splitPair rowsWord tailWord rowsWord_injective tailWord_injective
      restWord_injective
    wrapped_rowsWord wrapped_tailWord
  exact ((fp_recordRestWord.comp hRest).comp
    (fp_pairFirst _ _ rowsWord_injective tailWord_injective)).congr fun _ => rfl

/-- The face dart and the pins of a record are read in polynomial time. -/
theorem fp_recordTailWord : FP (bz recordWord recordWord_injective)
    (bz tailWord tailWord_injective)
    (fun r : PinRecord => r.2.2) := by
  have hRest := fp_splitPair rowsWord tailWord rowsWord_injective tailWord_injective
      restWord_injective
    wrapped_rowsWord wrapped_tailWord
  exact ((fp_recordRestWord.comp hRest).comp
    (fp_pairSecond _ _ rowsWord_injective tailWord_injective)).congr fun _ => rfl

/-- The face dart of a record is read in polynomial time. -/
theorem fp_recordDartWord : FP (bz recordWord recordWord_injective)
    (bz dartWord dartWord_injective)
    (fun r : PinRecord => r.2.2.1) := by
  have hTail := fp_splitPair dartWord pinsWord dartWord_injective pinsWord_injective
      tailWord_injective
    wrapped_dartWord wrapped_pinsWord
  exact ((fp_recordTailWord.comp hTail).comp
    (fp_pairFirst _ _ dartWord_injective pinsWord_injective)).congr fun _ => rfl

/-- The pins of a record are read in polynomial time. -/
theorem fp_recordPinsWord : FP (bz recordWord recordWord_injective)
    (bz pinsWord pinsWord_injective)
    (fun r : PinRecord => r.2.2.2) := by
  have hTail := fp_splitPair dartWord pinsWord dartWord_injective pinsWord_injective
      tailWord_injective
    wrapped_dartWord wrapped_pinsWord
  exact ((fp_recordTailWord.comp hTail).comp
    (fp_pairSecond _ _ dartWord_injective pinsWord_injective)).congr fun _ => rfl

/-- Replacing the pins of a record by a polynomial-time function of the record is computed in
polynomial time. -/
theorem fp_setRecordPins {f : PinRecord → List (ℕ × ℕ)}
    (hf : FP (bz recordWord recordWord_injective) (bz pinsWord pinsWord_injective) f) :
    FP (bz recordWord recordWord_injective) (bz recordWord recordWord_injective)
      (fun r : PinRecord => (r.1, (r.2.1, (r.2.2.1, f r)))) := by
  have htail' := fp_intoPair dartWord pinsWord dartWord_injective pinsWord_injective
      tailWord_injective
    fp_recordDartWord hf
  have hrest' := fp_intoPair rowsWord tailWord rowsWord_injective tailWord_injective
      restWord_injective
    fp_recordRowsWord htail'
  have hrec' := fp_intoPair encodeGraphCode restWord encodeGraphCode_injective restWord_injective
    recordWord_injective fp_recordGraphWord hrest'
  exact hrec'.congr fun r => rfl

/-- The colours of the pins are changed by a fixed finite table. -/
theorem fp_mapRecordPins (table : List (ℕ × ℕ)) :
    FP (bz recordWord recordWord_injective) (bz recordWord recordWord_injective)
      (mapRecordPins (PlanarHom.FiniteLabelLookupMachines.lookup table)) := by
  have hentry : FP (BitEncoding.nat.prod BitEncoding.nat) (BitEncoding.nat.prod BitEncoding.nat)
      (fun p : ℕ × ℕ => (p.1, PlanarHom.FiniteLabelLookupMachines.lookup table p.2)) :=
    (fp_fst _ _).pair ((fp_snd _ _).comp (PlanarHom.FiniteLabelLookupMachines.fp_lookup table))
  exact (fp_setRecordPins ((fp_recordPinsWord.comp fp_readPins).comp
    (PlanarHom.ListMapMachines.fp_map _ _ _ hentry) |>.comp fp_writePins)).congr fun r => rfl

/-! ### Recolouring the pins of a pinned input -/

/-- A colour map `Fin q → Fin m` as a finite table on natural numbers. -/
def colourTable {q m : ℕ} (f : Fin q → Fin m) : List (ℕ × ℕ) :=
  (List.finRange q).map fun x => (x.val, (f x).val)

theorem lookup_colourTable {q m : ℕ} (f : Fin q → Fin m) (x : Fin q) :
    PlanarHom.FiniteLabelLookupMachines.lookup (colourTable f) x.val = (f x).val := by
  unfold colourTable
  suffices h : ∀ l : List (Fin q), x ∈ l →
      PlanarHom.FiniteLabelLookupMachines.lookup (l.map fun x => (x.val, (f x).val)) x.val =
        (f x).val by
    exact h _ (List.mem_finRange x)
  intro l hl
  induction l with
  | nil => cases hl
  | cons y l ih =>
    simp only [List.map_cons, PlanarHom.FiniteLabelLookupMachines.lookup]
    by_cases hy : x.val = y.val
    · rw [ite_eq_left hy, Fin.ext hy]
    · rw [ite_eq_right hy]
      exact ih ((List.mem_cons.mp hl).resolve_left fun h => hy (congrArg Fin.val h))

theorem record_mapPins {q m : ℕ} (input : PinnedFaceInput q) (f : Fin q → Fin m) :
    (input.mapPins f).record =
      mapRecordPins (PlanarHom.FiniteLabelLookupMachines.lookup (colourTable f)) input.record := by
  unfold PinnedFaceInput.record mapRecordPins PinnedFaceInput.pinPairs PinnedFaceInput.mapPins
  simp only [List.map_map, Prod.mk.injEq, true_and]
  refine List.map_congr_left fun p _ => ?_
  simp [lookup_colourTable]

/-- **Recolouring the pins in polynomial time.** For a fixed colour map, the
pinned input with recoloured pins is computed in polynomial time. -/
theorem fp_mapPins {q m : ℕ} (f : Fin q → Fin m) :
    FP (pinnedBits q) (pinnedBits m) (fun input => input.mapPins f) := by
  refine tm2_pullback (fp_mapRecordPins (colourTable f)) PinnedFaceInput.record
    (fun input => ?_) (fun input => ?_)
  · change SymPlGH.Bridge.encodeAlphabetWord (encodePinnedFaceInput input) =
      SymPlGH.Bridge.encodeAlphabetWord (recordWord input.record)
    rw [encodePinnedFaceInput_eq_record]
  · change SymPlGH.Bridge.encodeAlphabetWord (encodePinnedFaceInput (input.mapPins f)) =
      SymPlGH.Bridge.encodeAlphabetWord (recordWord (mapRecordPins _ input.record))
    rw [encodePinnedFaceInput_eq_record, record_mapPins]

end SymPlGH.Paper.Witnesses
