module

public import SymPlGH.Paper.Witnesses.PinnedRecode

/-!
# Polynomial-time computation on pinned inputs with shores

The input word of a pinned input with shores (`encodePinnedShoreInput`) is
the pair of the input word of the pinned input and the list of shore pairs.
Its bit encoding `shoreBits` keeps the bitized input word and the bitized
list of shore pairs side by side. Pinned evaluation with shores is the same as a
polynomial-time machine from `shoreBits` to the binary field encoding
(`shorePinnedEvaluation_iff_fp`); a pinned input together with a
polynomial-time shore is computed in polynomial time (`fp_withShore`), and so
are the pinned input and the shore pairs of a pinned input with shores
(`fp_shoreInput`, `fp_shorePairs`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Bridge

/-! ### The bit encoding of pinned inputs with shores -/

variable {l r : ℕ}

/-- A pinned input with shores as the pair of the pinned input and its shore
pairs. -/
def PinnedShoreInput.pair (si : PinnedShoreInput l r) : PinnedFaceInput (l + r) × List (ℕ × ℕ) :=
  (si.input, shorePairs si.shore)

/-- The bitized word of a list of pairs of natural numbers. -/
abbrev pairListBits : PlanarHom.Complexity.BitEncoding (List (ℕ × ℕ)) :=
  bz pinsWord pinsWord_injective

/-- The pair encoding of a pinned input and a list of pairs. -/
abbrev shorePairBits (l r : ℕ) :
    PlanarHom.Complexity.BitEncoding (PinnedFaceInput (l + r) × List (ℕ × ℕ)) :=
  PlanarHom.LocalProductRecode.localProductEncoding (pinnedBits (l + r)) pairListBits

/-- The pinned input with shores read back from a pair whose list has one
entry per vertex. -/
def PinnedShoreInput.ofPair (p : PinnedFaceInput (l + r) × List (ℕ × ℕ)) :
    Option (PinnedShoreInput l r) :=
  if h : p.2.length = p.1.graph.vertices then
    some ⟨p.1, fun v => decide ((p.2.get ⟨v.val, lt_of_lt_of_eq v.isLt h.symm⟩).2 = 1)⟩
  else none

theorem PinnedShoreInput.ofPair_pair (si : PinnedShoreInput l r) :
    PinnedShoreInput.ofPair si.pair = some si := by
  obtain ⟨input, shore⟩ := si
  unfold PinnedShoreInput.ofPair PinnedShoreInput.pair shorePairs
  rw [dite_eq_left List.length_ofFn]
  congr 1
  congr 1
  funext v
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  by_cases h : shore v <;> simp [h]

/-- **The bit encoding of pinned inputs with shores.** -/
def shoreBits (l r : ℕ) : PlanarHom.Complexity.BitEncoding (PinnedShoreInput l r) where
  encode si := (shorePairBits l r).encode si.pair
  decode bits := ((shorePairBits l r).decode bits).bind PinnedShoreInput.ofPair
  decode_encode si := by
    rw [(shorePairBits l r).decode_encode]
    exact PinnedShoreInput.ofPair_pair si

/-! ### Machines on input words and on `shoreBits` -/

theorem wrapped_encodePinnedFaceInput {q : ℕ} (input : PinnedFaceInput q) :
    WrappedBracketWord (encodePinnedFaceInput input) := by
  rw [encodePinnedFaceInput_eq_record]
  exact wrapped_encodePair _ _ input.record (wrapped_encodeGraphCode _).bracket_word
    (wrapped_restWord _).bracket_word

theorem encodePinnedShoreInput_eq (si : PinnedShoreInput l r) :
    encodePinnedShoreInput si =
      encodePair encodePinnedFaceInput (encodeList (encodePair encodeNat encodeNat)) si.pair :=
  rfl

/-- A polynomial-time algorithm on input words with shores is a
polynomial-time machine on `shoreBits`. -/
theorem fp_of_shoreAlgorithm (L : ExactFieldPresentation) {f : PinnedShoreInput l r → L.K}
    (alg : PlanarCounting.Statement.HasPolynomialTimeAlgorithm encodePinnedShoreInput
      (encodeValue L) f) :
    FP (shoreBits l r) (numberFieldEncoding L.planarHomBasis) f := by
  have hid : Function.Injective (id : List Alphabet → List Alphabet) := Function.injective_id
  have h₀ : Nonempty (Turing.TM2ComputableInPolyTime
      (fun pair : List Alphabet × List Alphabet =>
        productFirstFrame (encodeAlphabetWord pair.1) ++ encodeAlphabetWord pair.2)
      (bitizedEncoding (id : List Alphabet → List Alphabet) hid).encode
      (fun pair : List Alphabet × List Alphabet => encodePair id id pair)) :=
    tm2_pullback ⟨RecoveryPairMachine.pairWitness⟩ id (fun _ => rfl) (fun _ => rfl)
  have h₁ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses h₀
    ⟨AlphabetDecodeMachine.unbitizeInputWitness (id : List Alphabet → List Alphabet) hid⟩
  have h₂ : Nonempty (Turing.TM2ComputableInPolyTime (shoreBits l r).toFinEncoding.encode
      encodePinnedShoreInput (id : PinnedShoreInput l r → PinnedShoreInput l r)) :=
    tm2_pullback h₁ (fun si : PinnedShoreInput l r =>
      (encodePinnedFaceInput si.input, pinsWord (shorePairs si.shore)))
      (fun _ => rfl) (fun _ => rfl)
  have h₃ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses h₂ alg
  have h₄ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses h₃ L.planar_hom_answer_reader
  exact tm2_pullback h₄ id (fun _ => rfl) (fun _ => rfl)

/-- A polynomial-time machine on `shoreBits` is a polynomial-time algorithm on
input words with shores. -/
theorem shoreAlgorithm_of_fp (L : ExactFieldPresentation) {f : PinnedShoreInput l r → L.K}
    (h : FP (shoreBits l r) (numberFieldEncoding L.planarHomBasis) f) :
    PlanarCounting.Statement.HasPolynomialTimeAlgorithm encodePinnedShoreInput
      (encodeValue L) f := by
  have h₁ := WrappedPairUnpacker.bothFields_polytime (encodePinnedFaceInput (q := l + r)) pinsWord
    encodePinnedFaceInput_injective pinsWord_injective wrapped_encodePinnedFaceInput
        wrapped_pinsWord
  have h₂ : Nonempty (Turing.TM2ComputableInPolyTime encodePinnedShoreInput
      (shoreBits l r).toFinEncoding.encode (id : PinnedShoreInput l r → PinnedShoreInput l r)) :=
    tm2_pullback h₁ PinnedShoreInput.pair (fun _ => rfl) (fun _ => rfl)
  have h₃ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses h₂ h
  have h₄ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses h₃ L.planar_hom_answer_writer
  exact tm2_pullback h₄ id (fun _ => rfl) (fun _ => rfl)

/-- Pinned evaluation with shores as a polynomial-time machine on `shoreBits`. -/
theorem shorePinnedEvaluation_iff_fp (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) :
    ShorePinnedEvaluation F B ↔ FP (shoreBits l r) (numberFieldEncoding F.planarHomBasis)
      (shorePinnedValue B) :=
  ⟨fp_of_shoreAlgorithm F, shoreAlgorithm_of_fp F⟩

/-- A pinned input with a shore whose shore pairs are computed in polynomial
time is computed in polynomial time as a pinned input with shores. -/
theorem fp_withShore {α : Type} {e : PlanarHom.Complexity.BitEncoding α}
    (input : α → PinnedFaceInput (l + r)) (shore : ∀ a, Fin (input a).graph.vertices → Bool)
    (hinput : FP e (pinnedBits (l + r)) input)
    (hshore : FP e (BitEncoding.nat.prod BitEncoding.nat).list (fun a => shorePairs (shore a))) :
    FP e (shoreBits l r) (fun a => (⟨input a, shore a⟩ : PinnedShoreInput l r)) := by
  have h := (hinput.pair (hshore.comp fp_writePins)).comp
    (PlanarHom.LocalProductRecode.fp_recode (pinnedBits (l + r)) pairListBits)
  exact tm2_pullback h id (fun _ => rfl) (fun _ => rfl)

/-- The pinned input of a pinned input with shores. -/
theorem fp_shoreInput : FP (shoreBits l r) (pinnedBits (l + r)) PinnedShoreInput.input := by
  have h : FP (shorePairBits l r) (pinnedBits (l + r)) Prod.fst :=
    tm2_pullback (FP.ofLocalProgram (SymPlGH.Complexity.Structured.projectFirst
      (bitizedEncoding encodePinnedFaceInput encodePinnedFaceInput_injective)
      (bitizedEncoding pinsWord pinsWord_injective))) id (fun _ => rfl) (fun _ => rfl)
  exact tm2_pullback h PinnedShoreInput.pair (fun _ => rfl) (fun _ => rfl)

/-- The shore pairs of a pinned input with shores. -/
theorem fp_shorePairs :
    FP (shoreBits l r) (BitEncoding.nat.prod BitEncoding.nat).list
      (fun si : PinnedShoreInput l r => shorePairs si.shore) := by
  have h : FP (shorePairBits l r) pairListBits Prod.snd :=
    tm2_pullback (FP.ofLocalProgram (SymPlGH.Complexity.Structured.projectSecond
      (bitizedEncoding encodePinnedFaceInput encodePinnedFaceInput_injective)
      (bitizedEncoding pinsWord pinsWord_injective))) id (fun _ => rfl) (fun _ => rfl)
  have h' : FP (shoreBits l r) pairListBits
      (fun si : PinnedShoreInput l r => shorePairs si.shore) :=
    tm2_pullback h PinnedShoreInput.pair (fun _ => rfl) (fun _ => rfl)
  exact h'.comp fp_readPins

end SymPlGH.Paper.Witnesses
