module

public import SymPlGH.Paper.Witnesses.PinnedInputs
public import SymPlGH.Bridge.WrappedPairFirst

/-!
# Reading the graph and the pins of a pinned plane input

The input word of a pinned plane input (`encodePinnedFaceInput`) is a pair of
the graph code and a record of the rotation rows, the face dart and the pin
list. A polynomial-time standard TM2 reads from it the multigraph code of the
graph and the list of pins as pairs `(vertex, colour)` of natural numbers.

* `PinnedFaceInput.record`, `encodePinnedFaceInput_eq_record`: the input word
  is the word of a record over natural numbers and bits.
* `pinnedRecord_parse_polytime`: the reading machine.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity

/-! ### Machines with re-encoded inputs and outputs -/

/-- The same machine computes a function whose input and output words are those
of a computed function, read through a map of inputs. -/
theorem tm2_pullback {α α' β β' Γa Γb : Type} {ea : α → List Γa} {eb : β → List Γb}
    {f : α → β} (h : Nonempty (Turing.TM2ComputableInPolyTime ea eb f)) (r : α' → α)
    {ea' : α' → List Γa} {eb' : β' → List Γb} {f' : α' → β'}
    (hin : ∀ a, ea' a = ea (r a)) (hout : ∀ a, eb' (f' a) = eb (f (r a))) :
    Nonempty (Turing.TM2ComputableInPolyTime ea' eb' f') := by
  obtain ⟨m⟩ := h
  exact ⟨{
    tm := m.tm
    inputAlphabet := m.inputAlphabet
    outputAlphabet := m.outputAlphabet
    time := m.time
    outputsFun := fun a => by
      rw [hin a, hout a]
      exact m.outputsFun (r a) }⟩

/-! ### Self-delimiting words -/

/-- An encoding is self-delimiting when no word is a proper prefix of
another, so that a word followed by any tail is read back uniquely. -/
def SelfDelimiting {α : Type} (enc : α → List Alphabet) : Prop :=
  ∀ (a b : α) (t₁ t₂ : List Alphabet), enc a ++ t₁ = enc b ++ t₂ → a = b ∧ t₁ = t₂

theorem SelfDelimiting.injective {α : Type} {enc : α → List Alphabet} (h : SelfDelimiting enc) :
    Function.Injective enc :=
  fun a b hab => (h a b [] [] (by simpa using hab)).1

theorem selfDelimiting_encodeBool : SelfDelimiting encodeBool := by
  intro a b t₁ t₂ h
  simp only [encodeBool, List.singleton_append, List.cons.injEq, Computability.Γ'.bit.injEq] at h
  exact h

/-- A pair whose first field is injective and comma-free and whose second
field is self-delimiting is self-delimiting. -/
theorem selfDelimiting_encodePair_of_noComma {α β : Type} (A : α → List Alphabet)
    (B : β → List Alphabet) (hA : Function.Injective A)
    (hcomma : ∀ a, Computability.Γ'.comma ∉ A a) (hB : SelfDelimiting B) :
    SelfDelimiting (encodePair A B) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ t₁ t₂ h
  have hshape : A a ++ Computability.Γ'.comma :: (B b ++ Computability.Γ'.ket :: t₁) =
      A a' ++ Computability.Γ'.comma :: (B b' ++ Computability.Γ'.ket :: t₂) := by
    simpa [encodePair, List.append_assoc] using h
  obtain ⟨ha, hrest⟩ :=
    SymPlGH.Statement.append_marker_inj _ _ _ _ _ (hcomma a) (hcomma a') hshape
  obtain ⟨hb, ht⟩ := hB b b' _ _ hrest
  exact ⟨Prod.ext (hA ha) hb, (List.cons.inj ht).2⟩

/-- A pair whose first field is self-delimiting and whose second field is
injective is injective. -/
theorem encodePair_injective_of_selfDelimiting {α β : Type} (A : α → List Alphabet)
    (B : β → List Alphabet) (hA : SelfDelimiting A) (hB : Function.Injective B) :
    Function.Injective (encodePair A B) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have hshape : A a ++ Computability.Γ'.comma :: (B b ++ [Computability.Γ'.ket]) =
      A a' ++ Computability.Γ'.comma :: (B b' ++ [Computability.Γ'.ket]) := by
    simpa [encodePair, List.append_assoc] using h
  obtain ⟨ha, ht⟩ := hA a a' _ _ hshape
  have hb : B b = B b' := List.append_cancel_right (List.cons.inj ht).2
  exact Prod.ext ha (hB hb)

/-- A list of self-delimiting words is self-delimiting. -/
theorem selfDelimiting_encodeList {α : Type} (A : α → List Alphabet) (hA : SelfDelimiting A) :
    SelfDelimiting (encodeList A) := by
  intro xs ys t₁ t₂ h
  exact SymPlGH.Statement.encodeList_prefix_cancel_of_element A hA xs ys t₁ t₂ h

theorem encodeList_map {α β : Type} (e : β → List Alphabet) (f : α → β) (xs : List α) :
    encodeList e (xs.map f) = encodeList (fun x => e (f x)) xs := by
  unfold encodeList
  congr 2
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.flatMap_cons, ih]

theorem encodePair_congr {α α' β β' : Type} {A : α → List Alphabet} {A' : α' → List Alphabet}
    {B : β → List Alphabet} {B' : β' → List Alphabet} {a : α} {a' : α'} {b : β} {b' : β'}
    (h₁ : A a = A' a') (h₂ : B b = B' b') : encodePair A B (a, b) = encodePair A' B' (a', b') := by
  simp only [encodePair, h₁, h₂]

/-! ### The record of a pinned input -/

/-- The word of a dart, as the pair of its edge index and its side. -/
def dartWord : ℕ × Bool → List Alphabet := encodePair encodeNat encodeBool

/-- The word of the rotation rows. -/
def rowsWord : List (List (ℕ × Bool)) → List Alphabet := encodeList (encodeList dartWord)

/-- The word of the pins, as pairs of a vertex and a colour. -/
def pinsWord : List (ℕ × ℕ) → List Alphabet := encodeList (encodePair encodeNat encodeNat)

/-- The word of the face dart and the pins. -/
def tailWord : (ℕ × Bool) × List (ℕ × ℕ) → List Alphabet := encodePair dartWord pinsWord

/-- The word of the rotation rows, the face dart and the pins. -/
def restWord : List (List (ℕ × Bool)) × ((ℕ × Bool) × List (ℕ × ℕ)) → List Alphabet :=
  encodePair rowsWord tailWord

/-- The word of a pinned input record: the graph code and the rest. -/
def recordWord : PlanarCounting.Statement.GraphCode ×
    (List (List (ℕ × Bool)) × ((ℕ × Bool) × List (ℕ × ℕ))) →
    List Alphabet :=
  encodePair encodeGraphCode restWord

/-- The pins of a pinned input as pairs of natural numbers. -/
def PinnedFaceInput.pinPairs {q : ℕ} (input : PinnedFaceInput q) : List (ℕ × ℕ) :=
  input.pins.map fun p => (p.1.val, p.2.val)

/-- The record of a pinned input: its graph code, its rotation rows and face
dart with edge indices as natural numbers, and its pins. -/
def PinnedFaceInput.record {q : ℕ} (input : PinnedFaceInput q) :
    PlanarCounting.Statement.GraphCode × (List (List (ℕ × Bool)) × ((ℕ × Bool) × List (ℕ × ℕ))) :=
  (input.graph, ((List.ofFn input.rotation.row).map (List.map fun a => (a.1.val, a.2)),
    ((input.face.1.val, input.face.2), input.pinPairs)))

theorem encodePinnedFaceInput_eq_record {q : ℕ} (input : PinnedFaceInput q) :
    encodePinnedFaceInput input = recordWord input.record := by
  unfold encodePinnedFaceInput recordWord restWord tailWord PinnedFaceInput.record
  refine encodePair_congr rfl (encodePair_congr ?_ (encodePair_congr rfl rfl))
  unfold rowsWord
  rw [encodeList_map]
  congr 1
  funext row
  rw [encodeList_map]
  rfl

/-! ### Injectivity and nesting -/

theorem comma_not_mem_encodeNat (n : ℕ) : Computability.Γ'.comma ∉ encodeNat n := by
  simp [encodeNat]

theorem selfDelimiting_dartWord : SelfDelimiting dartWord :=
  selfDelimiting_encodePair_of_noComma _ _ encodeNat_injective comma_not_mem_encodeNat
    selfDelimiting_encodeBool

theorem selfDelimiting_rowsWord : SelfDelimiting rowsWord :=
  selfDelimiting_encodeList _ (selfDelimiting_encodeList _ selfDelimiting_dartWord)

theorem selfDelimiting_pinsWord : SelfDelimiting pinsWord :=
  fun a b t₁ t₂ h => edgeCodeList_prefix_cancel a b t₁ t₂ h

theorem tailWord_injective : Function.Injective tailWord :=
  encodePair_injective_of_selfDelimiting _ _ selfDelimiting_dartWord
    selfDelimiting_pinsWord.injective

theorem restWord_injective : Function.Injective restWord :=
  encodePair_injective_of_selfDelimiting _ _ selfDelimiting_rowsWord tailWord_injective

open SymPlGH.Bridge

theorem bracketWord_encodeBool (b : Bool) : BracketWord (encodeBool b) :=
  .atom (.bit b) (by simp) (by simp)

theorem bracketWord_dartWord (d : ℕ × Bool) : BracketWord (dartWord d) :=
  bracketWord_encodePair _ _ d (bracketWord_encodeNat _) (bracketWord_encodeBool _)

theorem wrapped_rowsWord (rows : List (List (ℕ × Bool))) : WrappedBracketWord (rowsWord rows) :=
  wrapped_encodeList _ _ fun _ _ => bracketWord_encodeList _ _ fun d _ => bracketWord_dartWord d

theorem wrapped_pinsWord (pins : List (ℕ × ℕ)) : WrappedBracketWord (pinsWord pins) :=
  wrapped_encodeList _ _ fun p _ =>
    bracketWord_encodePair _ _ p (bracketWord_encodeNat _) (bracketWord_encodeNat _)

theorem wrapped_dartWord (d : ℕ × Bool) : WrappedBracketWord (dartWord d) :=
  wrapped_encodePair _ _ d (bracketWord_encodeNat _) (bracketWord_encodeBool _)

theorem wrapped_tailWord (t : (ℕ × Bool) × List (ℕ × ℕ)) : WrappedBracketWord (tailWord t) :=
  wrapped_encodePair _ _ t (bracketWord_dartWord _) (wrapped_pinsWord _).bracket_word

theorem wrapped_restWord (t : List (List (ℕ × Bool)) × ((ℕ × Bool) × List (ℕ × ℕ))) :
    WrappedBracketWord (restWord t) :=
  wrapped_encodePair _ _ t (wrapped_rowsWord _).bracket_word (wrapped_tailWord _).bracket_word

theorem wrapped_encodeGraphCode (g : PlanarCounting.Statement.GraphCode) : WrappedBracketWord
    (encodeGraphCode g) := by
  have hunary : BracketWord (encodeUnaryNat g.vertices) := by
    simpa [encodeUnaryNat] using BracketWord.bits (List.replicate g.vertices true)
  have hedges : BracketWord (encodeList (encodePair encodeNat encodeNat) g.edges) :=
    bracketWord_encodeList _ _ fun e _ =>
      bracketWord_encodePair _ _ e (bracketWord_encodeNat _) (bracketWord_encodeNat _)
  exact wrapped_encodePair _ _ (g.vertices, g.edges) hunary hedges

/-! ### The reading machine -/

/-- Pins as pairs of natural numbers, in bits. -/
abbrev pinPairBits := BitEncoding.nat.prod BitEncoding.nat
private abbrev tripleBits := BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)

private noncomputable abbrev graphBits :=
  bitizedEncoding encodeGraphCode encodeGraphCode_injective
private noncomputable abbrev restBits := bitizedEncoding restWord restWord_injective

private theorem graphBits_to_mixed :
    FP (BitEncoding.ofLocal graphBits) MixedCode.encoding
        PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode := by
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness encodeGraphCode encodeGraphCode_injective⟩
    PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode_polytime
  exact tm2_pullback h id (fun _ => rfl) (fun _ => rfl)

private theorem triples_to_pairs :
    FP tripleBits.list pinPairBits.list (List.map fun t : ℕ × (ℕ × ℕ) => (t.1, t.2.1)) :=
  PlanarHom.ListMapMachines.fp_map tripleBits pinPairBits _
    ((PairProjectionMachines.fp_fst _ _).pair
      ((PairProjectionMachines.fp_snd _ _).comp (PairProjectionMachines.fp_fst _ _)))

private theorem restBits_to_pins :
    FP (BitEncoding.ofLocal restBits) pinPairBits.list
      (fun rest : List (List (ℕ × Bool)) × ((ℕ × Bool) × List (ℕ × ℕ)) => rest.2.2) := by
  have s1 := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness restWord restWord_injective⟩
    (WrappedPairUnpacker.secondField_polytime rowsWord tailWord tailWord_injective
      wrapped_rowsWord wrapped_tailWord)
  have s2 := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses s1
    ⟨AlphabetDecodeMachine.unbitizeInputWitness tailWord tailWord_injective⟩
  have s3 := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses s2
    (WrappedPairUnpacker.secondField_polytime dartWord pinsWord
      selfDelimiting_pinsWord.injective wrapped_dartWord wrapped_pinsWord)
  have s4 := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses s3
    ⟨AlphabetDecodeMachine.unbitizeInputWitness pinsWord selfDelimiting_pinsWord.injective⟩
  have s5 := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses s4
    publicEdgeList_to_planarHomMixed_polytime
  have s6 := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses s5 triples_to_pairs
  refine tm2_pullback s6 id (fun _ => rfl) (fun rest => ?_)
  congr 1
  simp [Function.comp_def]

/-- **Reading a pinned input.** A polynomial-time standard TM2 reads from the
word of a pinned input record the multigraph code of its graph and its pins as
pairs `(vertex, colour)`. -/
theorem pinnedRecord_parse_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime recordWord
      (MixedCode.encoding.prod pinPairBits.list).toFinEncoding.encode
      (fun r : PlanarCounting.Statement.GraphCode ×
          (List (List (ℕ × Bool)) × ((ℕ × Bool) × List (ℕ × ℕ))) =>
        (r.1.toPlanarHomMixedCode, r.2.2.2))) := by
  have hboth := WrappedPairUnpacker.bothFields_polytime encodeGraphCode restWord
    encodeGraphCode_injective restWord_injective wrapped_encodeGraphCode wrapped_restWord
  have hfirst : FP (BitEncoding.ofLocal (SymPlGH.prodBitEncoding graphBits restBits))
      MixedCode.encoding (fun r => r.1.toPlanarHomMixedCode) :=
    (FP.ofLocalProgram (SymPlGH.Complexity.Structured.projectFirst graphBits restBits)).comp
      graphBits_to_mixed
  have hsecond : FP (BitEncoding.ofLocal (SymPlGH.prodBitEncoding graphBits restBits))
      pinPairBits.list (fun r => r.2.2.2) :=
    (FP.ofLocalProgram (SymPlGH.Complexity.Structured.projectSecond graphBits restBits)).comp
      restBits_to_pins
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses hboth (hfirst.pair hsecond)
  exact tm2_pullback h id (fun _ => rfl) (fun _ => rfl)

end SymPlGH.Paper.Witnesses
