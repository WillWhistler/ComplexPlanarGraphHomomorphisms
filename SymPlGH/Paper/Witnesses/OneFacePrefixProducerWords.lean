module

public import SymPlGH.Paper.Witnesses.RankOneParse

/-!
# Pinned evaluation on bit records

The hypothesis of the one-face criterion (Section 48) evaluates the
pinned value `Z_M(G; τ)` from the statement word of a pinned plane input. This
file turns it into a polynomial-time function on records written in bits: the
graph code, the rotation rows, the face dart and the pins.

* `WritesWord e A`: the statement word `A x` is written in polynomial time
  from the bits of `x`; closed under pairs and lists.
* `FaceRecord`, `pinRecordBits`, `pinRecordWord`: the record of a pinned plane
  input, its bits and its statement word; `encodePinnedFaceInput` is the word
  of the record (`encodePinnedFaceInput_eq_pinRecordWord`).
* `fp_pinnedRecordValue`: under pinned one-face evaluation, the pinned value
  of the input of a record is computed in polynomial time from the bits of the
  record, in the fixed basis of the field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement PlanarHom.Complexity

/-- Bit encodings of the machine interface. -/
local notation "Bits" => PlanarHom.Complexity.BitEncoding

/-! ### Writing statement words -/

/-- Statement words in bits, three bits per symbol. -/
abbrev wordBits : Bits (List Alphabet) :=
  BitEncoding.ofLocal SymPlGH.Bridge.alphabetWordBitEncoding

/-- The statement word `A x` is written in polynomial time from the bits of `x`. -/
def WritesWord {α : Type} (e : Bits α) (A : α → List Alphabet) : Prop :=
  FP e wordBits A

theorem writesWord_nat : WritesWord BitEncoding.nat encodeNat := by
  have h : FP BitEncoding.nat (BitEncoding.ofLocal SymPlGH.Bridge.bitizedNaturalEncoding)
      (id : ℕ → ℕ) := SymPlGH.Bridge.naturalToBitized_polytime
  exact h.transportOutput fun _ => rfl

theorem writesWord_unary : WritesWord BitEncoding.unaryNat encodeUnaryNat :=
  tm2_pullback ⟨ReverseUnary.writer⟩ id (fun _ => rfl) (fun _ => rfl)

theorem writesWord_bool : WritesWord BitEncoding.bool encodeBool := by
  have hp : FP BitEncoding.bool BitEncoding.bool (fun b : Bool => decide (b = true)) :=
    (fp_id BitEncoding.bool).congr fun b => by cases b <;> rfl
  refine (FP.ite hp (fp_const _ wordBits [Computability.Γ'.bit true])
    (fp_const _ wordBits [Computability.Γ'.bit false])).congr fun b => ?_
  cases b <;> rfl

theorem WritesWord.pair {α β : Type} {ea : Bits α} {eb : Bits β}
    {A : α → List Alphabet} {B : β → List Alphabet} (hA : WritesWord ea A) (hB : WritesWord eb B) :
    WritesWord (ea.prod eb) (encodePair A B) := by
  have h1 := (FP.prodMap hA hB).comp (PlanarHom.LocalProductRecode.fp_recode wordBits wordBits)
  have h2 : FP (PlanarHom.LocalProductRecode.localProductEncoding wordBits wordBits) wordBits
      (encodePair id id) := by
    refine tm2_pullback ⟨SymPlGH.Bridge.RecoveryPairMachine.pairWitness⟩ id (fun _ => rfl) ?_
    intro p
    rfl
  exact (h1.comp h2).congr fun p => rfl

theorem WritesWord.list {α : Type} {e : Bits α} {A : α → List Alphabet}
    (hA : WritesWord e A) : WritesWord e.list (encodeList A) := by
  have h1 := (PlanarHom.ListMapMachines.fp_map e wordBits A hA).comp
    (PlanarHom.LocalListRecode.fp_recode wordBits)
  have h2 : FP (PlanarHom.LocalListRecode.localListEncoding wordBits) wordBits (encodeList id) := by
    refine tm2_pullback ⟨SymPlGH.Bridge.ListDeserializer.framedToBitizedAnyWitness
      SymPlGH.Bridge.alphabetWordBitEncoding id (fun _ => rfl)⟩ id (fun _ => rfl) ?_
    intro xs
    rfl
  refine (h1.comp h2).congr fun xs => ?_
  simp only [Function.comp_apply, id_eq, encodeList, List.flatMap_map]

theorem WritesWord.view {α β : Type} {ea : Bits α} {eb : Bits β}
    {A : β → List Alphabet} (hA : WritesWord eb A) (view : α → β)
    (same : ∀ a, eb.encode (view a) = ea.encode a) : WritesWord ea (A ∘ view) :=
  FP.transportInput view same hA

/-! ### Records of pinned inputs -/

/-- The record of a pinned plane input: its graph code, its rotation rows with
darts as pairs of an edge index and a side, its face dart and its pins as pairs
of a vertex and a colour. -/
abbrev FaceRecord :=
  PlanarCounting.Statement.GraphCode × (List (List (ℕ × Bool)) × ((ℕ × Bool) × List (ℕ × ℕ)))

/-- Graph codes in bits: the vertex count in unary and the list of endpoint
pairs. -/
def pinGraphBits : Bits PlanarCounting.Statement.GraphCode :=
  (BitEncoding.unaryNat.prod (BitEncoding.nat.prod BitEncoding.nat).list).retract
    (fun g => (g.vertices, g.edges)) (fun p => ⟨p.1, p.2⟩) (by intro g; cases g; rfl)

/-- Records of pinned plane inputs in bits. -/
abbrev pinRecordBits : Bits FaceRecord :=
  pinGraphBits.prod ((BitEncoding.nat.prod BitEncoding.bool).list.list.prod
    ((BitEncoding.nat.prod BitEncoding.bool).prod (BitEncoding.nat.prod BitEncoding.nat).list))

/-- The statement word of a record. -/
def pinRecordWord : FaceRecord → List Alphabet :=
  encodePair encodeGraphCode
    (encodePair (encodeList (encodeList (encodePair encodeNat encodeBool)))
      (encodePair (encodePair encodeNat encodeBool) (encodeList (encodePair encodeNat encodeNat))))

/-- The record of a pinned plane input. -/
def PinnedFaceInput.pinRecord {q : ℕ} (input : PinnedFaceInput q) : FaceRecord :=
  (input.graph, ((List.ofFn input.rotation.row).map (List.map fun a => (a.1.val, a.2)),
    ((input.face.1.val, input.face.2), input.pins.map fun p => (p.1.val, p.2.val))))

theorem encodeList_map' {α β : Type} (e : β → List Alphabet) (f : α → β) (xs : List α) :
    encodeList e (xs.map f) = encodeList (e ∘ f) xs := by
  simp only [encodeList, List.flatMap_map, Function.comp_def]

theorem encodePinnedFaceInput_eq_pinRecordWord {q : ℕ} (input : PinnedFaceInput q) :
    encodePinnedFaceInput input = pinRecordWord input.pinRecord := by
  have hrows : encodeList (encodeList encodeDart) (List.ofFn input.rotation.row) =
      encodeList (encodeList (encodePair encodeNat encodeBool))
        ((List.ofFn input.rotation.row).map (List.map fun a => (a.1.val, a.2))) := by
    rw [encodeList_map']
    congr 1
    funext row
    rw [Function.comp_apply, encodeList_map']
    rfl
  unfold encodePinnedFaceInput pinRecordWord PinnedFaceInput.pinRecord
  simp only [encodePair, hrows, encodeList_map', Function.comp_def, encodeDart]

theorem writesWord_graphCode : WritesWord pinGraphBits encodeGraphCode := by
  have h := (writesWord_unary.pair (writesWord_nat.pair writesWord_nat).list).view
    (ea := pinGraphBits) (fun g : PlanarCounting.Statement.GraphCode => (g.vertices, g.edges))
    (fun _ => rfl)
  exact h

theorem writesWord_pinRecord : WritesWord pinRecordBits pinRecordWord :=
  writesWord_graphCode.pair ((writesWord_nat.pair writesWord_bool).list.list.pair
    ((writesWord_nat.pair writesWord_bool).pair (writesWord_nat.pair writesWord_nat).list))

/-! ### Pinned evaluation on records -/

/-- A record is the record of a pinned plane input with `q` colours. -/
def IsPinnedRecord (q : ℕ) (r : FaceRecord) : Prop :=
  ∃ input : PinnedFaceInput q, input.pinRecord = r

/-- The pinned value of the input of a record. -/
def pinnedRecordValue {q : ℕ} (P : Presentation q) (r : {r // IsPinnedRecord q r}) : P.field.K :=
  pinnedValue P (Classical.choose r.2)

/-- **Pinned evaluation on records.** Under pinned one-face evaluation, the
pinned value of the input of a record is computed in polynomial time from the
bits of the record, in the fixed basis of the field. -/
theorem fp_pinnedRecordValue {q : ℕ} (P : Presentation q) (h : PinnedOneFaceEvaluation P) :
    FP (pinRecordBits.restrict (IsPinnedRecord q)) (numberFieldEncoding P.field.planarHomBasis)
      (pinnedRecordValue P) := by
  have hw : FP (pinRecordBits.restrict (IsPinnedRecord q)) wordBits (fun r => pinRecordWord r.1) :=
    FP.transportInput Subtype.val (fun _ => rfl) writesWord_pinRecord
  have h1 : Nonempty (Turing.TM2ComputableInPolyTime
      (pinRecordBits.restrict (IsPinnedRecord q)).toFinEncoding.encode
      (fun input : PinnedFaceInput q => SymPlGH.Bridge.encodeAlphabetWord
          (encodePinnedFaceInput input))
      (fun r => Classical.choose r.2)) := by
    refine tm2_pullback hw id (fun _ => rfl) fun r => ?_
    change _ = SymPlGH.Bridge.encodeAlphabetWord (pinRecordWord r.1)
    rw [encodePinnedFaceInput_eq_pinRecordWord, Classical.choose_spec r.2]
  have h2 : Nonempty (Turing.TM2ComputableInPolyTime
      (fun input : PinnedFaceInput q => SymPlGH.Bridge.encodeAlphabetWord
          (encodePinnedFaceInput input))
      encodePinnedFaceInput (id : PinnedFaceInput q → PinnedFaceInput q)) :=
    tm2_pullback ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
        (id : List Alphabet → List Alphabet)
      Function.injective_id⟩ encodePinnedFaceInput (fun _ => rfl) (fun _ => rfl)
  have h3 := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses h2 h
  have h4 := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses h3
      P.field.planar_hom_answer_reader
  exact SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses h1 h4

end SymPlGH.Paper.Witnesses
