module

public import SymPlGH.Paper.Witnesses.PinnedRecode

/-!
# One more pin on the face

Every pinned plane input has an edge on its face (the face is named by a dart).
The source `v₀` of that edge has a corner on the face: the face dart itself
when it leaves `v₀`, and otherwise the next dart of the face, which leaves
`v₀`. Prescribing a colour `c` at `v₀` gives a pinned plane input
(`PinnedFaceInput.addFacePin`), and it is computed in polynomial time
(`fp_addFacePin`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Bridge
open PlanarHom.PlanarityLRRealization

variable {q : ℕ}

/-- The source of the edge of the face dart. -/
def PinnedFaceInput.faceVertex (input : PinnedFaceInput q) : Fin input.graph.vertices :=
  (codeGraph input.graph input.valid).src input.face.1

theorem PinnedFaceInput.faceVertex_cofacial (input : PinnedFaceInput q) :
    ∃ a, ((codeGraph input.graph input.valid).dartPair a).1 = input.faceVertex ∧
      input.rotation.faceOf a = input.rotation.faceOf input.face := by
  by_cases hb : input.face.2 = true
  · refine ⟨input.face, ?_, rfl⟩
    simp [PlanarHom.MultiGraph.dartPair, PinnedFaceInput.faceVertex, hb]
  · refine ⟨input.rotation.facePerm input.face, ?_, ?_⟩
    · rw [RotationRows.facePerm_host]
      simp [PlanarHom.MultiGraph.dartPair, PinnedFaceInput.faceVertex, reversePerm, hb]
    · exact Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)

/-- **One more pin on the face**: the colour `c` prescribed at the source of
the edge of the face dart. -/
def PinnedFaceInput.addFacePin (input : PinnedFaceInput q) (c : Fin q) : PinnedFaceInput q where
  graph := input.graph
  valid := input.valid
  rotation := input.rotation
  connected := input.connected
  genusZero := input.genusZero
  face := input.face
  pins := (input.faceVertex, c) :: input.pins
  cofacial := fun p hp _ => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact input.faceVertex_cofacial
    · exact input.cofacial p hp (by exact Fin.pos input.face.1)

/-! ### The record and the machine -/

/-- The source of the edge with index `e` in a list of edges. -/
def edgeSource (edges : List (ℕ × ℕ)) (e : ℕ) : ℕ :=
  (PlanarHom.PfaffianList.lookup (0, 0) edges e).1

/-- Prescribe the colour `c` at the source of the edge of the face dart. -/
def addPinRecord (c : ℕ) (r : PinRecord) : PinRecord :=
  (r.1, (r.2.1, (r.2.2.1, (edgeSource r.1.edges r.2.2.1.1, c) :: r.2.2.2)))

theorem record_addFacePin (input : PinnedFaceInput q) (c : Fin q) :
    (input.addFacePin c).record = addPinRecord c.val input.record := by
  unfold PinnedFaceInput.record addPinRecord PinnedFaceInput.addFacePin PinnedFaceInput.pinPairs
    edgeSource PinnedFaceInput.faceVertex
  simp only [List.map_cons, Prod.mk.injEq, true_and, and_true, List.cons.injEq]
  unfold PlanarHom.PfaffianList.lookup
  rw [List.getElem?_eq_getElem input.face.1.isLt]
  rfl

abbrev natPairs := (BitEncoding.nat.prod BitEncoding.nat)

theorem comma_not_mem_encodeNat' (n : ℕ) (symbol : Alphabet) (h : symbol ∈ encodeNat n) :
    symbol ≠ .comma := fun hs => comma_not_mem_encodeNat n (hs ▸ h)

theorem comma_not_mem_encodeUnaryNat (n : ℕ) (symbol : Alphabet) (h : symbol ∈ encodeUnaryNat n) :
    symbol ≠ .comma := by
  unfold encodeUnaryNat at h
  rw [(List.mem_replicate.mp h).2]
  decide

/-- The edge list of a bitized graph code. -/
theorem fp_graphEdges :
    FP (bz encodeGraphCode encodeGraphCode_injective) natPairs.list
      (fun g : PlanarCounting.Statement.GraphCode => g.edges) := by
  have h₀ : Nonempty (Turing.TM2ComputableInPolyTime encodeGraphCode
      (SymPlGH.prodBitEncoding (bitizedEncoding encodeUnaryNat encodeUnaryNat_injective)
        (bitizedEncoding (encodeList (encodePair encodeNat encodeNat)) pinsWord_injective)).encode
      (fun g : PlanarCounting.Statement.GraphCode => (g.vertices, g.edges))) :=
    tm2_pullback ⟨PublicPairUnpacker.pairPolytimeWitness encodeUnaryNat
        (encodeList (encodePair encodeNat encodeNat)) encodeUnaryNat_injective pinsWord_injective
        comma_not_mem_encodeUnaryNat⟩
      (fun g : PlanarCounting.Statement.GraphCode => (g.vertices, g.edges)) (fun _ => rfl)
          (fun _ => rfl)
  have h₁ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness encodeGraphCode encodeGraphCode_injective⟩ h₀
  have h₂ : FP (BitEncoding.ofLocal (SymPlGH.prodBitEncoding
      (bitizedEncoding encodeUnaryNat encodeUnaryNat_injective)
      (bitizedEncoding (encodeList (encodePair encodeNat encodeNat)) pinsWord_injective)))
      (bz pinsWord pinsWord_injective) Prod.snd :=
    FP.ofLocalProgram (SymPlGH.Complexity.Structured.projectSecond _ _)
  have h₃ : FP (bz encodeGraphCode encodeGraphCode_injective)
      (BitEncoding.ofLocal (SymPlGH.prodBitEncoding
      (bitizedEncoding encodeUnaryNat encodeUnaryNat_injective)
      (bitizedEncoding (encodeList (encodePair encodeNat encodeNat)) pinsWord_injective)))
      (fun g : PlanarCounting.Statement.GraphCode => (g.vertices, g.edges)) :=
    tm2_pullback h₁ id (fun _ => rfl) (fun _ => rfl)
  exact ((h₃.comp h₂).comp fp_readPins).congr fun _ => rfl

/-- The edge index of a bitized dart. -/
theorem fp_dartEdge : FP (bz dartWord dartWord_injective) BitEncoding.nat
    (fun a : ℕ × Bool => a.1) := by
  have h₁ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness dartWord dartWord_injective⟩
    ⟨PublicPairUnpacker.pairPolytimeWitness encodeNat encodeBool encodeNat_injective
      selfDelimiting_encodeBool.injective comma_not_mem_encodeNat'⟩
  have h₂ : FP (BitEncoding.ofLocal (SymPlGH.prodBitEncoding
      (bitizedEncoding encodeNat encodeNat_injective)
      (bitizedEncoding encodeBool selfDelimiting_encodeBool.injective)))
      (bz encodeNat encodeNat_injective) Prod.fst :=
    FP.ofLocalProgram (SymPlGH.Complexity.Structured.projectFirst _ _)
  have h₃ : FP (bz encodeNat encodeNat_injective) BitEncoding.nat id := by
    have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      ⟨AlphabetDecodeMachine.unbitizeInputWitness encodeNat encodeNat_injective⟩
      ⟨statementToNaturalPolytimeWitness⟩
    exact tm2_pullback h id (fun _ => rfl) (fun _ => rfl)
  have h₄ : FP (bz dartWord dartWord_injective) (BitEncoding.ofLocal (SymPlGH.prodBitEncoding
      (bitizedEncoding encodeNat encodeNat_injective)
      (bitizedEncoding encodeBool selfDelimiting_encodeBool.injective))) id :=
    tm2_pullback h₁ id (fun _ => rfl) (fun _ => rfl)
  exact (h₄.comp h₂).comp h₃

/-- Prescribing a colour at the source of the face edge is computed on
records. -/
theorem fp_addPinRecord (c : ℕ) :
    FP (bz recordWord recordWord_injective) (bz recordWord recordWord_injective)
        (addPinRecord c) := by
  have hsrc : FP (bz recordWord recordWord_injective) BitEncoding.nat
      (fun r : PinRecord => edgeSource r.1.edges r.2.2.1.1) :=
    ((((fp_recordGraphWord.comp fp_graphEdges).pair (fp_recordDartWord.comp fp_dartEdge)).comp
      (PlanarHom.PfaffianList.fp_at natPairs (0, 0))).comp
      (fp_fst BitEncoding.nat BitEncoding.nat))
  have hnew := (((hsrc.pair (fp_const _ BitEncoding.nat c)).pair
    (fp_recordPinsWord.comp fp_readPins)).comp
      (PlanarHom.ListMutationMachines.fp_cons natPairs)).comp fp_writePins
  exact (fp_setRecordPins hnew).congr fun r => rfl

/-- **One more pin on the face in polynomial time.** -/
theorem fp_addFacePin (c : Fin q) :
    FP (pinnedBits q) (pinnedBits q) (fun input => input.addFacePin c) := by
  refine tm2_pullback (fp_addPinRecord c.val) PinnedFaceInput.record
    (fun input => ?_) (fun input => ?_)
  · change SymPlGH.Bridge.encodeAlphabetWord (encodePinnedFaceInput input) =
      SymPlGH.Bridge.encodeAlphabetWord (recordWord input.record)
    rw [encodePinnedFaceInput_eq_record]
  · change SymPlGH.Bridge.encodeAlphabetWord (encodePinnedFaceInput (input.addFacePin c)) =
      SymPlGH.Bridge.encodeAlphabetWord (recordWord (addPinRecord c.val input.record))
    rw [encodePinnedFaceInput_eq_record, record_addFacePin]

end SymPlGH.Paper.Witnesses
