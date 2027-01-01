module

public import SymPlGH.Even.Direct.Table.TableCodeSquares
public import SymPlGH.Even.Support.GateDual
public import SymPlGH.Even.Support.GateTable

/-!
# The gate squares of the codes from the cubes of the packets

See Section 14. The gate square of a code
and a strand at a numbered letter, in the blocks of the table, is the cube of the packet of its key for the code, read
in the coordinates of the letter (`EvenTableLetters.letterGate_of_packetCube`). The dual letter has the gate square of
the reversed path: the blocks of the letter resolve the identity and the dual letter carries their mates
(`LetterGate.dual_of_unitary`). So the gate squares of the codes (`EvenTableLetters.CodeGates`) follow from the cubes
of the packets of all keys for the two codes other than the class code (`EvenTableLetters.codeGates_of_packetCubes`).

* `EvenTableLetters.PacketCodeCube`: the cube of the packet of a key for a code and a strand.
* `EvenTableLetters.letterGate_of_packetCube`, `EvenTableLetters.codeGates_of_packetCubes`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Even.Support FieldReaderCycle
open scoped Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The cube of the packet of a key for a code** (for Lemma 14.13): the passage of the strand `s`
through the packet of
the key `k` and the passage of the code `c` through it braid, with the passages `c^t` of the code through the strand
at the first and at the last source of the packet. -/
def PacketCodeCube (c : ℕ) (s : Bool) (k : EntranceTableKey D period phasePeriod DL DR) : Prop :=
  successiveCablePassage (packetPassage (entranceTableSegment D DL DR C k).packet s).operator
      (E.codeReads k (codeOfNat c)).operator *
      (E.codeStrand s (entranceTableSegment D DL DR C k).first (codeOfNat c) ⊗ₖ
        (1 : Matrix (entranceTableSegment D DL DR C k).Index (entranceTableSegment D DL DR C k).Index ℂ)) =
    ((1 : Matrix (entranceTableSegment D DL DR C k).Index (entranceTableSegment D DL DR C k).Index ℂ) ⊗ₖ
        E.codeStrand s (entranceTableSegment D DL DR C k).last (codeOfNat c)) *
      successiveCablePassage (E.codeReads k (codeOfNat c)).operator
        (packetPassage (entranceTableSegment D DL DR C k).packet s).operator

/-- The source path of the letter of a key is the path of its packet. -/
theorem letterPath_key (k : EntranceTableKey D period phasePeriod DL DR) :
    E.letterPath (tableLetterIndex D DL DR k) =
      ((entranceTableSegment D DL DR C k).first.val.val, (entranceTableSegment D DL DR C k).last.val.val) := by
  simp only [letterPath, keyPath, keyAt_index _ (defaultKey D DL DR C) (tableLetterIndex_injective D DL DR) k]

/-- **The gate square of the letter of a key from the cube of its packet** (for Lemma 14.13): the cube of the
packet for the code `c` and the strand `s`, read in the coordinates of the letter, is the gate square of the letter
in the blocks of the table, between the passages of the code through the strand at the two ends of its path. -/
theorem letterGate_of_packetCube (c : ℕ) (s : Bool) (k : EntranceTableKey D period phasePeriod DL DR)
    (cube : E.PacketCodeCube c s k) :
    LetterGate E.dim q (E.codeSize c) (mapBlocks E.K.complexEmbedding (E.pass s))
      (mapBlocks E.K.complexEmbedding (E.codePass c)) (tableLetterIndex D DL DR k, false)
      (E.codePassage c s (letterPathOf E.letterPath (tableLetterIndex D DL DR k, false)).1)
      (E.codePassage c s (letterPathOf E.letterPath (tableLetterIndex D DL DR k, false)).2) := by
  have path : letterPathOf E.letterPath (tableLetterIndex D DL DR k, false) =
      ((entranceTableSegment D DL DR C k).first.val.val, (entranceTableSegment D DL DR C k).last.val.val) := by
    simp only [letterPathOf, Bool.false_eq_true, ite_false]
    exact E.letterPath_key k
  rw [path]
  refine gateCube_of_matrixCube ((E.J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart)
    (keyTransport_iso D DL DR C E.S E.J E.range k) (E.eX k) (E.Ts.eZ (codeOfNat c))
    (packetPassage (entranceTableSegment D DL DR C k).packet s).operator (E.codeReads k (codeOfNat c)).operator
    (E.codeStrand s (entranceTableSegment D DL DR C k).first (codeOfNat c))
    (E.codeStrand s (entranceTableSegment D DL DR C k).last (codeOfNat c)) cube (tableLetterIndex D DL DR k, false)
    (E.dim_index k) ?_ ?_ _ _ ?_ ?_
  · intro j i u v
    change E.K.complexEmbedding (keyedPass (tableLetterIndex D DL DR) E.letter s (tableLetterIndex D DL DR k, false)
      j i u v) = _
    rw [keyedPass_index _ E.letter (tableLetterIndex_injective D DL DR) s k false]
    exact E.passRead k s j i u v
  · intro j i u v
    exact E.codePass_key c k j i u v
  · intro f x l y
    rw [E.codePassage_fin, E.sourceAt_val]
  · intro f x l y
    rw [E.codePassage_fin, E.sourceAt_val]

/-- **The gate squares of the codes from the cubes of the packets** (for Lemma 14.13): if the packet
of every key has the
cube of the two codes other than the class code with both strands, every oriented letter has the gate square of its
path; the dual letters by `LetterGate.dual_of_unitary`, with the magic laws and the mates of the table. -/
theorem codeGates_of_packetCubes
    (cubes : ∀ c ≤ 2, c ≠ 2 → ∀ (s : Bool) (k : EntranceTableKey D period phasePeriod DL DR), E.PacketCodeCube c s k) :
    E.CodeGates := by
  intro c hc hc2 s a ha
  obtain ⟨k, hk⟩ := (E.mem_oldLetters a.1).mp ha
  obtain ⟨n, o⟩ := a
  simp only at hk
  subst hk
  have base := E.letterGate_of_packetCube c s k (cubes c hc hc2 s k)
  cases o
  · exact base
  · have uA := blockUnitary_of_magic (MagicBlocks.map E.K.complexEmbedding E.star_emb (E.magic s))
      (tableLetterIndex D DL DR k, false) ha
    have uP := blockUnitary_of_magic (MagicBlocks.map E.K.complexEmbedding E.star_emb (E.codeMagic c))
      (tableLetterIndex D DL DR k, false) ha
    exact base.dual_of_unitary uA uP
      (fun j i r t => congrArg E.K.complexEmbedding (E.mate s (tableLetterIndex D DL DR k, false) ha j i r t))
      (fun j i r t => congrArg E.K.complexEmbedding (E.codeMate c (tableLetterIndex D DL DR k, false) ha j i r t))

end EvenTableLetters

end SymPlGH.Record.Direct
