module

public import SymPlGH.Even.Direct.EntranceLetters
public import SymPlGH.Problem.Native.NativeBankPathPacket
public import SymPlGH.Problem.Native.NativeBankPathPacketRight

/-!
# The letters of the replay table with the pads of the encoding

See Section 14. Besides the carries `W` and the bank
currents at the source `1`, the encoding of Lemma 14.20 uses the pads `N_t[a → b]`: the identity current
of the bank of the shore `t` on the source path `a → b`. An encoded segment `N_t[1 → a] ⊗ X ⊗ N_t[b → 1]`
is a word based at the source `1`.

* `EntranceTableKey`: the letter keys of `EntranceLetterKey`, the pads `(t, a, b)` and the field currents
  `FieldCurrentKey` (a bank current with the first source `u ≠ 1` of its path `u → 1`, Lemma 14.20).
* `entranceTableSegment`: the packet of each key; the pads of the shore L are the identity current of
  `Bank_L` on the path (`leftIdentitySourcePath`), those of the shore R the identity current of `Bank_R`
  (`rightIdentitySourcePath`); a field current is a selected bank current on its path
  (`SelectedBankPathPacket.onLeft`, `SelectedBankPathPacket.onRight`).
* `exists_entranceTableLetters`: one exact conjugation-closed overfield and a letter for every key.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.GHStatement FieldReaderCycle
  MarkedRectangularOperator
open scoped BigOperators Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

/-- **The field-current keys** (Section 14): a current of `Bank_L` or of `Bank_R` with the first source
`u` of its path `u → 1`, `u` not the source `1`. -/
abbrev FieldCurrentKey (period phasePeriod : ℕ) (DL : NativeBankShoreData L) (DR : NativeBankShoreData T) :=
  (DL.Label × {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1}) ⊕
    (DR.Label × {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1})

/-- **The letter keys of the replay table** (Section 14): the carries, the bank currents, the
pads `(t, a, b)` of the shore `t` on the source path `a → b`, and the field currents on a path `u → 1`. -/
abbrev EntranceTableKey (period phasePeriod : ℕ) (DL : NativeBankShoreData L) (DR : NativeBankShoreData T) :=
  EntranceLetterKey D period phasePeriod DL DR ⊕
    ((Bool × NativeSourceUnit period phasePeriod × NativeSourceUnit period phasePeriod) ⊕
      FieldCurrentKey D period phasePeriod DL DR)

noncomputable instance : Fintype (EntranceTableKey D period phasePeriod DL DR) :=
  have : Finite DL.Label := ActualCurrentBank.finite DL.finiteHost
  have : Finite DR.Label := ActualCurrentBank.finite DR.finiteHost
  Fintype.ofFinite _

/-- A key: the identity current of `Bank_L`. -/
instance : Nonempty (EntranceTableKey D period phasePeriod DL DR) := ⟨.inl (.inr (.inl DL.identityBankLabel))⟩

/-- The number of a key in the table. -/
noncomputable def tableLetterIndex (k : EntranceTableKey D period phasePeriod DL DR) : ℕ :=
  (Fintype.equivFin _ k).val

omit [Nonempty (Fin q)] in
/-- The table letter index is injective. -/
theorem tableLetterIndex_injective :
    Function.Injective (tableLetterIndex D DL DR (period := period) (phasePeriod := phasePeriod)) :=
  fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)

/-- **The packet of a key** (for Lemma 14.20): a carry or a bank current as in `entranceSegment`; a
pad of the shore L is the identity current of `Bank_L` on its path, a pad of the shore R that of
`Bank_R`; a field current is its current of `Bank_L` on the path `u → 1`, or its current of `Bank_R` read
between the mirror sources (Lemma 14.13). -/
def entranceTableSegment : EntranceTableKey D period phasePeriod DL DR →
    NativeOriginalSegment (C.source DL.control)
  | .inl k => entranceSegment D DL DR C k
  | .inr (.inl (false, a, b)) =>
    ⟨a, b, _, neutralChannelWord false, 0, Fin L.split.blockCount,
      DL.leftIdentitySourcePath DR.control (C.source DL.control) a b⟩
  | .inr (.inl (true, a, b)) =>
    ⟨a, b, _, neutralChannelWord true, 0, Fin T.split.blockCount,
      (DR.rightIdentitySourcePath DL.control (C.source DL.control) a b).1⟩
  | .inr (.inr (.inl (x, u))) =>
    ⟨u.val, nativeSourceOne C.large, _, neutralChannelWord false, 0, Fin L.split.blockCount,
      (DL.selectedBankPathPacket DR.control x (C.source DL.control u.val)
        (C.source DL.control (nativeSourceOne C.large))).onLeft⟩
  | .inr (.inr (.inr (y, u))) =>
    ⟨u.val, nativeSourceOne C.large, _, neutralChannelWord true, 0, Fin T.split.blockCount,
      (DR.selectedBankPathPacket DL.control y ((C.source DL.control u.val).mirrorSource DL.control)
        ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).onRight⟩

/-- **The letters of the replay table over one exact overfield** (Section 14): for an exact field
`F₀` over the field of the datum, an exact conjugation-closed field
`K` over `F₀` and an entrance letter over `K` for every key, on the physical word and with the
current word of its packet. -/
theorem exists_entranceTableLetters (F₀ : ExactFieldPresentation) (lift : D.presentation.field.K →ₐ[ℚ] F₀.K)
    (keep : ∀ z, F₀.complexEmbedding (lift z) = D.presentation.field.complexEmbedding z) :
    ∃ (K : ExactFieldPresentation) (old : F₀.K →ₐ[ℚ] K.K) (_ : StarRing K.K),
      (∀ z, K.complexEmbedding (old z) = F₀.complexEmbedding z) ∧
      (∀ z, K.complexEmbedding (star z) = star (K.complexEmbedding z)) ∧
      ∃ letter : EntranceTableKey D period phasePeriod DL DR →
          EntranceLetter D.residuePalette (old.toRingHom.comp lift.toRingHom),
        ∀ k, (letter k).fine = List.ofFn (entranceTableSegment D DL DR C k).word ∧
          (letter k).current = List.ofFn (entranceTableSegment D DL DR C k).currents ∧
          ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (eX : S ≃ Fin (letter k).dim)
            (J : Matrix (Fin (entranceTableSegment D DL DR C k).arity → Fin q ⊕ Fin q) S ℂ),
            Jᴴ * J = 1 ∧ J * Jᴴ = (entranceTableSegment D DL DR C k).packet.cut.chart *
              (entranceTableSegment D DL DR C k).packet.cut.chartᴴ ∧
            (∀ (a : Fin (letter k).dim) y, K.complexEmbedding ((letter k).embed a (List.ofFn y)) = J y (eX.symm a)) ∧
            ∀ s j i a b, K.complexEmbedding ((letter k).pass s j i a b) =
              natBlock (reindexPassage eX (Equiv.refl (Fin q))
                (transportCodePassage (Jᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart)
                  (packetPassage (entranceTableSegment D DL DR C k).packet s).operator)) j i a b :=
  exists_segmentLetters (entranceTableSegment D DL DR C) (fun _ => rfl) (fun _ => rfl) F₀ lift keep

end SymPlGH.Record.Direct
