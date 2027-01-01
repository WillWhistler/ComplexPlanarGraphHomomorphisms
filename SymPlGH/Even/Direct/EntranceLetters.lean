module

public import SymPlGH.Even.Direct.EntrancePacketLetter
public import SymPlGH.Even.Direct.EntranceRechart
public import SymPlGH.Problem.ReferenceFieldCoefficients
public import SymPlGH.Problem.ConjugateClosedExtension
public import SymPlGH.Problem.NativeSource.NativeSourceOneSegmentRoster
public import SymPlGH.Structure.Sheet.Extension
public import SymPlGH.Problem.Native.NativeSelectedBankPacket
public import SymPlGH.Problem.NativeRight.NativeRightEntranceCarriers

/-!
# The letters of a finite family of packets over one exact overfield

See Theorem 14.1. The table is fixed with the datum:
its letters are a finite family of packets (Section 14). Every packet has algebraic orthonormal
coordinates of the range of its placed projector (`NativePacketCut.exists_algebraicChart`). The
finitely many coordinates are adjoined to a given exact field `F₀` containing the field of the
datum (for the record, the field of the record frame), and the result is closed under complex
conjugation, which gives the star of the table.

* `exists_segmentLetters`: for a finite family of packets and an exact field `F₀` over the field
  of the datum, an exact conjugation-closed field `K` over `F₀` and an entrance letter over `K`
  for every packet, on its own physical word with its own current word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.GHStatement FieldReaderCycle MarkedRectangularOperator
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {U : Type} {lc rc : Fin q ↪ Fin q ⊕ Fin q}
  {source : U → PlacedCheckerboardSource (P := P) (I := Fin q) R false true lc rc P.field.complexEmbedding}

set_option maxHeartbeats 1000000 in
/-- **The letters of a finite family of packets** (Theorem 14.1): an exact field `K` closed
under conjugation, containing `F₀` compatibly with the complex embeddings, and an entrance
letter over `K` for every packet of the family. -/
theorem exists_segmentLetters {Key : Type} [Fintype Key] (seg : Key → NativeOriginalSegment source)
    (hl : ∀ j, lc j = Sum.inl j) (hr : ∀ j, rc j = Sum.inr j)
    (F₀ : ExactFieldPresentation) (lift : P.field.K →ₐ[ℚ] F₀.K)
    (keep : ∀ z, F₀.complexEmbedding (lift z) = P.field.complexEmbedding z) :
    ∃ (K : ExactFieldPresentation) (old : F₀.K →ₐ[ℚ] K.K) (_ : StarRing K.K),
      (∀ z, K.complexEmbedding (old z) = F₀.complexEmbedding z) ∧
      (∀ z, K.complexEmbedding (star z) = star (K.complexEmbedding z)) ∧
      ∃ letter : Key → EntranceLetter R (old.toRingHom.comp lift.toRingHom),
        ∀ k, (letter k).fine = List.ofFn (seg k).word ∧ (letter k).current = List.ofFn (seg k).currents ∧
          ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (eX : S ≃ Fin (letter k).dim)
            (J : Matrix (Fin (seg k).arity → Fin q ⊕ Fin q) S ℂ),
            Jᴴ * J = 1 ∧ J * Jᴴ = (seg k).packet.cut.chart * (seg k).packet.cut.chartᴴ ∧
            (∀ (a : Fin (letter k).dim) y, K.complexEmbedding ((letter k).embed a (List.ofFn y)) = J y (eX.symm a)) ∧
            ∀ s j i a b, K.complexEmbedding ((letter k).pass s j i a b) =
              natBlock (reindexPassage eX (Equiv.refl (Fin q))
                (transportCodePassage (Jᴴ * (seg k).packet.cut.chart) (packetPassage (seg k).packet s).operator))
                j i a b := by
  classical
  have chart := fun k => (seg k).packet.cut.exists_algebraicChart (fun x => P.field.isAlgebraic_complexEmbedding x)
  choose S fS dS J iso range alg using chart
  let _ : ∀ k, Fintype (S k) := fS
  let I := Σ k, (Fin (seg k).arity → Fin q ⊕ Fin q) × S k
  obtain ⟨R₁, old₁, weight, -, old_read, weightRead, -⟩ :=
    SymPlGH.exists_exact_referenceCoefficients (instructions := 0) F₀ SymPlGH.Bridge.qbarComplexEmbedding
      (fun i : I => J i.1 i.2.1 i.2.2) (fun i => i.elim0) (fun i => alg i.1 i.2.1 i.2.2) (fun i => i.elim0)
  let K := R₁.conjugateExtension
  let m := R₁.conjugateExtensionMap
  let conj := conjugateClosedExactFieldConj R₁.extensionConstants
  have compat : ∀ z, K.complexEmbedding (conj z) = star (K.complexEmbedding z) :=
    conjugateClosedExactFieldConj_complex R₁.extensionConstants
  let st : StarRing K.K := starOfConj K.complexEmbedding conj compat
  have keepK : ∀ z, K.complexEmbedding ((m.comp old₁) z) = F₀.complexEmbedding z := by
    intro z
    change SymPlGH.Bridge.qbarComplexEmbedding (R₁.intoQbar (old₁ z)) =
      SymPlGH.Bridge.qbarComplexEmbedding (F₀.intoQbar z)
    rw [old_read]
  refine ⟨K, m.comp old₁, st, keepK, compat, ?_⟩
  let ι := (m.comp old₁).toRingHom.comp lift.toRingHom
  have hι : ∀ z, K.complexEmbedding (ι z) = P.field.complexEmbedding z := by
    intro z
    change K.complexEmbedding ((m.comp old₁) (lift z)) = _
    rw [keepK, keep]
  let E : ∀ k, S k → (Fin (seg k).arity → Fin q ⊕ Fin q) → K.K := fun k a y => m (weight ⟨k, (y, a)⟩)
  have read : ∀ k a y, K.complexEmbedding (E k a y) = J k y a := by
    intro k a y
    change SymPlGH.Bridge.qbarComplexEmbedding (R₁.intoQbar (weight ⟨k, (y, a)⟩)) = _
    exact weightRead ⟨k, (y, a)⟩
  refine ⟨fun k => NativeMarkedSourcePacket.entranceLetter ι ((seg k).packet.rechart (J k) (iso k) (range k))
    compat hι (Fintype.equivFin (S k)) (E k) (read k) hl hr, fun k => ⟨rfl, rfl, S k, inferInstance, inferInstance,
      Fintype.equivFin (S k), J k, iso k, range k, ?_, ?_⟩⟩
  · intro a y
    have e := listChart_ofFn (Fintype.equivFin (S k)) (E k) (show a.val < Fintype.card (S k) from a.isLt) y
    change K.complexEmbedding (listChart (Fintype.equivFin (S k)) (E k) a.val (List.ofFn y)) = _
    rw [e, read]
    rfl
  · intro s j i a b
    change K.complexEmbedding (numberedEntry ι (Fintype.equivFin (S k))
      (packetPassage ((seg k).packet.rechart (J k) (iso k) (range k)) s) (E k) j i a b) = _
    rw [map_numberedEntry ι compat hι _ _ (E k) (read k)]
    cases s <;> rfl

section Datum

variable [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

/-- **The letter keys of an even datum** (Section 14): the carries `W` with their source paths, the
currents of `Bank_L`, and the currents of `Bank_R`. -/
abbrev EntranceLetterKey (period phasePeriod : ℕ) (DL : NativeBankShoreData L) (DR : NativeBankShoreData T) :=
    RightCarryLabel period phasePeriod ⊕ (DL.Label ⊕ DR.Label)

noncomputable instance : Fintype (EntranceLetterKey D period phasePeriod DL DR) :=
  have : Finite DL.Label := ActualCurrentBank.finite DL.finiteHost
  have : Finite DR.Label := ActualCurrentBank.finite DR.finiteHost
  Fintype.ofFinite _

/-- The number of a letter key in the table (Theorem 14.1: the alphabet is fixed with the datum). -/
noncomputable def letterIndex (k : EntranceLetterKey D period phasePeriod DL DR) : ℕ :=
  (Fintype.equivFin _ k).val

/-- **The packet of a letter key** (for Lemma 14.20): a carry is the selected right carrier
of its label (`RightEntranceCarriers.original`); a current of a bank is its selected bank packet at
the global source one, the right bank read through the mirror source (`SelectedBankPacket.onLeft`,
`SelectedBankPacket.onRight`). -/
def entranceSegment : EntranceLetterKey D period phasePeriod DL DR →
    NativeOriginalSegment (C.source DL.control)
  | .inl tag => C.original DL.control tag
  | .inr (.inl x) =>
    ⟨nativeSourceOne C.large, nativeSourceOne C.large, _, neutralChannelWord false, 0, Fin L.split.blockCount,
      (DL.selectedBankPacket DR.control x (C.source DL.control (nativeSourceOne C.large))).onLeft⟩
  | .inr (.inr x) =>
    ⟨nativeSourceOne C.large, nativeSourceOne C.large, _, neutralChannelWord true, 0, Fin T.split.blockCount,
      (DR.selectedBankPacket DL.control x
        ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).onRight⟩

end Datum

end SymPlGH.Record.Direct
