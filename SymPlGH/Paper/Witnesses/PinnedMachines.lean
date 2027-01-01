module

public import SymPlGH.Paper.Witnesses.RankOneParse

/-!
# Polynomial-time computation on pinned plane inputs

The input word of a pinned plane input (`encodePinnedFaceInput`) determines
the input (`encodePinnedFaceInput_injective`), so its bitized form is a bit
encoding of pinned plane inputs (`pinnedBits`). Pinned one-face evaluation,
and every polynomial-time algorithm on input words with an exact field value,
is the same as a polynomial-time machine from `pinnedBits` to the binary
encoding of the field (`fp_of_hasPolynomialTimeAlgorithm`,
`hasPolynomialTimeAlgorithm_of_fp`), where the machines compose.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity
open SymPlGH.Bridge

/-! ### The input word determines the input -/

theorem PinnedFaceInput.record_injective {q : ℕ} :
    Function.Injective (PinnedFaceInput.record (q := q)) := by
  rintro ⟨g, hv, ⟨row, nodup, mem⟩, hc, hgz, face, pins, hcof⟩
    ⟨g', hv', ⟨row', nodup', mem'⟩, hc', hgz', face', pins', hcof'⟩ h
  simp only [PinnedFaceInput.record, PinnedFaceInput.pinPairs, Prod.mk.injEq] at h
  obtain ⟨rfl, hrows, hface, hpins⟩ := h
  have hdart : Function.Injective fun a : PlanarHom.MultiGraph.Kasteleyn.Dart
      (Fin g.edges.length) =>
      (a.1.val, a.2) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) h.2
  have hrow : row = row' := by
    have h₁ := (List.map_injective_iff.mpr (List.map_injective_iff.mpr hdart)) hrows
    exact List.ofFn_injective h₁
  have hf : face = face' := by
    obtain ⟨h₁, h₂⟩ := hface
    exact Prod.ext (Fin.ext h₁) h₂
  have hpin : Function.Injective fun p : Fin g.vertices × Fin q => (p.1.val, p.2.val) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hp : pins = pins' := (List.map_injective_iff.mpr hpin) hpins
  subst hrow hf hp
  rfl

theorem selfDelimiting_encodeGraphCode : SelfDelimiting encodeGraphCode := by
  intro a b t₁ t₂ h
  have hpair := selfDelimiting_encodePair_of_noComma encodeUnaryNat pinsWord
      encodeUnaryNat_injective
    (fun n => by simp [encodeUnaryNat]) selfDelimiting_pinsWord (a.vertices, a.edges)
    (b.vertices, b.edges) t₁ t₂ h
  obtain ⟨hab, ht⟩ := hpair
  obtain ⟨av, ae⟩ := a
  obtain ⟨bv, be⟩ := b
  simp only [Prod.mk.injEq] at hab
  obtain ⟨rfl, rfl⟩ := hab
  exact ⟨rfl, ht⟩

theorem recordWord_injective : Function.Injective recordWord :=
  encodePair_injective_of_selfDelimiting _ _ selfDelimiting_encodeGraphCode restWord_injective

theorem encodePinnedFaceInput_injective {q : ℕ} :
    Function.Injective (encodePinnedFaceInput (q := q)) := by
  intro a b h
  rw [encodePinnedFaceInput_eq_record, encodePinnedFaceInput_eq_record] at h
  exact PinnedFaceInput.record_injective (recordWord_injective h)

/-! ### The bit encoding of pinned inputs -/

/-- The bitized input word of a pinned plane input. -/
abbrev pinnedBits (q : ℕ) : PlanarHom.Complexity.BitEncoding (PinnedFaceInput q) :=
  BitEncoding.ofLocal (bitizedEncoding encodePinnedFaceInput encodePinnedFaceInput_injective)

/-- A polynomial-time algorithm on input words with an exact field value is a
polynomial-time machine from the bitized input to the binary field encoding. -/
theorem fp_of_hasPolynomialTimeAlgorithm {q : ℕ} (L : ExactFieldPresentation)
    {f : PinnedFaceInput q → L.K}
    (alg : PlanarCounting.Statement.HasPolynomialTimeAlgorithm encodePinnedFaceInput
      (encodeValue L) f) :
    FP (pinnedBits q) (numberFieldEncoding L.planarHomBasis) f := by
  have h₁ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness encodePinnedFaceInput
      encodePinnedFaceInput_injective⟩ alg
  have h₂ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses h₁ L.planar_hom_answer_reader
  exact tm2_pullback h₂ id (fun _ => rfl) (fun _ => rfl)

/-- A polynomial-time machine from the bitized input to the binary field
encoding is a polynomial-time algorithm on input words. -/
theorem hasPolynomialTimeAlgorithm_of_fp {q : ℕ} (L : ExactFieldPresentation)
    {f : PinnedFaceInput q → L.K}
    (h : FP (pinnedBits q) (numberFieldEncoding L.planarHomBasis) f) :
    PlanarCounting.Statement.HasPolynomialTimeAlgorithm encodePinnedFaceInput
      (encodeValue L) f := by
  have h₁ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetMachine.bitizeOutputWitness encodePinnedFaceInput encodePinnedFaceInput_injective⟩ h
  have h₂ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses h₁ L.planar_hom_answer_writer
  exact tm2_pullback h₂ id (fun _ => rfl) (fun _ => rfl)

/-- Pinned one-face evaluation as a polynomial-time machine on `pinnedBits`. -/
theorem pinnedOneFaceEvaluation_iff_fp {q : ℕ} (P : Presentation q) :
    PinnedOneFaceEvaluation P ↔
      FP (pinnedBits q) (numberFieldEncoding P.field.planarHomBasis) (pinnedValue P) :=
  ⟨fp_of_hasPolynomialTimeAlgorithm P.field, hasPolynomialTimeAlgorithm_of_fp P.field⟩

end SymPlGH.Paper.Witnesses
