module

public import SymPlGH.Evaluation.Odd.Record.WordPieceCharts
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedLetterPass

/-!
# The identifications of the fused letters with the wire words at the unit (Lemma 15.16)Lemma

Lemma 15.17 (the fused letters are identified with the wire words by unitaries).

The opened map of a matching of coordinates carrying one passage to the other is read at the unit as `1 ⊗ E`, `E`
its permutation matrix (`RecordDatum.unitValC_permOMap`). So the identification of the fused letter of the left shore
with the wire word `[wireDual, wire]` is read as `1 ⊗ E` (`ResolvedChargedData.unitValC_fusedWireIso`), and that of the
fused letter of the right shore with `[wire, wireDual]` through the source as `1 ⊗ (U̅ ⊗ U)` reindexed
(`ResolvedChargedData.unitValC_fusedSourceIso`): both act on the reference factor as the identity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A matching of coordinates carrying one passage to the other is read at the unit as `1 ⊗ E`**, `E` its
permutation matrix. -/
theorem unitValC_permOMap {u v : List (Fin R.letters)} (e : WordIdx R.letterDim u ≃ WordIdx R.letterDim v)
    (he : ∀ (a : WordIdx R.letterDim u) (r r' : R.Reg) (b : WordIdx R.letterDim u),
      wordC R.passage v (e a, r) (r', e b) = wordC R.passage u (a, r) (r', b)) :
    R.unitValC laws (permOMap laws e) = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ
      (Matrix.of fun x y => if x = e y then (1 : L.K) else 0).map L.complexEmbedding := by
  unfold permOMap
  refine unitValC_ocomplete_of_natural laws _ fun q p => ?_
  rw [wordPassage_c, wordPassage_c]
  change ∑ x, wordC R.passage v q (p.1, x) * (if x = e p.2 then (1 : L.K) else 0) =
    ∑ y, (if q.1 = e y then (1 : L.K) else 0) * wordC R.passage u (y, q.2) p
  have hq : ∀ y, (q.1 = e y) ↔ (e.symm q.1 = y) := fun y => (Equiv.symm_apply_eq e).symm
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, hq, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have h := he (e.symm q.1) q.2 p.1 p.2
  rwa [Equiv.apply_symm_apply] at h

/-- **A map read as `1 ⊗ U` stays so when its target word is recast.** -/
theorem exists_unitValC_ocast_one_kron {u v v' : List (Fin R.letters)} (h : v = v') (f : R.OMap u v)
    {U : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) ℂ}
    (hf : R.unitValC laws f = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) :
    ∃ U' : Matrix (WordIdx R.letterDim v') (WordIdx R.letterDim u) ℂ,
      R.unitValC laws (ocast R rfl h f) = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U' := by
  subst h
  exact ⟨U, hf⟩

end RecordDatum

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders)

variable (laws : (X.adjoinWireDatum E false).Laws)

/-- **The identification of the fused letter of the left shore with the wire word is read at the unit as `1 ⊗ E`**
(Section 15), `E` the matching of their coordinates. -/
theorem unitValC_fusedWireIso :
    (X.adjoinWireDatum E false).unitValC laws (X.fusedWireIso E laws) = (1 : Matrix (X.adjoinWireDatum E false).Reg
      (X.adjoinWireDatum E false).Reg ℂ) ⊗ₖ
      (Matrix.of fun x y => if x = X.fusedWireEquiv E y then (1 : X.L.K) else 0).map X.L.complexEmbedding :=
  RecordDatum.unitValC_permOMap laws (X.fusedWireEquiv E) fun a r r' b => X.fusedWire_passage E a b r r'

end ResolvedChargedData

section FusedSource

open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

private theorem sum_pair_unit {α β : Type} [Fintype α] [Fintype β] {N : Type} [AddCommMonoid N]
    (f : α × (β × Unit) → N) : ∑ x, f x = ∑ a, ∑ b, f (a, (b, ())) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun b _ => by simp

private theorem sum_single_unit {α : Type} [Fintype α] {N : Type} [AddCommMonoid N] (f : α × Unit → N) :
    ∑ x, f x = ∑ a, f (a, ()) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => by simp

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **The identification of the fused letter of the right shore with the wire word through the source is read at the
unit as `1 ⊗ (U̅ ⊗ U)`** (Lemma 15.16), reindexed (`fusedSourceMat_eq`), for a source natural from the right
carriers of grades `1` and `N − 1` to the left ones. -/
theorem unitValC_fusedSourceIso (laws : (X.adjoinWireDatum E false).Laws) (hper : 1 < period)
    {U : Matrix (Fin qP) (Fin qP) ℂ} (h₁ : FrobCodeFamily.Carrier.Hom (V 1) (W 1) U)
    (h₂ : FrobCodeFamily.Carrier.Hom (V (period - 1)) (W (period - 1)) (U.map star))
    {UL : Matrix (Fin qP) (Fin qP) X.L.K} (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = U i j) :
    (X.adjoinWireDatum E false).unitValC laws (X.fusedSourceIso R E laws UL) =
      (1 : Matrix (X.adjoinWireDatum E false).Reg (X.adjoinWireDatum E false).Reg ℂ) ⊗ₖ
        (X.fusedSourceMat R E UL).map X.L.complexEmbedding := by
  show (X.adjoinWireDatum E false).unitValC laws (RecordDatum.ocomplete laws (X.fusedSourceMat R E UL)) = _
  have hd : X.base.dual (Charged.dletter period false (ExpansionTable.pairDegV period false)) =
      Charged.dletter period false Degree.negOne :=
    (X.dual_wireLetter false).trans (congrArg _ Degree.neg_one_eq)
  have hUcL : ∀ i j, X.L.complexEmbedding ((UL.map (X.adjoinWireDatum E false).conj) i j) = (U.map star) i j :=
    fun i j => (laws.conj_embedding (UL i j)).trans (congrArg (starRingEnd ℂ) (hUL i j))
  have hc₁ := X.base_passage_natural R (frobCharged_true_one V W)
    ((congrArg (fun l => frobChargedCarrier period V W (Charged.chargeOf period l)) hd).trans
      (frobCharged_false_negOne V W)) h₂ hUcL
  have hc₂ := X.base_passage_natural R (x' := Charged.dletter period false (ExpansionTable.pairDegV period false))
    (frobCharged_true_negOne V W hper) (frobCharged_false_one V W hper) h₁ hUL
  refine RecordDatum.unitValC_ocomplete_of_natural laws _ fun q p => ?_
  rw [wordPassage_c, wordPassage_c]
  obtain ⟨⟨a₀, a₁, ⟨⟩⟩, r⟩ := q
  obtain ⟨r', z, ⟨⟩⟩ := p
  have key := wordC_pair_natural X.base.passage _ _ hc₁ hc₂ a₀ a₁ r r' (X.fusedCoord E 1 z).1
    (X.fusedCoord E 1 z).2.1
  calc ∑ x, wordC (fun a => ((X.adjoinWireDatum E false).refPassage laws a).c)
          [RecordDatum.wireDual, RecordDatum.wire] ((a₀, (a₁, ())), r) (r', x) * X.fusedSourceMat R E UL x (z, ())
      = ∑ x₁, ∑ x₂, wordC (fun a => ((X.adjoinWireDatum E false).refPassage laws a).c)
          [RecordDatum.wireDual, RecordDatum.wire] ((a₀, (a₁, ())), r) (r', (x₁, (x₂, ()))) *
            X.fusedSourceMat R E UL (x₁, (x₂, ())) (z, ()) := sum_pair_unit _
    _ = ∑ x₁, ∑ x₂, wordC X.base.passage
          [X.base.dual (Charged.dletter period false (ExpansionTable.pairDegV period false)),
            Charged.dletter period false (ExpansionTable.pairDegV period false)]
          ((a₀, (a₁, ())), r) (r', (x₁, (x₂, ()))) *
            ((UL.map (X.adjoinWireDatum E false).conj) x₁ (X.fusedCoord E 1 z).1 *
              UL x₂ (X.fusedCoord E 1 z).2.1) :=
        Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
          congrArg₂ (· * ·) (X.adjoinWire_wordC_wireWord R E _ _) rfl
    _ = ∑ w₁, ∑ w₂, ((UL.map (X.adjoinWireDatum E false).conj) a₀ w₁ * UL a₁ w₂) *
          wordC X.base.passage [Charged.dletter period true Degree.one, Charged.dletter period true Degree.negOne]
            ((w₁, (w₂, ())), r) (r', ((X.fusedCoord E 1 z).1, ((X.fusedCoord E 1 z).2.1, ()))) := key
    _ = ∑ w, ((UL.map (X.adjoinWireDatum E false).conj) a₀ w.1 * UL a₁ w.2.1) *
          wordC X.base.passage [Charged.dletter period true Degree.one, Charged.dletter period true Degree.negOne]
            (w, r) (r', X.fusedCoord E 1 z) := Eq.symm (sum_pair_unit _)
    _ = ∑ y₀, ((UL.map (X.adjoinWireDatum E false).conj) a₀ (X.fusedCoord E 1 y₀).1 *
          UL a₁ (X.fusedCoord E 1 y₀).2.1) *
          wordC X.base.passage [Charged.dletter period true Degree.one, Charged.dletter period true Degree.negOne]
            (X.fusedCoord E 1 y₀, r) (r', X.fusedCoord E 1 z) :=
        Eq.symm (Equiv.sum_comp (X.fusedCoord E 1) fun w =>
          ((UL.map (X.adjoinWireDatum E false).conj) a₀ w.1 * UL a₁ w.2.1) *
            wordC X.base.passage [Charged.dletter period true Degree.one, Charged.dletter period true Degree.negOne]
              (w, r) (r', X.fusedCoord E 1 z))
    _ = ∑ y₀, X.fusedSourceMat R E UL ((a₀, (a₁, ())) : WordIdx _ _) (y₀, ()) *
          (X.adjoinWireDatum E false).passage (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2))
            (y₀, r) (r', z) :=
        Finset.sum_congr rfl fun y₀ _ =>
          congrArg₂ (· * ·) rfl (Eq.symm (X.adjoinWire_passage_fused1 R E y₀ z r r'))
    _ = ∑ y₀, X.fusedSourceMat R E UL ((a₀, (a₁, ())) : WordIdx _ _) (y₀, ()) *
          wordC (fun a => ((X.adjoinWireDatum E false).refPassage laws a).c)
            [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)] ((y₀, ()), r) (r', (z, ())) :=
        Finset.sum_congr rfl fun y₀ _ =>
          congrArg₂ (· * ·) rfl (Eq.symm (ChargedInputData.wordC_singleton _ _ _ _ _ _))
    _ = _ := Eq.symm (sum_single_unit _)

end ResolvedChargedData

end FusedSource

end SymPlGH.Evaluation.Odd.Record
