module

public import SymPlGH.Evaluation.Odd.Record.HostFactorMoves
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartCut
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderCarried

/-!
# A complex matrix passing the pair passage passes the host of the bent wire datum (Lemmas 15.17 and 13.19)

Lemmas 15.17 and 13.19 (crossings extend to words by cabling), Lemma 15.17 (the passage of the fused
letter is that of the wire word letter by letter).

A complex matrix `M` on the reference passes a passage `c` when `c (M ⊗ 1) = (1 ⊗ M) c`, in coordinates
`∑_u c_(y v, u z) M_(u u') = ∑_(v') M_(v v') c_(y v', u' z)` (`matPassesC_iff`). Passing two words gives passing
their juxtaposition (`wordC_matPassesC_append`), and passing is read through a matching of coordinates
(`matPassesC_of_equiv`). If `M` passes the passage of the frame through the pair word of the fused letter of the left
shore, it passes the wire pair `[wᵛ, w]` of the bent wire datum (`ResolvedChargedData.bendWire_wirePair_matPassesC`),
hence every juxtaposition of wire pairs, and the right cut of `M` through such a word is `M ⊗ 1`
(`ResolvedChargedData.rightCutMat_bendWire_wirePairs`). No entry of `M` need lie in the field of the record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
open scoped Kronecker

section Generic

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **A complex matrix passes a passage**, in coordinates. -/
def MatPassesC {Y : Type} (c : Matrix (Y × Λ) (Λ × Y) ℂ) (M : Matrix Λ Λ ℂ) : Prop :=
  ∀ y v u' z, ∑ u, c (y, v) (u, z) * M u u' = ∑ v', M v v' * c (y, v') (u', z)

/-- A complex matrix passes `M` iff the passage `c` intertwines `M ⊗ 1` and `1 ⊗ M`. -/
theorem matPassesC_iff {Y : Type} [Fintype Y] [DecidableEq Y] (c : Matrix (Y × Λ) (Λ × Y) ℂ) (M : Matrix Λ Λ ℂ) :
    MatPassesC c M ↔ c * (M ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ M) * c := by
  have hl : ∀ y v u' z, (c * (M ⊗ₖ (1 : Matrix Y Y ℂ))) (y, v) (u', z) = ∑ u, c (y, v) (u, z) * M u u' := by
    intro y v u' z
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single z]
    · simp [Matrix.kroneckerMap_apply]
    · intro b _ hb; simp [Matrix.kroneckerMap_apply, hb]
    · simp
  have hr : ∀ y v u' z, (((1 : Matrix Y Y ℂ) ⊗ₖ M) * c) (y, v) (u', z) = ∑ v', M v v' * c (y, v') (u', z) := by
    intro y v u' z
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
    · simp [Matrix.kroneckerMap_apply]
    · intro b _ hb
      refine Finset.sum_eq_zero fun _ _ => ?_
      simp [Matrix.kroneckerMap_apply, Ne.symm hb]
    · simp
  constructor
  · intro h
    ext ⟨y, v⟩ ⟨u', z⟩
    rw [hl, hr]
    exact h y v u' z
  · intro h y v u' z
    rw [← hl, ← hr, h]

/-- **Passing a matching of coordinates**: if `c'` reads `c` along a bijection of the coordinates, a matrix passing
`c` passes `c'`. -/
theorem matPassesC_of_equiv {Y Y' : Type} (e : Y ≃ Y') {c : Matrix (Y × Λ) (Λ × Y) ℂ}
    {c' : Matrix (Y' × Λ) (Λ × Y') ℂ} (he : ∀ y r r' z, c' (e y, r) (r', e z) = c (y, r) (r', z))
    {M : Matrix Λ Λ ℂ} (h : MatPassesC c M) : MatPassesC c' M := by
  intro y v u' z
  have e1 := fun r r' => he (e.symm y) r r' (e.symm z)
  simp only [Equiv.apply_symm_apply] at e1
  simp only [e1]
  exact h _ _ _ _

/-- **Passing two words gives passing their juxtaposition** (Lemma 13.19: the passage of a word is the cable of the
passages of its letters). -/
theorem wordC_matPassesC_append {n : ℕ} {dim : Fin n → ℕ} (c : ∀ a, Matrix (Fin (dim a) × Λ) (Λ × Fin (dim a)) ℂ)
    {M : Matrix Λ Λ ℂ} (u w : List (Fin n)) (hu : MatPassesC (wordC c u) M) (hw : MatPassesC (wordC c w) M) :
    MatPassesC (wordC c (u ++ w)) M := by
  intro y v u' z
  simp only [wordC_append c u w]
  set y1 := (appendEquiv dim u w y).1
  set y2 := (appendEquiv dim u w y).2
  set z1 := (appendEquiv dim u w z).1
  set z2 := (appendEquiv dim u w z).2
  calc ∑ x, (∑ t, wordC c u (y1, t) (x, z1) * wordC c w (y2, v) (t, z2)) * M x u'
        = ∑ t, wordC c w (y2, v) (t, z2) * ∑ x, wordC c u (y1, t) (x, z1) * M x u' := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, wordC c w (y2, v) (t, z2) * ∑ t', M t t' * wordC c u (y1, t') (u', z1) :=
          Finset.sum_congr rfl fun t _ => congrArg _ (hu y1 t u' z1)
    _ = ∑ t', wordC c u (y1, t') (u', z1) * ∑ t, wordC c w (y2, v) (t, z2) * M t t' := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t', wordC c u (y1, t') (u', z1) * ∑ v', M v v' * wordC c w (y2, v') (t', z2) :=
          Finset.sum_congr rfl fun t' _ => congrArg _ (hw y2 v t' z2)
    _ = ∑ v', M v v' * ∑ t', wordC c u (y1, t') (u', z1) * wordC c w (y2, v') (t', z2) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Generic

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A complex matrix passing the passage of a word is cut through it as itself**: `c⁻¹ (1 ⊗ M) c = M ⊗ 1`. -/
theorem rightCutMat_wordPassC_of_matPassesC (w : List (Fin R.letters)) {M : Matrix R.Reg R.Reg ℂ}
    (h : MatPassesC (wordC (fun a => (R.passage a).map L.complexEmbedding) w) M) :
    rightCutMat (R.wordPassC laws w) M = M ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) ℂ) := by
  have hc : (R.wordPassC laws w).c = wordC (fun a => (R.passage a).map L.complexEmbedding) w := by
    change (wordPassage (R.refPassage laws) w).c.map L.complexEmbedding = _
    rw [wordPassage_c]
    ext p q
    exact wordC_map L.complexEmbedding _ w p q
  have h' := (matPassesC_iff _ M).1 h
  rw [← hc] at h'
  rw [rightCutMat, Matrix.mul_assoc, ← h', ← Matrix.mul_assoc, (R.wordPassC laws w).cinv_c, Matrix.one_mul]

end RecordDatum

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : SymPlGH.Evaluation.Frames.ResolvedFrame (SymPlGH.Evaluation.Frames.SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders)

/-- **A complex matrix passing the pair passage of the left shore passes the wire pair of the bent wire datum**
(Lemmas 13.19 and 15.17): the passage of the wire pair `[wᵛ, w]` is the passage of the fused letter of the left shore on
matched coordinates, which is the passage of the frame through its pair word. -/
theorem bendWire_wirePair_matPassesC {M : Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ}
    (h : X.pairPassB 0 * (M ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf 0))
      (WordIdx X.base.letterDim (X.pairOf 0)) ℂ)) =
      ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf 0)) (WordIdx X.base.letterDim (X.pairOf 0)) ℂ) ⊗ₖ M) *
        X.pairPassB 0) :
    MatPassesC (wordC (fun a => ((X.bendWireDatum E false).passage a).map X.L.complexEmbedding)
      [RecordDatum.wireDual, RecordDatum.wire]) M := by
  have h0 := (matPassesC_iff _ M).2 h
  have h1 : MatPassesC (fun p q => X.L.complexEmbedding ((X.bendWireDatum E false).passage
      (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)) p q)) M :=
    matPassesC_of_equiv (X.fusedCoord E 0).symm (fun y r r' z => by
      have e := X.fused_passage_embSys E.srt E.rs E.readerL 0 ((X.fusedCoord E 0).symm y) r r'
        ((X.fusedCoord E 0).symm z)
      exact e.trans (congrArg₂ (fun a b => X.pairPass 0 (a, r) (r', b))
        ((X.fusedCoord E 0).apply_symm_apply y) ((X.fusedCoord E 0).apply_symm_apply z))) h0
  have h2 : MatPassesC (wordC (fun a => ((X.bendWireDatum E false).passage a).map X.L.complexEmbedding)
      [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)]) M :=
    matPassesC_of_equiv (Equiv.prodPUnit _).symm (fun y r r' z => by
      rw [← wordC_map]
      exact congrArg X.L.complexEmbedding (ChargedInputData.wordC_singleton _ _ _ _ _ _)) h1
  refine matPassesC_of_equiv (X.fusedWireEquiv E) (fun y r r' z => ?_) h2
  rw [← wordC_map, ← wordC_map]
  exact congrArg X.L.complexEmbedding (X.fusedWire_passage E y z r r')

variable (lawsb : (X.bendWireDatum E false).Laws)

/-- **A complex matrix passing the pair passage of the left shore is cut through four wire pairs as itself**
(Lemmas 15.17 and 13.19): `c⁻¹ (1 ⊗ M) c = M ⊗ 1` through `[wᵛ, w, wᵛ, w, wᵛ, w, wᵛ, w]`. -/
theorem rightCutMat_bendWire_wirePairs {M : Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ}
    (h : X.pairPassB 0 * (M ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf 0))
      (WordIdx X.base.letterDim (X.pairOf 0)) ℂ)) =
      ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf 0)) (WordIdx X.base.letterDim (X.pairOf 0)) ℂ) ⊗ₖ M) *
        X.pairPassB 0)
    (w : List (Fin (X.bendWireDatum E false).letters))
    (hw : w = [RecordDatum.wireDual, RecordDatum.wire] ++ ([RecordDatum.wireDual, RecordDatum.wire] ++
      ([RecordDatum.wireDual, RecordDatum.wire] ++ [RecordDatum.wireDual, RecordDatum.wire]))) :
    RecordDatum.rightCutMat ((X.bendWireDatum E false).wordPassC lawsb w) M =
      M ⊗ₖ (1 : Matrix (WordIdx (X.bendWireDatum E false).letterDim w)
        (WordIdx (X.bendWireDatum E false).letterDim w) ℂ) := by
  subst hw
  have p := X.bendWire_wirePair_matPassesC E h
  exact RecordDatum.rightCutMat_wordPassC_of_matPassesC lawsb _
    (wordC_matPassesC_append _ _ _ p (wordC_matPassesC_append _ _ _ p (wordC_matPassesC_append _ _ _ p p)))

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
