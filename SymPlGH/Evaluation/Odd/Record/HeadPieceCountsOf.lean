module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderPieces
public import SymPlGH.Evaluation.Odd.Record.ReaderPiecesCounts
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCountsUniform
public import SymPlGH.Evaluation.Odd.Record.Fused.Notation

/-!
# The dimension counts of the head pieces from their traces (Section 15)

See Section 15.

The map of a letter matrix has the cut traces of the matrix read in `ℂ` (`RecordDatum.trace_ocut_oletter_blocks`,
`RecordDatum.trace_rcut_oletter_blocks`). At the fused datum of readers `E` with head cuts `H`, the piece `(i, c)` reads
in `ℂ` as `E_c Θ_i` on the opened pair word (`ExtendedReaders.HeadCuts.headPiece_map`), so its left cut trace is
`tr ((∑ c_α E_α ⊗ 1) E_c Θ_i)` and its right cut trace `tr ((c E_c Θ_i c^*) (∑ c_α 1 ⊗ E_α))`
(`trace_ocut_headPiece`, `trace_rcut_headPiece`). When they are `d_B tr ((∑ p_α E_α) (∑ c_α E_α))` with left and
right supports `∑ p_α E_α` of block units (Lemma 15.17: the supports of the selected piece), the piece has the
dimension counts `d_B`; if this holds at every piece, the head
pieces have the counts (`ExtendedReaders.HeadCuts.headPieces_countsAt_of_traces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The left cut trace of the map of a letter matrix against block units**: when `L_z = ∑ c_α E_α` in `ℂ`,
`tr (ocut z M) = tr ((∑ c_α E_α ⊗ 1) M)`. -/
theorem trace_ocut_oletter_blocks {m : Type} [Fintype m] (E : m → Matrix R.Reg R.Reg ℂ) (c : m → ℂ)
    {z : R.Reg → L.K} (hz : R.leftMulC z = ∑ α, c α • E α) (a : Fin R.letters)
    (M : Matrix (R.Reg × WordIdx R.letterDim [a]) (R.Reg × WordIdx R.letterDim [a]) L.K) :
    L.complexEmbedding (atUnit (R.regAlgebra laws) (ocut R z (oletter laws a M))).trace =
      ((∑ α, c α • (E α ⊗ₖ (1 : Matrix (WordIdx R.letterDim [a]) (WordIdx R.letterDim [a]) ℂ))) *
        M.map L.complexEmbedding).trace := by
  rw [atUnit_ocut, atUnit_oletter, emb_trace, Matrix.map_mul, map_kronecker_one]
  congr 2
  change R.leftMulC z ⊗ₖ _ = _
  rw [hz]
  ext p q
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    mul_assoc]

/-- **The right cut trace of the map of a letter matrix against block units**: when `L_k = ∑ c_α E_α` in `ℂ`,
`tr (rcut k M) = tr ((c M c⁻¹) (∑ c_α 1 ⊗ E_α))`, `c` the passage of the letter. -/
theorem trace_rcut_oletter_blocks {m : Type} [Fintype m] (E : m → Matrix R.Reg R.Reg ℂ) (c : m → ℂ)
    {k : R.Reg → L.K} (hk : R.leftMulC k = ∑ α, c α • E α) (a : Fin R.letters)
    (M : Matrix (R.Reg × WordIdx R.letterDim [a]) (R.Reg × WordIdx R.letterDim [a]) L.K) :
    L.complexEmbedding (atUnit (R.regAlgebra laws) (rcut laws k (oletter laws a M))).trace =
      ((R.letterRefPassC laws a * M.map L.complexEmbedding * R.letterRefPassInvC laws a) *
        ∑ α, c α • ((1 : Matrix (WordIdx R.letterDim [a]) (WordIdx R.letterDim [a]) ℂ) ⊗ₖ E α)).trace := by
  rw [atUnit_rcut, atUnit_oletter, rightCutMat, emb_trace, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
    ← one_kronecker_map]
  have h1 : (1 : Matrix (WordIdx R.letterDim [a]) (WordIdx R.letterDim [a]) ℂ) ⊗ₖ
      (R.leftMul k).map L.complexEmbedding =
        ∑ α, c α • ((1 : Matrix (WordIdx R.letterDim [a]) (WordIdx R.letterDim [a]) ℂ) ⊗ₖ E α) := by
    change _ ⊗ₖ R.leftMulC k = _
    rw [hk]
    ext p q
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]
  try rfl

end RecordDatum

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period Fr Lt letterSort lrd} {E : X.ExtendedReaders}

open scoped Notation.I

namespace ExtendedReaders.HeadCuts

variable (H : E.HeadCuts)

/-- **A head piece read in `ℂ` is the head cut times the opened reader** on the opened pair word. -/
theorem headPiece_map (a : Fin 2) (p : Fin (E.rs a).n × H.Cut a) :
    ((E.headPieces H).M a p).map (I).L.complexEmbedding =
      (H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1).submatrix (X.fusedPairCoord E a)
        (X.fusedPairCoord E a) := by
  have e1 : (H.pieceE a p).map X.L.complexEmbedding =
      (H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1).submatrix
        (ExtendedReaders.cd2 (X := X) a) (ExtendedReaders.cd2 (X := X) a) := by
    rw [Matrix.map_mul, H.map_cutE, E.map_rL, Matrix.submatrix_mul_equiv]
  ext u v
  exact congrFun (congrFun e1 (u.1, u.2.1)) (v.1, v.2.1)

/-- **The left cut trace of a head piece in the opened pair word**: when `L_z = ∑ c_α E_α` in `ℂ`,
`tr (ocut z (E_c Θ_i)) = tr ((∑ c_α E_α ⊗ 1) E_c Θ_i)`. -/
theorem trace_ocut_headPiece (a : Fin 2) (p : Fin (E.rs a).n × H.Cut a)
    {z : (I).datum.Reg → (I).L.K} (c : Fin X.refUnits.blocks → ℂ)
    (hz : (I).datum.leftMulC z = ∑ α, c α • X.blockE α) :
    (I).L.complexEmbedding (atUnit ((I).datum.regAlgebra (I).laws) (RecordDatum.ocut (I).datum z
        ((E.headPieces H).omap a p))).trace =
      ((∑ α, c α • (X.blockE α ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
        (WordIdx X.base.letterDim (X.pairOf a)) ℂ))) *
        (H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1)).trace := by
  refine (RecordDatum.trace_ocut_oletter_blocks (I).laws X.blockE c hz a ((E.headPieces H).M a p)).trans ?_
  rw [H.headPiece_map a p]
  have key : ∀ p q : (I).datum.Reg × WordIdx (I).datum.letterDim [a],
      (X.fusedPairCoord E a p).2 = (X.fusedPairCoord E a q).2 ↔ p.2 = q.2 := fun p q =>
    ((ExtendedReaders.cd (X := X) a).injective.eq_iff).trans (Equiv.prodPUnit _).injective.eq_iff
  set τ := X.fusedPairCoord E a
  set A' : Matrix ((I).datum.Reg × WordIdx (I).datum.letterDim [a]) ((I).datum.Reg × WordIdx (I).datum.letterDim [a])
      ℂ := ∑ α, c α • (X.blockE α ⊗ₖ (1 : Matrix (WordIdx (I).datum.letterDim [a])
        (WordIdx (I).datum.letterDim [a]) ℂ)) with hA'
  set A : Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf a))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf a)) ℂ :=
    ∑ α, c α • (X.blockE α ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
      (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) with hA
  have hl : A' = A.submatrix τ τ := by
    ext p q
    show A' p q = A (τ p) (τ q)
    rw [hA', hA]
    erw [Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    erw [Matrix.smul_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.one_apply]
    by_cases h : p.2 = q.2
    · rw [ite_eq_left h, ite_eq_left ((key p q).mpr h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((key p q).mp h')), mul_zero, mul_zero]
  change (A' * (H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1).submatrix τ τ).trace = (A * _).trace
  rw [hl, Matrix.submatrix_mul_equiv, trace_submatrix_equiv']

/-- **The right cut trace of a head piece in the coordinates of the pair word**: when `L_k = ∑ c_α E_α` in `ℂ`,
`tr (rcut k (E_c Θ_i)) = tr ((c E_c Θ_i c^*) (∑ c_α 1 ⊗ E_α))`, `c` the passage of the frame through the pair word. -/
theorem trace_rcut_headPiece (a : Fin 2) (p : Fin (E.rs a).n × H.Cut a)
    {k' : (I).datum.Reg → (I).L.K} (c : Fin X.refUnits.blocks → ℂ)
    (hk : (I).datum.leftMulC k' = ∑ α, c α • X.blockE α) :
    (I).L.complexEmbedding (atUnit ((I).datum.regAlgebra (I).laws) (RecordDatum.rcut (I).laws k'
        ((E.headPieces H).omap a p))).trace =
      ((X.pairPassB a * (H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1) * (X.pairPassB a)ᴴ) *
        ∑ α, c α • ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)
          ⊗ₖ X.blockE α)).trace := by
  refine (RecordDatum.trace_rcut_oletter_blocks (I).laws X.blockE c hk a ((E.headPieces H).M a p)).trans ?_
  set τ := X.fusedFreeCoord E a
  set Θ := H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1
  set A' : Matrix (WordIdx (I).datum.letterDim [a] × (I).datum.Reg) (WordIdx (I).datum.letterDim [a] × (I).datum.Reg)
      ℂ := ∑ α, c α • ((1 : Matrix (WordIdx (I).datum.letterDim [a]) (WordIdx (I).datum.letterDim [a]) ℂ) ⊗ₖ
        X.blockE α)
  set A : Matrix (WordIdx X.base.letterDim (X.pairOf a) × Fin X.base.rdim)
      (WordIdx X.base.letterDim (X.pairOf a) × Fin X.base.rdim) ℂ :=
    ∑ α, c α • ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ) ⊗ₖ
      X.blockE α)
  have hl : A' = A.submatrix τ τ :=
    (sum_one_kronecker_submatrix ((Equiv.prodPUnit _).trans (ResolvedChargedData.ExtendedReaders.cd (X := X) a))
      c X.blockE).symm
  have hc : RecordDatum.letterRefPassC (I).laws a * ((E.headPieces H).M a p).map (I).L.complexEmbedding *
      RecordDatum.letterRefPassInvC (I).laws a =
      (X.pairPassB a * Θ * (X.pairPassB a)ᴴ).submatrix τ τ := by
    rw [letterRefPassInvC_fused, letterRefPassC_fused, H.headPiece_map a p, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  change (RecordDatum.letterRefPassC (I).laws a * ((E.headPieces H).M a p).map (I).L.complexEmbedding *
    RecordDatum.letterRefPassInvC (I).laws a * A').trace = (X.pairPassB a * Θ * (X.pairPassB a)ᴴ * A).trace
  rw [hc, hl, Matrix.submatrix_mul_equiv, trace_submatrix_equiv']

/-- **The dimension counts of the head pieces from their traces against the block units**
(Lemma 15.17): if every piece `E_c Θ_i` has a left support `∑ p_α E_α` and a right support
`∑ p'_α E_α` (`p, p'` with values `0` or `1`, the supports in the record field) such that, against every combination
`∑ c_α E_α` of the block units of the reference, its left trace `tr ((∑ c_α E_α ⊗ 1) E_c Θ_i)` is
`d_B tr ((∑ p_α E_α) (∑ c_α E_α))` and its right trace `tr ((c E_c Θ_i c^*) (∑ c_α 1 ⊗ E_α))` through the passage of the
pair word is `d_B tr ((∑ p'_α E_α) (∑ c_α E_α))`, then the head pieces have the dimension counts `d_B`. -/
theorem headPieces_countsAt_of_traces (dB : ℕ)
    (h : ∀ (a : Fin 2) (p : Fin (E.rs a).n × H.Cut a),
      ∃ pl pr : Fin X.refUnits.blocks → ℂ, (∀ α, pl α = 0 ∨ pl α = 1) ∧ (∀ α, pr α = 0 ∨ pr α = 1) ∧
        (∀ i, (∑ α, pl α • ComplexRecordData.blockUnit X.refUnits α) i ∈ (I).L.complexEmbedding.range) ∧
        (∀ i, (∑ α, pr α • ComplexRecordData.blockUnit X.refUnits α) i ∈ (I).L.complexEmbedding.range) ∧
      ∀ c : Fin X.refUnits.blocks → ℂ,
        ((∑ α, c α • (X.blockE α ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
            (WordIdx X.base.letterDim (X.pairOf a)) ℂ))) *
          (H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1)).trace =
            (dB : ℂ) * ((∑ α, pl α • X.blockE α) * ∑ α, c α • X.blockE α).trace ∧
        ((X.pairPassB a * (H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1) * (X.pairPassB a)ᴴ) *
          ∑ α, c α • ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)
            ⊗ₖ X.blockE α)).trace =
            (dB : ℂ) * ((∑ α, pr α • X.blockE α) * ∑ α, c α • X.blockE α).trace) :
    (E.headPieces H).CountsAt (dB : (I).L.K) := by
  intro a p
  obtain ⟨pl, pr, hpl, hpr, hrl, hrr, ht⟩ := h a p
  obtain ⟨Pa, hPa, hPaC⟩ := X.exists_centralIdem_of_blocks E pl hpl hrl
  obtain ⟨Qa, hQa, hQaC⟩ := X.exists_centralIdem_of_blocks E pr hpr hrr
  refine ⟨⟨Pa, hPa, fun z hz => ?_⟩, ⟨Qa, hQa, fun z hz => ?_⟩⟩
  · obtain ⟨cz, hcz⟩ := X.exists_leftMulC_eq_sum E hz
    apply (I).L.complexEmbedding.injective
    rw [map_mul, map_natCast, H.trace_ocut_headPiece a p cz hcz, X.trace_leftMul_blocks E _ cz hPaC hcz]
    exact (ht cz).1
  · obtain ⟨cz, hcz⟩ := X.exists_leftMulC_eq_sum E hz
    apply (I).L.complexEmbedding.injective
    rw [map_mul, map_natCast, H.trace_rcut_headPiece a p cz hcz, X.trace_leftMul_blocks E _ cz hQaC hcz]
    exact (ht cz).2

end ExtendedReaders.HeadCuts

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
