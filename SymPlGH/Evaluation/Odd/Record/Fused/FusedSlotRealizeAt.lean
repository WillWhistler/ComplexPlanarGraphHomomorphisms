module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotRealize
public import SymPlGH.Evaluation.Odd.Record.ReferenceBlockUnits
public import SymPlGH.Evaluation.Odd.Record.LegsX.ChargedFuse
public import SymPlGH.Evaluation.Odd.Record.ChargedInputsOver
public import SymPlGH.Evaluation.Odd.Record.ComplexEmbeddingAlgebraic
public import SymPlGH.Evaluation.Odd.Record.Fused.Notation

/-!
# The cut traces of the readers of the fused datum at its frame (Lemma 15.17)

Lemma 15.17 (the readers of the fused pairs are the opened projections of the places of `J`),
Lemma 15.17 (the dimension counts through the traces of the cuts, at the blocks of the reference), Section 13 (the
regular summand, the opened points), Section 15 (the entries lie in a number field).

At charged data on a resolved frame with readers of the fused pairs (`ResolvedChargedData.ExtendedReaders`), the
fused datum `I` (`ResolvedChargedData.fusedInputs`) has the reference of the frame. Its reference in `ℂ` is that of the
charged datum read at the kept letters, which has a full system of matrix units (`exists_referenceUnits`); so:

* `refUnits`, `blockE`: the matrix units of the reference and the left multiplications `E_α` by its block units,
  orthogonal idempotents of trace `n_α²` (`blockE_mul`, `trace_blockE`);
* `leftMulC_eq`: the left multiplications of the datum read in `ℂ` are those of the frame;
* `exists_leftMulC_eq_sum`: every central element of the datum reads as `∑ c_α E_α`;
* `exists_centralIdem_of_blocks`: a `0/1` combination of block units with entries in the record field is the reading
  of a central idempotent of the datum;
* `trace_ocut_jpoints`: the left cut trace of a reader of a fused letter is
  `tr ((∑ c_α E_α ⊗ 1) ∑_λ R(img i λ) ⊗ act λ)`, the opened reader of the action on the pair word (for `J`, the
  opened projection `Θ` of the place of the slot);
* `trace_leftMul_blocks`: the trace `tr (L_P L_z)` of the datum is `tr ((∑ p_α E_α) (∑ c_α E_α))`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

namespace ComplexRecordData

variable {C : ComplexRecordData}

/-- Left multiplication is linear in the multiplying element. -/
theorem leftMul_sum_smul {ι : Type} [Fintype ι] (c : ι → ℂ) (w : ι → Fin C.rdim → ℂ) :
    C.leftMul (∑ i, c i • w i) = ∑ i, c i • C.leftMul (w i) := by
  ext p q
  simp only [leftMul, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable (U : C.ReferenceUnits)

/-- **The block units are central.** -/
theorem blockUnit_central (b : Fin U.blocks) : C.IsCentral (blockUnit U b) := by
  refine (isCentral_iff_prod _).mpr fun w => ?_
  rw [U.expand w]
  simp only [prod_sum_left, prod_sum_right, prod_smul_left, prod_smul_right, prod_blockUnit_unit,
    prod_unit_blockUnit]

/-- A combination of block units with coefficients `0` or `1` is a central idempotent. -/
theorem sum_blockUnit_centralIdem (p : Fin U.blocks → ℂ) (hp : ∀ b, p b = 0 ∨ p b = 1) :
    C.IsCentral (∑ b, p b • blockUnit U b) ∧
      C.prod (∑ b, p b • blockUnit U b) (∑ b, p b • blockUnit U b) = ∑ b, p b • blockUnit U b := by
  constructor
  · refine (isCentral_iff_prod _).mpr fun w => ?_
    simp only [prod_sum_left, prod_sum_right, prod_smul_left, prod_smul_right,
      (isCentral_iff_prod _).mp (blockUnit_central U _) w]
  · simp only [prod_sum_left, prod_sum_right, prod_smul_left, prod_smul_right, prod_blockUnit_blockUnit]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b (fun b' _ hb => by rw [ite_eq_right hb, smul_zero]) (by simp), ite_eq_left rfl,
      smul_smul]
    rcases hp b with h | h <;> rw [h] <;> simp

end ComplexRecordData

/-- The trace is unchanged by reading a matrix on new coordinates. -/
theorem trace_submatrix_equiv' {m n : Type} [Fintype m] [Fintype n] (A : Matrix n n ℂ) (e : m ≃ n) :
    (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => A i i)

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)

/-- The entries of the charged datum read at the kept letters are algebraic: they are values of the record field. -/
theorem complexDataK_algebraic : ∀ z ∈ X.complexDataK.entries, IsAlgebraic ℚ z := fun z hz => by
  rw [← X.hfK z hz]
  exact isAlgebraic_complexEmbedding_record _ _

/-- **The matrix units of the reference of the charged datum** (for Lemma 15.17). -/
def refUnits : X.complexDataK.ReferenceUnits :=
  (ComplexRecordData.exists_referenceUnits X.complexDataK X.claws X.complexDataK_algebraic).some

/-- **The left multiplication by a block unit of the reference** (Lemma 15.17). -/
abbrev blockE (α : Fin X.refUnits.blocks) : Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ :=
  X.complexDataK.leftMul (ComplexRecordData.blockUnit X.refUnits α)

/-- **The left multiplications by the block units are orthogonal idempotents.** -/
theorem blockE_mul (α β : Fin X.refUnits.blocks) : X.blockE α * X.blockE β = if α = β then X.blockE α else 0 :=
  ComplexRecordData.leftMul_blockUnit_mul X.refUnits X.claws.to_reference_laws α β

/-- **The left multiplication by a block unit has trace `n_α²`** (Lemma 15.17: the block of size `n_α`). -/
theorem trace_blockE (α : Fin X.refUnits.blocks) :
    (X.blockE α).trace = (X.refUnits.size α : ℂ) * X.refUnits.size α :=
  ComplexRecordData.trace_leftMul_blockUnit X.refUnits α

variable (E : X.ExtendedReaders)

open scoped Notation.I

/-- The product of the fused datum read in `ℂ` is that of the charged datum at the kept letters. -/
theorem emb_mul_fused (i a b : (I).datum.Reg) :
    (I).L.complexEmbedding ((I).datum.mul i (a, b)) = X.complexDataK.mul i (a, b) :=
  X.hfK _ (X.complexDataK.mul_mem i (a, b))

/-- **The left multiplications of the fused datum read in `ℂ` are those of the reference of the frame.** -/
theorem leftMulC_eq (x : (I).datum.Reg → (I).L.K) :
    (I).datum.leftMulC x = X.complexDataK.leftMul ((I).datum.vecC x) := by
  ext p q
  simp only [RecordDatum.leftMulC, RecordDatum.leftMul, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
    ComplexRecordData.leftMul]
  exact Finset.sum_congr rfl fun a _ => by rw [emb_mul_fused]

/-- The complex image of right multiplication over the field is right multiplication of the complex data by the
complex image of the element. -/
theorem rightMulC_eq (x : (I).datum.Reg → (I).L.K) :
    ((I).datum.rightMul x).map (I).L.complexEmbedding = X.complexDataK.rightMul ((I).datum.vecC x) := by
  ext p q
  simp only [RecordDatum.rightMul, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
    ComplexRecordData.rightMul]
  exact Finset.sum_congr rfl fun a _ => by rw [emb_mul_fused]

/-- **A central element of the fused datum reads as a combination of the block units** (Lemma 15.17). -/
theorem exists_leftMulC_eq_sum {z : (I).datum.Reg → (I).L.K} (hz : (I).datum.IsCentral z) :
    ∃ c : Fin X.refUnits.blocks → ℂ, (I).datum.leftMulC z = ∑ α, c α • X.blockE α := by
  have hc : X.complexDataK.IsCentral ((I).datum.vecC z) := by
    change X.complexDataK.leftMul _ = X.complexDataK.rightMul _
    rw [← leftMulC_eq, ← rightMulC_eq, RecordDatum.leftMulC, hz]
  refine ⟨fun α => ((X.refUnits.size α : ℂ)⁻¹ *
    ComplexRecordData.cinner (X.refUnits.unit α (X.refUnits.first α) (X.refUnits.first α)) ((I).datum.vecC z)), ?_⟩
  have hzz := ComplexRecordData.central_eq_sum_blockUnit X.refUnits X.claws.to_reference_laws hc
  rw [leftMulC_eq]
  conv_lhs => rw [hzz]
  rw [ComplexRecordData.leftMul_sum_smul]
  rfl

/-- **A `0/1` combination of block units with entries in the record field is a central idempotent of the fused
datum** (Lemma 15.17: the support of a reader), read as `∑ p_α E_α`. -/
theorem exists_centralIdem_of_blocks (p : Fin X.refUnits.blocks → ℂ) (hp : ∀ α, p α = 0 ∨ p α = 1)
    (hrange : ∀ i, (∑ α, p α • ComplexRecordData.blockUnit X.refUnits α) i ∈ (I).L.complexEmbedding.range) :
    ∃ Pa : (I).datum.Reg → (I).L.K, (I).datum.IsCentralIdem Pa ∧
      (I).datum.leftMulC Pa = ∑ α, p α • X.blockE α := by
  have hex : ∀ i : (I).datum.Reg, ∃ y : (I).L.K, (I).L.complexEmbedding y =
      (∑ α, p α • ComplexRecordData.blockUnit X.refUnits α) i := fun i => RingHom.mem_range.1 (hrange i)
  choose Pa hPa using hex
  have hv : (I).datum.vecC Pa = ∑ α, p α • ComplexRecordData.blockUnit X.refUnits α := funext hPa
  obtain ⟨hcen, hidem⟩ := ComplexRecordData.sum_blockUnit_centralIdem X.refUnits p hp
  refine ⟨Pa, ⟨?_, ?_⟩, ?_⟩
  · apply Matrix.map_injective (I).L.complexEmbedding.injective
    beta_reduce
    rw [rightMulC_eq]
    change (I).datum.leftMulC Pa = _
    rw [leftMulC_eq, hv]
    exact hcen
  · funext i
    apply (I).L.complexEmbedding.injective
    have e := congrFun hidem i
    rw [← hv] at e
    change _ = (I).datum.vecC Pa i
    rw [← e]
    simp only [RecordDatum.prod, ComplexRecordData.prod, map_sum, map_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [emb_mul_fused]
  · rw [leftMulC_eq, hv, ComplexRecordData.leftMul_sum_smul]
    rfl

/-- The coordinates of the opened fused letter as those of the opened pair word. -/
abbrev fusedPairCoord (a : Fin 2) :
    (I).datum.Reg × WordIdx (I).datum.letterDim [a] ≃ Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf a) :=
  ((Equiv.refl _).prodCongr (Equiv.prodPUnit _)).trans (ExtendedReaders.cd2 (X := X) a)

/-- **The reader of a fused letter read in `ℂ` is the opened reader of the action** (Lemma 15.17):
`∑_λ R(img i λ) ⊗ act λ` on the pair word. -/
theorem realReader_fused (a : Fin 2) (i : Fin ((I).datum.readerCount a)) :
    (I).datum.realReader a i =
      (X.legPairReader E.srt E.rs E.img E.act a i).submatrix (X.fusedPairCoord E a)
        (X.fusedPairCoord E a) := by
  ext p q
  exact E.readerL_emb a i _ _

/-- **The left cut trace of a reader of a fused letter in the opened reader of the action** (Lemma 15.17):
when `L_z = ∑ c_α E_α` in `ℂ`, `tr (ocut z Θ_i) = tr ((∑ c_α E_α ⊗ 1) ∑_λ R(img i λ) ⊗ act λ)`. -/
theorem trace_ocut_jpoints (a : Fin 2) (i : Fin ((I).datum.readerCount a)) {z : (I).datum.Reg → (I).L.K}
    (c : Fin X.refUnits.blocks → ℂ) (hz : (I).datum.leftMulC z = ∑ α, c α • X.blockE α) :
    (I).L.complexEmbedding (atUnit ((I).datum.regAlgebra (I).laws) (RecordDatum.ocut (I).datum z
        (RecordDatum.oreader (I).laws a i))).trace =
      ((∑ α, c α • (X.blockE α ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
        (WordIdx X.base.letterDim (X.pairOf a)) ℂ))) *
        X.legPairReader E.srt E.rs E.img E.act a i).trace := by
  refine (RecordDatum.trace_ocut_oreader_blocks (I).laws X.blockE c hz a i).trans ?_
  rw [realReader_fused]
  have key : ∀ p q : (I).datum.Reg × WordIdx (I).datum.letterDim [a],
      (X.fusedPairCoord E a p).2 = (X.fusedPairCoord E a q).2 ↔ p.2 = q.2 := fun p q =>
    ((ExtendedReaders.cd (X := X) a).injective.eq_iff).trans (Equiv.prodPUnit _).injective.eq_iff
  set σ := X.fusedPairCoord E a
  set A' : Matrix ((I).datum.Reg × WordIdx (I).datum.letterDim [a]) ((I).datum.Reg × WordIdx (I).datum.letterDim [a])
      ℂ := ∑ α, c α • (X.blockE α ⊗ₖ (1 : Matrix (WordIdx (I).datum.letterDim [a])
        (WordIdx (I).datum.letterDim [a]) ℂ)) with hA'
  set A : Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf a))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf a)) ℂ :=
    ∑ α, c α • (X.blockE α ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
      (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) with hA
  have hl : A' = A.submatrix σ σ := by
    ext p q
    show A' p q = A (σ p) (σ q)
    rw [hA', hA]
    erw [Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    erw [Matrix.smul_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.one_apply]
    by_cases h : p.2 = q.2
    · rw [ite_eq_left h, ite_eq_left ((key p q).mpr h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((key p q).mp h')), mul_zero, mul_zero]
  change (A' * (X.legPairReader E.srt E.rs E.img E.act a i).submatrix σ σ).trace = (A * _).trace
  rw [hl, Matrix.submatrix_mul_equiv, trace_submatrix_equiv']

/-- **The trace of the left regular action of the fused datum against block units**: when `L_P = ∑ p_α E_α` and
`L_z = ∑ c_α E_α`, `tr (L_P L_z) = tr ((∑ p_α E_α) (∑ c_α E_α))`. -/
theorem trace_leftMul_blocks {P z : (I).datum.Reg → (I).L.K} (p c : Fin X.refUnits.blocks → ℂ)
    (hP : (I).datum.leftMulC P = ∑ α, p α • X.blockE α) (hz : (I).datum.leftMulC z = ∑ α, c α • X.blockE α) :
    (I).L.complexEmbedding ((I).datum.leftMul P * (I).datum.leftMul z).trace =
      ((∑ α, p α • X.blockE α) * ∑ α, c α • X.blockE α).trace :=
  RecordDatum.trace_leftMul_mul_blocks X.blockE p c hP hz

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
