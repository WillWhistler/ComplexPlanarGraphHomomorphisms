module

public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimCat
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaders

/-!
# The cut traces of the readers of a record datum read in `ℂ` (Lemma 15.17)

Lemma 15.17 (the readers `Θ_i` of a letter on `F(Y) = R ⊗ Y`), Lemma 15.17 (the dimension
counts of the readers through the traces of the cuts), Lemma 13.19 (the opened word `F(u)` with the left
action of `R` and the right action through the passage), Section 15 (the entries of the datum lie in a
number field).

The record traces of a reader cut by an element of the reference are the traces in `ℂ` of the reader read in `ℂ`,
composed with the left or the right action of the element on the opened letter (`RecordDatum.openedBimodule`), and the
trace of the left regular action is the trace of the left multiplications read in `ℂ`:

* `atUnit_rcut`: the right cut of an opened map of one letter, read at the unit, is the map followed by the right
  multiplication through the passage of the letter, `c⁻¹ (1 ⊗ L_k) c`;
* `trace_ocut_oreader`: `tr (ocut z Θ_i) = tr (l(z) Θ_i)` with `l(z) = L_z ⊗ 1`;
* `trace_rcut_oreader`: `tr (rcut k Θ_i) = tr (Θ_i r(k))` for central `k`, `r` the right action of the opened letter;
* `trace_leftMul_mul`: `tr (L_P L_z)` read in `ℂ`;
* `trace_ocut_oreader_blocks`, `trace_rcut_oreader_blocks`, `trace_leftMul_mul_blocks`: the same traces when the left
  multiplications are combinations `∑ c_α E_α` of block units, the right cut in the coordinates `Y ⊗ R` free of the
  right action (`c Θ_i c⁻¹` against `1 ⊗ L_k`);
* `eq_of_realized`: the complex embedding of the record field is injective, so the record identities follow from
  their readings in `ℂ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The right multiplication by `M` on `R ⊗ Y` through a passage**: `c⁻¹ (1 ⊗ M) c`. -/
def rightCutMat {Λ Y 𝕜 : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [CommRing 𝕜]
    (P : RefPassage Λ Y 𝕜) (M : Matrix Λ Λ 𝕜) : Matrix (Λ × Y) (Λ × Y) 𝕜 :=
  P.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ M) * P.c

/-- **The right cut of an opened map of one letter at the unit**: the map followed by the right multiplication by
`L_k` through the passage of the letter. -/
theorem atUnit_rcut (a : Fin R.letters) (k : R.Reg → L.K) (f : R.OMap [a] [a]) :
    atUnit (R.regAlgebra laws) (rcut laws k f) =
      atUnit (R.regAlgebra laws) f * rightCutMat (wordPassage (R.refPassage laws) [a]) (R.leftMul k) := by
  have h0 : atUnit (R.regAlgebra laws) (ocut R k (oid laws [])) = R.leftMul k ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K) := by
    rw [atUnit_ocut, atUnit_oid, Matrix.mul_one]
  change (atUnit (R.regAlgebra laws) (tensorNode (R.regAlgebra laws) (wordPassage (R.refPassage laws) [a]) f
    (ocut R k (oid laws [])))).submatrix ((Equiv.refl R.Reg).prodCongr (appendEquiv R.letterDim [a] []))
      ((Equiv.refl R.Reg).prodCongr (appendEquiv R.letterDim [a] [])) = _
  rw [tensorNode, atUnit_leftExtend, rightCutMat, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  ext p q
  simp only [Matrix.submatrix_apply, tensorConj, Matrix.of_apply, h0]
  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Fintype.sum_eq_single y]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro s₂ _
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, mul_one]
    rfl
  · intro y' hy'
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero ?_
    intro s₂ _
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hy', zero_mul, mul_zero, zero_mul]

/-- The trace of a matrix over the record field, read in `ℂ`. -/
theorem emb_trace {n : Type} [Fintype n] (M : Matrix n n L.K) :
    L.complexEmbedding M.trace = (M.map L.complexEmbedding).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]

/-- **The reader of a letter read in `ℂ`**, on the opened letter `F(a) = R ⊗ a`. -/
def realReader (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    Matrix (R.Reg × WordIdx R.letterDim [a]) (R.Reg × WordIdx R.letterDim [a]) ℂ :=
  (R.wordReader a i).map L.complexEmbedding

/-- **The left cut trace of a reader read in `ℂ`** (Lemma 15.17): `tr (ocut z Θ_i) = tr (l(z) Θ_i)`, the
left action `l(z) = L_z ⊗ 1` of the opened letter. -/
theorem trace_ocut_oreader (z : R.Reg → L.K) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    L.complexEmbedding (atUnit (R.regAlgebra laws) (ocut R z (oreader laws a i))).trace =
      (kronOne (R := R) (WordIdx R.letterDim [a]) (R.leftMulC z) * R.realReader a i).trace := by
  rw [atUnit_ocut, atUnit_oreader, emb_trace, Matrix.map_mul, map_kronecker_one]
  rfl

/-- **The trace of the left regular action read in `ℂ`**: `tr (L_P L_z)`. -/
theorem trace_leftMul_mul (P z : R.Reg → L.K) :
    L.complexEmbedding (R.leftMul P * R.leftMul z).trace = (R.leftMulC P * R.leftMulC z).trace := by
  rw [emb_trace, Matrix.map_mul]
  rfl

/-- The passage of a letter read in `ℂ`. -/
abbrev letterRefPassC (a : Fin R.letters) :
    Matrix (WordIdx R.letterDim [a] × R.Reg) (R.Reg × WordIdx R.letterDim [a]) ℂ :=
  (wordPassage (R.refPassage laws) [a]).c.map L.complexEmbedding

/-- The inverse passage of a letter read in `ℂ`. -/
abbrev letterRefPassInvC (a : Fin R.letters) :
    Matrix (R.Reg × WordIdx R.letterDim [a]) (WordIdx R.letterDim [a] × R.Reg) ℂ :=
  (wordPassage (R.refPassage laws) [a]).cinv.map L.complexEmbedding

/-- **The left cut trace of a reader against block units** (Lemma 15.17): when `L_z = ∑ c_α E_α` in `ℂ`,
`tr (ocut z Θ_i) = tr ((∑ c_α E_α ⊗ 1) Θ_i)`. -/
theorem trace_ocut_oreader_blocks {m : Type} [Fintype m] (E : m → Matrix R.Reg R.Reg ℂ) (c : m → ℂ)
    {z : R.Reg → L.K} (hz : R.leftMulC z = ∑ α, c α • E α) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    L.complexEmbedding (atUnit (R.regAlgebra laws) (ocut R z (oreader laws a i))).trace =
      ((∑ α, c α • (E α ⊗ₖ (1 : Matrix (WordIdx R.letterDim [a]) (WordIdx R.letterDim [a]) ℂ))) *
        R.realReader a i).trace := by
  rw [trace_ocut_oreader]
  congr 2
  change R.leftMulC z ⊗ₖ _ = _
  rw [hz]
  ext p q
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    mul_assoc]

/-- **The right cut trace of a reader against block units, in the coordinates free of the right action**
(Lemma 15.17): when `L_k = ∑ c_α E_α` in `ℂ`, `tr (rcut k Θ_i) = tr ((c Θ_i c⁻¹) (∑ c_α 1 ⊗ E_α))`, `c` the passage
of the letter. -/
theorem trace_rcut_oreader_blocks {m : Type} [Fintype m] (E : m → Matrix R.Reg R.Reg ℂ) (c : m → ℂ)
    {k : R.Reg → L.K} (hk : R.leftMulC k = ∑ α, c α • E α) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    L.complexEmbedding (atUnit (R.regAlgebra laws) (rcut laws k (oreader laws a i))).trace =
      ((R.letterRefPassC laws a * R.realReader a i * R.letterRefPassInvC laws a) *
        ∑ α, c α • ((1 : Matrix (WordIdx R.letterDim [a]) (WordIdx R.letterDim [a]) ℂ) ⊗ₖ E α)).trace := by
  rw [atUnit_rcut, atUnit_oreader, rightCutMat, emb_trace, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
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
  rfl

/-- **The trace of the left regular action against block units**: when `L_P = ∑ p_α E_α` and `L_z = ∑ c_α E_α`
in `ℂ`, `tr (L_P L_z) = tr ((∑ p_α E_α) (∑ c_α E_α))`. -/
theorem trace_leftMul_mul_blocks {m : Type} [Fintype m] (E : m → Matrix R.Reg R.Reg ℂ) (p c : m → ℂ)
    {P z : R.Reg → L.K} (hP : R.leftMulC P = ∑ α, p α • E α) (hz : R.leftMulC z = ∑ α, c α • E α) :
    L.complexEmbedding (R.leftMul P * R.leftMul z).trace = ((∑ α, p α • E α) * ∑ α, c α • E α).trace := by
  rw [trace_leftMul_mul, hP, hz]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
