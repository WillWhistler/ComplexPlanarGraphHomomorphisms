module

public import SymPlGH.Evaluation.Odd.Record.ReaderCorner
public import SymPlGH.Evaluation.Odd.Record.HullRankOne
public import SymPlGH.Evaluation.Odd.Record.Cap.CapGramReading
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bent Gram of a reader from the traces of its cuts, and the multiplicity algebra of a selected piece

Lemma 15.17 (the multiplicities of the selected pieces: the right multiplicity
`ρ d` of `S_i`, the left multiplicity `(d_B / ρ) d'` over `L_i`, `φ` pairing blocks of equal size), notes: the reader
Grams `N_Y d = d_B p d`, `N_Yᵗ d = d_B q d`.

* With standard bends, the trace at the unit of a central cut `z Θ` of a self-adjoint idempotent bimodule map `Θ` on a
  letter is `tr (L_G L_z)`, `G` the bent Gram of `Θ` (`trace_ocut_eq_trace_gram`); so the bent Gram is `β P` for a
  central `P` as soon as `tr (z Θ) = β tr (L_P L_z)` for every central `z` (`gramValue_letterBend_eq_of_traces`): the
  dimension count of the reader on every central cut determines its Gram.
* The multiplicity algebra (`multiplicity_reader`, `multiplicity_reader_transpose`): for multiplicity matrices `M_i`,
  `M_j` of two rows over coefficient algebras with size vectors `d'_i`, `d'_j`, a matrix `U` carrying `d'_j` to `d'_i`
  with transpose carrying `d'_i` to `d'_j`, `M_j d = (b / ρ) d'_j`, `M_i d = (b / ρ) d'_i`, `M_iᵗ d'_i = ρ p_i d` and
  `M_jᵗ d'_j = ρ p_j d`, the product `N = M_iᵗ U M_j` has `N d = b p_i d` and `Nᵗ d = b p_j d`.
* The trace of a cut `(A ⊗ 1) Σ_x B_x ⊗ ρ_x` of an opened action reader is `Σ_x tr (A B_x) tr ρ_x`
  (`trace_kron_one_mul_sum`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The trace of a central cut of a reader is the weighted trace of its bent Gram** (standard bends): for a
self-adjoint idempotent bimodule map `Θ` on a letter and a central `z`, `tr (z Θ) = tr (L_G L_z)` with `G` the Gram of
the bend `(Θ ⊗ 1) cup`. -/
theorem trace_ocut_eq_trace_gram (hs : R.Snake) (hb : R.StandardBends) {b : Fin R.letters} {Θ : R.OMap [b] [b]}
    (hΘ : R.OBimod laws Θ) (hΘΘ : ocomp laws Θ Θ = Θ) (hΘs : oadj laws Θ = Θ) {z : R.Reg → L.K}
    (hz : R.IsCentral z) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z Θ)) =
      Matrix.trace (R.leftMul (R.gramValue (atUnit (R.regAlgebra laws)
        (ocomp laws (otensor laws Θ (oid laws [R.dual b])) (ocup laws b)))) * R.leftMul z) := by
  set T := otensor laws Θ (oid laws (R.revDual [b])) with hTdef
  have hI := obimod_oid laws (R.revDual [b])
  have hT : R.OBimod laws T := obimod_otensor hΘ hI
  have hTT : ocomp laws T T = T := by
    rw [hTdef, otensor_ocomp_obimod laws _ _ _ _ hΘ hI, ocomp_oid_right, hΘΘ]
  have hTs : oadj laws T = T := by
    rw [hTdef, oadj_otensor laws _ _ hΘ.2.2 hI.2.1, oadj_oid, hΘs]
  set x := ocomp laws T (cupWord laws [b]) with hxdef
  have hx : R.OBimod laws x := obimod_ocomp hT (obimod_cupWord laws [b])
  have hbt : bendTrace laws [b] Θ = ocomp laws (oadj laws x) x := by
    rw [hxdef, oadj_ocomp, hTs, ← ocomp_assoc, ocomp_assoc laws T T, hTT]
    rfl
  obtain ⟨-, hG⟩ := oadj_ocomp_eq_ocut_gramValue hx
  have hC := obimod_oadj laws (obimod_cupWord laws [b])
  have hcut : bendTrace laws [b] (ocut R z Θ) = ocut R z (bendTrace laws [b] Θ) := by
    unfold bendTrace
    rw [otensor_ocut_left laws hz, ← ocut_ocomp, ocomp_ocut_right laws hz _ _ hC.1 hC.2.1]
  have hxe : x = ocomp laws (otensor laws Θ (oid laws [R.dual b])) (ocup laws b) := by
    rw [hxdef, hTdef]
    exact congrArg _ (cupWord_single laws b)
  rw [← trace_bendTrace laws hs hb [b] (ocut R z Θ), hcut, hbt, hG, ocut_ocut laws, trace_atUnit_ocut_oid laws,
    ← leftMul_mul_leftMul laws, Matrix.trace_mul_comm, hxe]
  rfl

/-- **The bent Gram of a reader from the traces of its central cuts** (Section 15): if `tr (z Θ) = β tr (L_P L_z)` for
every central `z`, with `P` central, the Gram of the bend `(Θ ⊗ 1) cup` is `β P`. -/
theorem gramValue_letterBend_eq_of_traces (hs : R.Snake) (hb : R.StandardBends) {b : Fin R.letters}
    {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ) (hΘΘ : ocomp laws Θ Θ = Θ) (hΘs : oadj laws Θ = Θ)
    {P : R.Reg → L.K} (hP : R.IsCentral P) (β : L.K)
    (htr : ∀ z, R.IsCentral z →
      Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z Θ)) = β * Matrix.trace (R.leftMul P * R.leftMul z)) :
    R.gramValue (atUnit (R.regAlgebra laws) (ocomp laws (otensor laws Θ (oid laws [R.dual b])) (ocup laws b))) =
      β • P := by
  have hx : R.OBimod laws (ocomp laws (otensor laws Θ (oid laws [R.dual b])) (ocup laws b)) :=
    obimod_ocomp (obimod_otensor hΘ (obimod_oid laws _)) (obimod_ocup laws b)
  obtain ⟨hGc, -⟩ := oadj_ocomp_eq_ocut_gramValue hx
  refine eq_of_trace_leftMul_central laws hGc (R.isCentral_smul β hP) fun z hz => ?_
  rw [← trace_ocut_eq_trace_gram laws hs hb hΘ hΘΘ hΘs hz, htr z hz, R.leftMul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]

end RecordDatum

section Multiplicity

variable {𝕜 : Type} [Field 𝕜] {α ℓ ℓ' : Type} [Fintype α] [Fintype ℓ] [Fintype ℓ']

/-- **The left multiplicities of a selected piece** (Lemma 15.17, the multiplicity count of the cut row): with
`M_j d = (b / ρ) d'_j`, `U d'_j = d'_i` and `M_iᵗ d'_i = ρ p_i d`, the product `N = M_iᵗ U M_j` has `N d = b p_i d`. -/
theorem multiplicity_reader (Mi : Matrix ℓ α 𝕜) (Mj : Matrix ℓ' α 𝕜) (U : Matrix ℓ ℓ' 𝕜) (d : α → 𝕜)
    (di : ℓ → 𝕜) (dj : ℓ' → 𝕜) (pi : α → 𝕜) {b ρ : 𝕜} (hρ : ρ ≠ 0) (hj : Mj *ᵥ d = (b / ρ) • dj)
    (hU : U *ᵥ dj = di) (hi : Miᵀ *ᵥ di = ρ • (pi * d)) :
    (Miᵀ * U * Mj) *ᵥ d = b • (pi * d) := by
  rw [← Matrix.mulVec_mulVec, hj, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hU, hi, smul_smul,
    div_mul_cancel₀ b hρ]

/-- **The right multiplicities of a selected piece**: with `M_i d = (b / ρ) d'_i`, `Uᵗ d'_i = d'_j` and
`M_jᵗ d'_j = ρ p_j d`, `(M_iᵗ U M_j)ᵗ d = b p_j d`. -/
theorem multiplicity_reader_transpose (Mi : Matrix ℓ α 𝕜) (Mj : Matrix ℓ' α 𝕜) (U : Matrix ℓ ℓ' 𝕜) (d : α → 𝕜)
    (di : ℓ → 𝕜) (dj : ℓ' → 𝕜) (pj : α → 𝕜) {b ρ : 𝕜} (hρ : ρ ≠ 0) (hi : Mi *ᵥ d = (b / ρ) • di)
    (hU : Uᵀ *ᵥ di = dj) (hj : Mjᵀ *ᵥ dj = ρ • (pj * d)) :
    (Miᵀ * U * Mj)ᵀ *ᵥ d = b • (pj * d) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hi]
  simp only [Matrix.mulVec_smul]
  rw [hU, hj, smul_smul, div_mul_cancel₀ b hρ]

/-- **The trace of a cut of an opened action reader** (Lemmas 13.19 and 15.17): for `Θ = Σ_x B_x ⊗ ρ_x`,
`tr ((A ⊗ 1) Θ) = Σ_x tr (A B_x) tr ρ_x`. -/
theorem trace_kron_one_mul_sum {G Y X : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y] [Fintype X]
    (A : Matrix G G 𝕜) (B : X → Matrix G G 𝕜) (ρ : X → Matrix Y Y 𝕜) :
    Matrix.trace ((A ⊗ₖ (1 : Matrix Y Y 𝕜)) * ∑ x, B x ⊗ₖ ρ x) = ∑ x, Matrix.trace (A * B x) * Matrix.trace (ρ x) := by
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker]

end Multiplicity

end SymPlGH.Evaluation.Odd.Record
