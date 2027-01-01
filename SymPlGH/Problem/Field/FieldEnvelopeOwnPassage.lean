module

public import SymPlGH.Problem.Field.FieldEnvelopeParallel
public import SymPlGH.Problem.Native.NativeLeftChargedCycle
public import SymPlGH.Problem.Field.FieldChannelAnchors
public import SymPlGH.Core.CurrentEnvelopeSlide

/-!
# The own passage of the field current on the envelope of the field

Section 14 (field currents): on `A_L`, by Section 14 the block of the own passage
of conj(M_f) from x to z is read on the orthonormal vectors `J y_C`, and the compression of the unitary own passage to
A_L ⊗ J(Y_f) is the unitary J chi^Y_ab J^*: the own passage maps A_L ⊗ J(Y_f) onto J(Y_f) ⊗ A_L, and J
intertwines. The field rows at the pin `(x, z)` are `U(x, z) ρ_(x z)(y)`, `ρ_(x z)(y) = conj(H^a_(x y)) H^b_(z y)`,
so the rows of the field range are parallel to the compressed cycle vectors (`fieldRange_conj_parallel`); the
compressions of the own blocks of the current are then multiples of the blocks of `chi^Y_ab`, and the two
resolutions of the identity force the multiples to be one (`currentPassage_envelope_slide`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.Envelope Matrix
open scoped BigOperators Matrix Classical

variable {q period : ℕ} {P : Presentation q q}

/-- The compression of a rank-one block by an isometry is the rank-one block of the compressed vector. -/
theorem compress_vecMulVec {X Y : Type*} [Fintype X] [Fintype Y] (G : Matrix X Y ℂ) (v : X → ℂ) :
    Gᴴ * vecMulVec v (star v) * G = vecMulVec (Gᴴ *ᵥ v) (star (Gᴴ *ᵥ v)) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
    Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The field rows factor through the cycle vectors** (Section 14 (b)): for the field current of
two matrices `A`, `B`, `rows_y(x, z) = U(x, z) conj(A_(x y)) B_(z y)`. -/
theorem fieldRows_factor (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ t, embed (conj t) = star (embed t)) (A B : Matrix (Fin q) (Fin q) P.field.K)
    (f : Fin q → P.field.K) (y : Fin q) (p : Fin q × Fin q) :
    embed (fieldCurrentHost conj A B f y p) =
      fieldCurrentMiddle (A.map embed) (B.map embed) (embed ∘ f) p.1 p.2 *
        (star (embed (A p.1 y)) * embed (B p.2 y)) := by
  change embed (fieldCurrent conj _ _ f y p.1 p.2) = _
  rw [fieldCurrent_embed embed conj compatible, fieldCurrent_apply]
  simp only [Matrix.map_apply]
  ring

/-- **The own passage of the field current slides through the envelope of the field** (Section 14): let `J` be the
isometric atom chart of a current containing the field range `V` of the field current of `A`, `B` (the envelope
`J(Y_f)`), whose own passage `checkerboardCurrentOppositePassage √q J` is a passage of projections, and let the
field packet's passage of the strand be `restrictProbePassage G (q^{-1} L)` on the field classes, a passage of
projections, `L` the four-cycle with the rank-one blocks `|ρ_(x z)><ρ_(x z)|`, `ρ_(x z)(y) = conj(A_(x y)) B_(z y)`.
Then every block of the own passage restricted to `J^* V` is the block of the field passage. The column vertex is
`L = leftChargedCycleMatrix` with `A`, `B` the powers `a`, `b` of the block; the row vertex is the mirror. -/
theorem fieldEnvelope_ownSlide (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ t, embed (conj t) = star (embed t)) (A B : Matrix (Fin q) (Fin q) P.field.K)
    (f : Fin q → P.field.K) {mass : ℕ} (positive : 0 < mass)
    (chart : FieldReaderClassChart conj (fieldCurrentHost conj A B f) mass)
    [Fintype (FieldReaderClass (fieldCurrentHost conj A B f))]
    {M : Type} [Fintype M] [DecidableEq M] (J : Matrix (Fin q × Fin q) M ℂ)
    (own : CheckerboardBlockProjections (checkerboardCurrentOppositePassage (Real.sqrt (q : ℝ) : ℂ) J))
    (contained : J * Jᴴ * fieldRangeInclusion embed (fieldCurrentHost conj A B f) mass =
      fieldRangeInclusion embed (fieldCurrentHost conj A B f) mass)
    (Lcyc : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (hL : ∀ z x, passageBlock Lcyc z x = vecMulVec (fun y => star (embed (A x y)) * embed (B z y))
      (star (fun y => star (embed (A x y)) * embed (B z y))))
    (blocks : CheckerboardBlockProjections (restrictProbePassage (fieldClassInclusion chart embed) ((q : ℂ)⁻¹ • Lcyc)))
    (z x : Fin q) :
    let V := fieldRangeInclusion embed (fieldCurrentHost conj A B f) mass
    passageBlock (checkerboardCurrentOppositePassage (Real.sqrt (q : ℝ) : ℂ) J) z x * (Jᴴ * V) =
      (Jᴴ * V) * passageBlock (restrictProbePassage (fieldClassInclusion chart embed) ((q : ℂ)⁻¹ • Lcyc)) z x := by
  intro V
  have hs : star ((Real.sqrt (q : ℝ) : ℂ)) * (Real.sqrt (q : ℝ) : ℂ) = (q : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  refine currentPassage_envelope_slide (q : ℂ) _ hs J own V contained
    (fieldRangeInclusion_isometry chart embed positive compatible) _ blocks
    (fun x z => (fieldClassInclusion chart embed)ᴴ *ᵥ fun y => star (embed (A x y)) * embed (B z y))
    (fun z x => ?_) (fun x z => ?_) z x
  · rw [restrictProbePassage_block]
    have hb : passageBlock ((q : ℂ)⁻¹ • Lcyc) z x = (q : ℂ)⁻¹ • passageBlock Lcyc z x := rfl
    rw [hb, hL, Matrix.mul_smul, Matrix.smul_mul, compress_vecMulVec]
  · exact fieldRange_conj_parallel chart embed compatible (fun p y => star (embed (A p.1 y)) * embed (B p.2 y))
      (fun p => fieldCurrentMiddle _ _ _ p.1 p.2) (fun y p => fieldRows_factor embed conj compatible A B f y p) (x, z)

/-- The column vertex: the four-cycle of the powers `a`, `b` of the block has the rank-one blocks of the cycle
vectors. -/
theorem leftChargedCycleMatrix_block_powers (embed : P.field.K →+* ℂ) (a b : Fin period) (z x : Fin q) :
    passageBlock (leftChargedCycleMatrix embed a b) z x =
      vecMulVec (fun y => star (embed ((Matrix.of fun x y => P.block x y ^ a.val) x y)) *
          embed ((Matrix.of fun x y => P.block x y ^ b.val) z y))
        (star (fun y => star (embed ((Matrix.of fun x y => P.block x y ^ a.val) x y)) *
          embed ((Matrix.of fun x y => P.block x y ^ b.val) z y))) :=
  leftChargedCycleMatrix_block embed a b x z

end SymPlGH.TwoSorted.FieldReaderCycle
