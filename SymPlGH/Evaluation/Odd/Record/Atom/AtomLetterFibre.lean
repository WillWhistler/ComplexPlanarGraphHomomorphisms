module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomRanges
public import SymPlGH.Evaluation.Symmetric.SeparabilityStandard
public import SymPlGH.Evaluation.Symmetric.FrobeniusStandard
public import SymPlGH.Evaluation.Symmetric.SuperLoop
public import SymPlGH.Algebra.SuperStar.Rescale
public import SymPlGH.Algebra.SuperStar.MatrixChartParity

/-!
# The letter algebras in the fibre at an atom are the matrix superalgebras `End(ℂ^b)`

Lemma 15.17 (`H_Y` is graded-simple; it is a matrix superalgebra `End(S_Y)` with
`dim S_Y = d_B`), Lemma 15.21 (the separability tensor), Lemma 15.17 (the
reading of a special Frobenius algebra; the form is the standard trace), Lemma 15.24 (the
loop of a letter is the square of the difference of its spin dimensions).

In a unitary super fibre `ω` of the ranges, the product and unit of the letter algebra of a piece with loop `b`
rescaled to `(b^{-1/2} m, b^{1/2} u)` (`AtomWord.mS`, `AtomWord.uS`) read as a special dagger Frobenius matrix
superalgebra whose separability operator is `z ↦ (⟨u, z⟩ / b²) u` (`AtomWord.sep_special`, from the separability law
`AtomWord.sepMor_rMul`). The separability theorem `card_eq_sq_of_sep` then gives the dimension of the fibre of the
letter, `b²` (`AtomWord.letter_dim`). The equality of the two positive closures of the Frobenius cup (the counit is a
trace) is thus a consequence of the Frobenius and separability laws, not a hypothesis.

So the counit is an ordinary trace, the letter algebra is a standard finite `*`-superalgebra (`letterAlgebra`), it is
graded-simple by the separability law, and it has a unitary chart as `End(ℂ^b)` (`exists_matrixChart`). The trace of
the parity of the letter is the square of the difference `t` of its even and odd spin dimensions, so the chart can be
taken with the `(b + t)/2` even indices first (`AtomWord.exists_atomChart`); this trace is the reading of the loop of
the letter (`AtomWord.trace_γ_of_loop`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric OrderedCoordinateMatrix
open SymPlGH.Algebra.SuperStar (vecTensor FinSuperStarAlgebra ofFrobenius MatrixChart matCoords exists_matrixChart
  colOf sepVec card_eq_sq_of_sep frob_trace_of_unitNorm sum_sgn_eq)
open SymPlGH.Algebra.Super (gradingOp sgn sgn_zero sgn_one)
open SymPlGH.CopyPartition (SpecialDaggerFrobeniusMatrix)
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open scoped Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace AtomWord

open AtomDatum

variable {D : AtomDatum laws}

/-! ### The special pair -/

/-- The rescaling factor `b^{-1/2}`. -/
abbrev sc (b : ℝ) : ℝ := (Real.sqrt b)⁻¹

/-- The scale `sc b` satisfies `sc b · sc b · b = 1` for `b > 0`. -/
theorem sc_sq {b : ℝ} (hb : 0 < b) : (sc b : ℂ) * (sc b : ℂ) * (b : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, sc, ← sq, inv_pow, Real.sq_sqrt hb.le, inv_mul_cancel₀ hb.ne']
  simp

/-- The scale `sc b` is the inverse of `√b` for `b > 0`. -/
theorem sc_mul_sqrt {b : ℝ} (hb : 0 < b) : (sc b : ℂ) * (Real.sqrt b : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, sc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hb).ne']
  simp


variable (D) in
/-- The loop of the letter of a piece, `b = dim`. -/
abbrev lp (a : Fin D.p) : ℝ := (D.W.dim (D.ty a) : ℝ)

/-- The loop value of a letter is positive. -/
theorem lp_pos (a : Fin D.p) : 0 < lp D a := by exact_mod_cast D.hW.dim_pos (D.ty a)

variable (D) in
/-- The special product `b^{-1/2} m`. -/
abbrev mS (a : Fin D.p) : XR D [a] ⊗ XR D [a] ⟶ XR D [a] := (sc (lp D a) : ℂ) • rMul D a

variable (D) in
/-- The unit `b^{1/2} u` of the special product. -/
abbrev uS (a : Fin D.p) : 𝟙_ (Ranges D) ⟶ XR D [a] := (Real.sqrt (lp D a) : ℂ) • rUnit D a

/-- The dagger of the ranges commutes with multiplication by a real scalar. -/
theorem adjoint_real_smul {A B : Ranges D} (r : ℝ) (f : A ⟶ B) :
    (rangesDagger D).adjoint ((r : ℂ) • f) = (r : ℂ) • (rangesDagger D).adjoint f := by
  rw [map_smulₛₗ, Complex.conj_ofReal]

/-- The multiplication of the range of a letter is associative. -/
theorem mS_assoc (a : Fin D.p) : (mS D a ▷ XR D [a]) ≫ mS D a =
    (α_ (XR D [a]) (XR D [a]) (XR D [a])).hom ≫ (XR D [a] ◁ mS D a) ≫ mS D a := by
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, rMul_assoc]

/-- The unit of the range of a letter is a left unit for its multiplication. -/
theorem mS_unitL (a : Fin D.p) : (λ_ (XR D [a])).inv ≫ (uS D a ▷ XR D [a]) ≫ mS D a = 𝟙 _ := by
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, rUnit_left, smul_smul]
  rw [sc_mul_sqrt (lp_pos a), one_smul]

/-- The unit of the range of a letter is a right unit for its multiplication. -/
theorem mS_unitR (a : Fin D.p) : (ρ_ (XR D [a])).inv ≫ (XR D [a] ◁ uS D a) ≫ mS D a = 𝟙 _ := by
  simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, rUnit_right, smul_smul]
  rw [sc_mul_sqrt (lp_pos a), one_smul]

/-- The multiplication of the range of a letter is special: it composed with its adjoint is the identity. -/
theorem mS_special (a : Fin D.p) : (rangesDagger D).adjoint (mS D a) ≫ mS D a = 𝟙 _ := by
  rw [adjoint_real_smul, Linear.smul_comp, Linear.comp_smul, rMul_loop, smul_smul, smul_smul,
    show ((D.W.dim (D.ty a) : ℕ) : ℂ) = (lp D a : ℂ) by simp, sc_sq (lp_pos a), one_smul]

/-- The multiplication of the range of a letter satisfies the Frobenius law. -/
theorem mS_frob (a : Fin D.p) : (XR D [a] ◁ (rangesDagger D).adjoint (mS D a)) ≫
    (α_ (XR D [a]) (XR D [a]) (XR D [a])).inv ≫ (mS D a ▷ XR D [a]) =
      mS D a ≫ (rangesDagger D).adjoint (mS D a) := by
  rw [adjoint_real_smul]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, rMul_frob]

/-- **The norm of the special unit**: `u_S^† u_S = b²`. -/
theorem uS_norm (a : Fin D.p) (hinc : R.prod D.ev (D.W.inc (D.ty a)) = D.ev) :
    uS D a ≫ (rangesDagger D).adjoint (uS D a) = ((lp D a : ℂ) ^ 2) • 𝟙 _ := by
  rw [adjoint_real_smul, Linear.smul_comp, Linear.comp_smul, rUnit_norm a hinc, smul_smul, smul_smul,
    show ((D.W.dim (D.ty a) : ℕ) : ℂ) = (lp D a : ℂ) by simp, ← Complex.ofReal_mul, Real.mul_self_sqrt (lp_pos a).le,
    sq]

/-- The Frobenius cup of the special multiplication equals that of the read multiplication. -/
theorem frobeniusCup_special (a : Fin D.p) :
    frobeniusCup (rangesDagger D) (mS D a) (uS D a) = frobeniusCup (rangesDagger D) (rMul D a) (rUnit D a) := by
  unfold frobeniusCup
  rw [adjoint_real_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm, sc_mul_sqrt (lp_pos a), one_smul]

/-- The separability morphism under real rescalings of the product and the unit. -/
theorem sepMor_smul {X : Ranges D} (m : X ⊗ X ⟶ X) (η : 𝟙_ (Ranges D) ⟶ X) (s t : ℝ) :
    Symmetric.sepMor (rangesDagger D) ((s : ℂ) • m) ((t : ℂ) • η) =
      ((t * s * s * s : ℝ) : ℂ) • Symmetric.sepMor (rangesDagger D) m η := by
  unfold Symmetric.sepMor algCup
  rw [adjoint_real_smul]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  push_cast
  ring

/-- **The separability law of the special pair**: `Z = b^{-2} u_S^† u_S`. -/
theorem sepMor_special (a : Fin D.p) :
    Symmetric.sepMor (rangesDagger D) (mS D a) (uS D a) =
      ((1 / lp D a ^ 2 : ℝ) : ℂ) • ((rangesDagger D).adjoint (uS D a) ≫ uS D a) := by
  have hb := lp_pos a
  have hs : Real.sqrt (lp D a) ^ 2 = lp D a := Real.sq_sqrt hb.le
  have hs0 : Real.sqrt (lp D a) ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have key : Real.sqrt (lp D a) * sc (lp D a) * sc (lp D a) * sc (lp D a) =
      1 / lp D a ^ 2 * Real.sqrt (lp D a) * Real.sqrt (lp D a) := by
    have hlp : lp D a = Real.sqrt (lp D a) ^ 2 := hs.symm
    set r := Real.sqrt (lp D a) with hr
    simp only [sc, ← hr]
    rw [hlp]
    field_simp
  rw [sepMor_smul, sepMor_rMul, adjoint_real_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, smul_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, key]

variable (ω : UnitarySuperFibre (Ranges D) (rangesDagger D))

/-- The reading of the special product. -/
abbrev MS (a : Fin D.p) : Matrix (Fin (ω.n (XR D [a]))) (Fin (ω.n (XR D [a])) × Fin (ω.n (XR D [a]))) ℂ :=
  ω.map (mS D a) * ω.J (XR D [a]) (XR D [a])

/-- The read multiplication and unit of a letter form a special dagger Frobenius matrix algebra. -/
theorem special_laws (a : Fin D.p) : SpecialDaggerFrobeniusMatrix (MS ω a) (colOf (ω.unitVec (uS D a))) 1 :=
  ω.specialDaggerFrobenius_reading _ _ (mS_assoc a) (mS_unitL a) (mS_unitR a) (mS_special a) (mS_frob a)

/-- **The separability operator of the special reading** is `z ↦ (⟨u, z⟩ / b²) u`. -/
theorem sep_special (a : Fin D.p) (z : Fin (ω.n (XR D [a])) → ℂ) :
    sepVec (MS ω a) (ω.unitVec (uS D a)) (ω.γ (XR D [a])) z =
      ((star (ω.unitVec (uS D a)) ⬝ᵥ z) / ((D.W.dim (D.ty a) : ℕ) : ℂ) ^ 2) • ω.unitVec (uS D a) := by
  have h := ω.map_sepMor_mulVec (mS D a) (uS D a) z
  rw [sepMor_special, map_smul, ω.map_unit_adjoint, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    smul_smul] at h
  refine h.symm.trans ?_
  congr 1
  push_cast
  ring

/-- **The fibre of a letter has dimension `b²`** (Lemma 15.17), by the separability theorem. -/
theorem letter_dim (a : Fin D.p) (hinc : R.prod D.ev (D.W.inc (D.ty a)) = D.ev) :
    ω.n (XR D [a]) = D.W.dim (D.ty a) ^ 2 := by
  have hnorm : star (ω.unitVec (uS D a)) ⬝ᵥ ω.unitVec (uS D a) = ((D.W.dim (D.ty a) : ℕ) : ℂ) ^ 2 := by
    rw [ω.unitNorm_reading _ (uS_norm a hinc)]
    simp
  exact card_eq_sq_of_sep (special_laws ω a) (ω.involution _) (ω.selfAdjoint _) (ω.reading_even _)
    (ω.reading_unit_even _) (D.hW.dim_pos (D.ty a)) hnorm (sep_special ω a)

/-- The unit of the range of a letter, composed with its adjoint, is the dimension of the range times the identity. -/
theorem uS_norm_dim (a : Fin D.p) (hinc : R.prod D.ev (D.W.inc (D.ty a)) = D.ev) :
    uS D a ≫ (rangesDagger D).adjoint (uS D a) = (ω.n (XR D [a]) : ℂ) • 𝟙 _ := by
  rw [uS_norm a hinc, letter_dim ω a hinc]
  push_cast
  rfl

/-! ### The letter algebra -/

/-- The reading of the product of the letter algebra. -/
abbrev mRead (a : Fin D.p) : Matrix (Fin (ω.n (XR D [a]))) (Fin (ω.n (XR D [a])) × Fin (ω.n (XR D [a]))) ℂ :=
  ω.map (rMul D a) * ω.J (XR D [a]) (XR D [a])

/-- **The finite star superalgebra reading of the special letter algebra.** -/
def specialAlgebra (a : Fin D.p) (hinc : R.prod D.ev (D.W.inc (D.ty a)) = D.ev) : FinSuperStarAlgebra :=
  ofFrobenius (MS ω a) (ω.unitVec (uS D a)) (ω.γ (XR D [a])) (special_laws ω a) (ω.involution _) (ω.selfAdjoint _)
    (ω.reading_even _) (ω.reading_unit_even _)
    (ω.trace_of_unitNorm (mS_assoc a) (mS_unitL a) (mS_unitR a) (mS_special a) (mS_frob a) (uS_norm_dim ω a hinc))

/-- **The letter algebra in the fibre, standard** (Lemma 15.17: the positive bends are standard). -/
def letterAlgebra (a : Fin D.p) (hinc : R.prod D.ev (D.W.inc (D.ty a)) = D.ev) : FinSuperStarAlgebra :=
  (specialAlgebra ω a hinc).standardize

variable {ω}

/-- The standard scale of the special algebra of a letter is the scale of its loop value. -/
theorem specialAlgebra_scale (a : Fin D.p) (hinc : R.prod D.ev (D.W.inc (D.ty a)) = D.ev) :
    (specialAlgebra ω a hinc).standardScale = sc (lp D a) := by
  have hb := lp_pos a
  have hN : ((specialAlgebra ω a hinc).N : ℝ) = lp D a ^ 2 := by
    change ((ω.n (XR D [a]) : ℕ) : ℝ) = _
    rw [letter_dim ω a hinc]
    push_cast
    rfl
  have hsum : (∑ i, ‖(specialAlgebra ω a hinc).u i‖ ^ 2 : ℝ) = lp D a ^ 2 := by
    have h1 := (specialAlgebra ω a hinc).τ_u_eq
    have h2 : (specialAlgebra ω a hinc).τ (specialAlgebra ω a hinc).u = ((lp D a : ℂ) ^ 2) :=
      ω.unitNorm_reading _ (uS_norm a hinc)
    rw [h2] at h1
    exact_mod_cast h1.symm
  have hN0 : (specialAlgebra ω a hinc).N ≠ 0 := by
    intro h0
    rw [h0] at hN
    have : (0 : ℝ) < lp D a ^ 2 := by positivity
    simp at hN
    linarith
  unfold FinSuperStarAlgebra.standardScale
  simp only [hN0, ↓reduceIte]
  rw [hN, hsum, Real.sqrt_sq hb.le, sc, ← Real.sqrt_inv]
  congr 1
  field_simp

/-- The multiplication of the letter algebra is the read multiplication of the letter. -/
theorem letterAlgebra_m (a : Fin D.p) (hinc : R.prod D.ev (D.W.inc (D.ty a)) = D.ev) :
    (letterAlgebra ω a hinc).m = mRead ω a := by
  change ((((specialAlgebra ω a hinc).standardScale : ℝ) : ℂ)⁻¹) • MS ω a = _
  have hne : ((sc (lp D a) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (lp_pos a)).ne')
  rw [specialAlgebra_scale, MS, map_smul, Matrix.smul_mul]
  exact inv_smul_smul₀ hne _

/-- The unit of the letter algebra is the unit vector of the read unit. -/
theorem letterAlgebra_u (a : Fin D.p) (hinc : R.prod D.ev (D.W.inc (D.ty a)) = D.ev) :
    (letterAlgebra ω a hinc).u = ω.unitVec (rUnit D a) := by
  change (((specialAlgebra ω a hinc).standardScale : ℝ) : ℂ) • ω.unitVec (uS D a) = _
  rw [specialAlgebra_scale]
  funext k
  simp only [UnitarySuperFibre.unitVec, Pi.smul_apply, map_smul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
    sc_mul_sqrt (lp_pos a), one_mul]

/-- The grading of the letter algebra is the parity of the range of the letter. -/
theorem letterAlgebra_γ (a : Fin D.p) (hinc : R.prod D.ev (D.W.inc (D.ty a)) = D.ev) :
    (letterAlgebra ω a hinc).γ = ω.γ (XR D [a]) := rfl

/-- The dimension of the letter algebra is the square of the dimension of the type of the letter. -/
theorem letterAlgebra_N (a : Fin D.p) (hinc : R.prod D.ev (D.W.inc (D.ty a)) = D.ev) :
    (letterAlgebra ω a hinc).N = D.W.dim (D.ty a) ^ 2 := letter_dim ω a hinc

/-- **The letter algebra is graded-simple** (Lemma 15.17), by the separability law. -/
theorem letterAlgebra_gradedSimple (a : Fin D.p) (hinc : R.prod D.ev (D.W.inc (D.ty a)) = D.ev) :
    (letterAlgebra ω a hinc).GradedSimple :=
  (ω.gradedSimple_iff_sepMor (rMul D a) (rUnit D a) (letterAlgebra ω a hinc) rfl
    (fun k i j => by rw [letterAlgebra_m]; rfl)
    (fun k => by rw [letterAlgebra_u]; rfl)
    (fun k l => by rw [letterAlgebra_γ]; rfl)).mpr ⟨1, by rw [one_smul, sepMor_rMul]⟩

/-! ### Charts of the letter algebras -/

variable (ω) in
/-- **A chart of the letter algebra of a piece** (for Lemma 15.16): a unitary from the matrix units of
`End(ℂ^b)` to the fibre of the letter, carrying the matrix product, the identity and `X ↦ Γ X Γ` to the reading of
the product, the unit and the parity. -/
structure AtomChart (a : Fin D.p) (par : Fin (D.W.dim (D.ty a)) → ZMod 2) where
  c : Matrix (Fin (ω.n (XR D [a]))) (Fin (D.W.dim (D.ty a)) × Fin (D.W.dim (D.ty a))) ℂ
  iso : cᴴ * c = 1
  coiso : c * cᴴ = 1
  mul : ∀ X Z : Matrix (Fin (D.W.dim (D.ty a))) (Fin (D.W.dim (D.ty a))) ℂ,
    mRead ω a *ᵥ vecTensor (c *ᵥ matCoords X) (c *ᵥ matCoords Z) = c *ᵥ matCoords (X * Z)
  unit : c *ᵥ matCoords (1 : Matrix (Fin (D.W.dim (D.ty a))) (Fin (D.W.dim (D.ty a))) ℂ) = ω.unitVec (rUnit D a)
  parity : ∀ M : Matrix (Fin (D.W.dim (D.ty a))) (Fin (D.W.dim (D.ty a))) ℂ,
    ω.γ (XR D [a]) *ᵥ (c *ᵥ matCoords M) = c *ᵥ matCoords (gradingOp par * M * gradingOp par)

/-- The parities with the `(b + t)/2` even indices first. -/
def evenFirst (b t : ℕ) : Fin b → ZMod 2 := fun i => if 2 * i.val < b + t then 0 else 1

/-- The superdimension of the parities with the even indices first. -/
theorem sum_sgn_evenFirst {b t : ℕ} (ht : t ≤ b) (he : Even (b + t)) :
    ∑ i, sgn (evenFirst b t i) = (t : ℂ) := by
  obtain ⟨m, hm⟩ := he
  have hmb : m ≤ b := by omega
  have hsplit : ∀ i : Fin b, sgn (evenFirst b t i) = if i.val < m then 1 else -1 := by
    intro i
    unfold evenFirst
    by_cases h : i.val < m
    · have h2 : 2 * i.val < b + t := by omega
      simp [h, h2, sgn_zero]
    · have h2 : ¬ 2 * i.val < b + t := by omega
      simp [h, h2, sgn_one]
  simp only [hsplit]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then (1 : ℂ) else -1),
    ← Finset.sum_range_add_sum_Ico _ hmb]
  have h1 : ∑ i ∈ Finset.range m, (if i < m then (1 : ℂ) else -1) = m := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) (fun i hi => by simp [Finset.mem_range.mp hi])]
    simp
  have h2 : ∑ i ∈ Finset.Ico m b, (if i < m then (1 : ℂ) else -1) = -((b - m : ℕ) : ℂ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℂ)) (fun i hi => by
      have hi' : ¬ i < m := by simp only [Finset.mem_Ico] at hi; omega
      simp [hi'])]
    simp
  rw [h1, h2, Nat.cast_sub hmb]
  have : (t : ℂ) = (m : ℂ) + m - b := by
    have h2 : ((b + t : ℕ) : ℂ) = ((m + m : ℕ) : ℂ) := by rw [hm]
    push_cast at h2
    linear_combination h2
  rw [this]
  ring

/-- **A chart of the letter algebra with the even indices first** (Lemma 15.16): `t ≤ b`,
`b + t` even, the trace of the parity of the letter is `t²`. -/
theorem exists_atomChart (a : Fin D.p) (hinc : R.prod D.ev (D.W.inc (D.ty a)) = D.ev) :
    ∃ t : ℕ, t ≤ D.W.dim (D.ty a) ∧ Even (D.W.dim (D.ty a) + t) ∧ (ω.γ (XR D [a])).trace = (t : ℂ) ^ 2 ∧
      Nonempty (AtomChart ω a (evenFirst (D.W.dim (D.ty a)) t)) := by
  set b := D.W.dim (D.ty a) with hbdef
  have hs : 0 < b := D.hW.dim_pos (D.ty a)
  obtain ⟨par, ⟨ch⟩⟩ := exists_matrixChart (letterAlgebra_gradedSimple a hinc)
    (specialAlgebra ω a hinc).standard_standardize hs (letterAlgebra_N a hinc)
  set k := (Finset.univ.filter fun i => par i = 0).card with hk
  have hkb : k ≤ b := by
    rw [hk]
    exact (Finset.card_filter_le _ _).trans (by simp)
  set t : ℕ := if b ≤ 2 * k then 2 * k - b else b - 2 * k with htdef
  have htb : t ≤ b := by rw [htdef]; split_ifs <;> omega
  have hte : Even (b + t) := by
    rw [htdef]
    split_ifs with h
    · exact ⟨k, by omega⟩
    · exact ⟨b - k, by omega⟩
  have htr : (ω.γ (XR D [a])).trace = (t : ℂ) ^ 2 := by
    have htr0 : (ω.γ (XR D [a])).trace = (∑ i, sgn (par i)) ^ 2 := ch.trace_γ
    rw [htr0, sum_sgn_eq, ← hk]
    rw [htdef]
    split_ifs with h
    · rw [Nat.cast_sub h]
      push_cast
      ring
    · rw [Nat.cast_sub (by omega : 2 * k ≤ b)]
      push_cast
      ring
  refine ⟨t, htb, hte, htr, ?_⟩
  obtain ⟨ch'⟩ := ch.ofTrace (evenFirst b t) (htr.trans (by rw [sum_sgn_evenFirst htb hte]))
  refine ⟨⟨ch'.c, ch'.iso, ch'.coiso, fun X Z => ?_, ch'.unit.trans (letterAlgebra_u a hinc), ch'.parity⟩⟩
  have h := ch'.mul X Z
  rw [FinSuperStarAlgebra.mul, letterAlgebra_m] at h
  exact h

/-! ### The loop -/

/-- **The reading of the loop is the trace of the parity** (for Lemma 15.16): if the loop of the letter
at the atom is `c` times the unit, the trace of the parity of the fibre of the letter is `c`. -/
theorem trace_γ_of_loop (a : Fin D.p) (hinc : R.prod D.ev (D.W.inc (D.ty a)) = D.ev) {c : L.K}
    (hc : D.loopMap a = c • D.idm []) : (ω.γ (XR D [a])).trace = L.complexEmbedding c := by
  have hloopW : loopW (D := D) a = L.complexEmbedding c • 𝟙 _ := by
    rw [loopW_eq]
    exact (ofAt_congr hc _ (at_smul c (D.at_idm []))).trans ((ofAt_smul c (D.at_idm [])).trans (by rw [ofAt_idm]; rfl))
  have hlift : frobeniusCup (rangesDagger D) (mS D a) (uS D a) ≫ (β_ (XR D [a]) (XR D [a])).hom ≫
      (rangesDagger D).adjoint (frobeniusCup (rangesDagger D) (mS D a) (uS D a)) =
        L.complexEmbedding c • 𝟙 (𝟙_ (Ranges D)) := by
    rw [frobeniusCup_special, ← lift_loopW, hloopW]
    exact (lift_smul (U := []) (V := []) _ _).trans (congrArg (_ • ·) (lift_id []))
  exact ω.trace_γ_of_superLoop (mS D a) (uS D a) (mS_unitL a) (mS_unitR a) (mS_frob a)
    (ω.closure_of_unitNorm (mS_assoc a) (mS_unitL a) (mS_unitR a) (mS_special a) (mS_frob a) (uS_norm_dim ω a hinc))
    hlift

end AtomWord

end SymPlGH.Evaluation.Odd.Record
