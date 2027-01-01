module

public import SymPlGH.Evaluation.Ordinary.ClassStatePlace
public import SymPlGH.Evaluation.Ordinary.ClassFieldState

/-!
# The neutral passage of the odd field state on an ordinary sheet

See Section 17. For an odd residue `r` with
`W(r) ≠ 0`, the host state of the odd field, `g(a, b) = S̄(a, b) W_a(r) Σ_x S(b, x) conj W_x(r)`, has
squared norm `n ‖W(r)‖⁴` and sum `n ‖W(r)‖²` (`fieldG_norm`, `fieldG_sum`). Its normalisation `t` is
a unit state with nonzero sum (`fieldT_norm`, `fieldT_sum_ne_zero`), placed in the class library
(`fieldT_placed`), so the Kraus operators of its passage lie in the code
(`fieldPassage_kraus_mem_code`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The host state of the odd field of residue `r`. -/
def fieldG (r : ℕ) : Fin L.order × Fin L.order → ℂ := fun p =>
  star (L.core p.1 p.2) * liftMoment L p.1 r * ∑ x, L.core p.2 x * star (liftMoment L x r)

/-- `‖W(r)‖²`. -/
def momentNorm (r : ℕ) : ℂ := ∑ a, star (liftMoment L a r) * liftMoment L a r

/-- The rows of the core matrix of the library are orthogonal, each of squared norm `L.order`. -/
theorem core_rows (a c : Fin L.order) :
    ∑ y, L.core a y * star (L.core c y) = if a = c then (L.order : ℂ) else 0 := by
  have h := congrFun (congrFun L.hadamard a) c
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply] using h

/-- **The sum of the field state**: `Σ g = n ‖W(r)‖²`. -/
theorem fieldG_sum (r : ℕ) : ∑ p, fieldG L r p = L.order * momentNorm L r := by
  simp only [fieldG, Fintype.sum_prod_type, momentNorm, Finset.mul_sum]
  have e : ∀ a, ∑ b, ∑ x, star (L.core a b) * liftMoment L a r * (L.core b x * star (liftMoment L x r)) =
      L.order * (star (liftMoment L a r) * liftMoment L a r) := fun a => by
    rw [Finset.sum_comm]
    have : ∀ x, ∑ b, star (L.core a b) * liftMoment L a r * (L.core b x * star (liftMoment L x r)) =
        liftMoment L a r * star (liftMoment L x r) * ∑ b, L.core x b * star (L.core a b) := fun x => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [lift_core_symm L b x]
      ring
    simp only [this, core_rows, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  simp only [e]

/-- The vector `V_b = Σ_x S(b, x) conj W_x(r)`. -/
def fieldV (r : ℕ) (b : Fin L.order) : ℂ := ∑ x, L.core b x * star (liftMoment L x r)

/-- The core matrix of the library satisfies `coreᴴ * core = order • 1`. -/
theorem core_conjTranspose_mul : (L.core)ᴴ * L.core = (L.order : ℂ) • (1 : Matrix (Fin L.order) (Fin L.order) ℂ) := by
  have hn : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
  have h : L.core * ((L.order : ℂ)⁻¹ • (L.core)ᴴ) = 1 := by
    rw [Matrix.mul_smul, L.hadamard, smul_smul, inv_mul_cancel₀ hn, one_smul]
  rw [mul_eq_one_comm, Matrix.smul_mul] at h
  calc (L.core)ᴴ * L.core = (L.order : ℂ) • ((L.order : ℂ)⁻¹ • ((L.core)ᴴ * L.core)) := by
        rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    _ = _ := by rw [h]

/-- The squared norm of the field vector of degree `r` is `L.order` times the moment norm. -/
theorem fieldV_norm (r : ℕ) : ∑ b, star (fieldV L r b) * fieldV L r b = L.order * momentNorm L r := by
  have hV : fieldV L r = L.core *ᵥ (fun x => star (liftMoment L x r)) := rfl
  have h1 : ∑ b, star (fieldV L r b) * fieldV L r b = star (fieldV L r) ⬝ᵥ fieldV L r := rfl
  rw [h1, hV, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    core_conjTranspose_mul, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
  simp only [dotProduct, Pi.star_apply, star_star, smul_eq_mul, momentNorm]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Every entry of the core matrix of the library has modulus one. -/
theorem core_unit (a b : Fin L.order) : star (L.core a b) * L.core a b = 1 :=
  SymPlGH.Hardness.Ordinary.IsTorsion.conj_mul_self
    (show SymPlGH.Hardness.Ordinary.IsTorsion (L.core a b) from L.core_torsion a b)

/-- **The squared norm of the field state**: `Σ |g|² = n ‖W(r)‖⁴`. -/
theorem fieldG_norm (r : ℕ) :
    ∑ p, star (fieldG L r p) * fieldG L r p = L.order * momentNorm L r * momentNorm L r := by
  have e : ∀ a b, star (fieldG L r (a, b)) * fieldG L r (a, b) =
      (star (liftMoment L a r) * liftMoment L a r) * (star (fieldV L r b) * fieldV L r b) := by
    intro a b
    simp only [fieldG, fieldV, star_mul', star_star]
    have h := core_unit L a b
    calc _ = (star (L.core a b) * L.core a b) * ((star (liftMoment L a r) * liftMoment L a r) *
          (star (∑ x, L.core b x * star (liftMoment L x r)) *
            ∑ x, L.core b x * star (liftMoment L x r))) := by ring
      _ = _ := by rw [h, one_mul]
  rw [Fintype.sum_prod_type]
  simp only [e, ← Finset.mul_sum, fieldV_norm, ← Finset.sum_mul, momentNorm]
  ring

/-- `‖W(r)‖²` is real. -/
theorem momentNorm_star (r : ℕ) : star (momentNorm L r) = momentNorm L r := by
  simp only [momentNorm, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- `‖W(r)‖² ≠ 0` when some moment of residue `r` is nonzero. -/
theorem momentNorm_ne_zero {r : ℕ} (hW : ∃ a, liftMoment L a r ≠ 0) : momentNorm L r ≠ 0 := by
  obtain ⟨a, ha⟩ := hW
  intro h0
  have hre : ∀ b, 0 ≤ (star (liftMoment L b r) * liftMoment L b r).re := fun b => by
    rw [show star (liftMoment L b r) * liftMoment L b r = (Complex.normSq (liftMoment L b r) : ℂ) from by
      rw [Complex.normSq_eq_conj_mul_self]; rfl]
    simp [Complex.normSq_nonneg]
  have hsum := congrArg Complex.re h0
  simp only [momentNorm, Complex.re_sum, Complex.zero_re] at hsum
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hre b)).mp hsum a (Finset.mem_univ a)
  rw [show star (liftMoment L a r) * liftMoment L a r = (Complex.normSq (liftMoment L a r) : ℂ) from by
    rw [Complex.normSq_eq_conj_mul_self]; rfl] at this
  simp only [Complex.ofReal_re, Complex.normSq_eq_zero] at this
  exact ha this

/-- The normalised odd field state. -/
def fieldT (r : ℕ) : Fin L.order × Fin L.order → ℂ :=
  fun p => ((Real.sqrt L.order : ℂ) * momentNorm L r)⁻¹ * fieldG L r p

/-- The normalized odd field state of degree `r` is a unit vector. -/
theorem fieldT_norm {r : ℕ} (hW : ∃ a, liftMoment L a r ≠ 0) :
    ∑ p, star (fieldT L r p) * fieldT L r p = 1 := by
  have hM := momentNorm_ne_zero L hW
  have hs : ((Real.sqrt L.order : ℂ)) * (Real.sqrt L.order : ℂ) = L.order := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  have hs0 : ((Real.sqrt L.order : ℂ)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hs
    exact (Nat.cast_ne_zero.mpr L.order_pos.ne') hs.symm
  have hsr : star ((Real.sqrt L.order : ℂ)) = (Real.sqrt L.order : ℂ) := Complex.conj_ofReal _
  have e : ∀ p, star (fieldT L r p) * fieldT L r p =
      (((Real.sqrt L.order : ℂ) * momentNorm L r) * ((Real.sqrt L.order : ℂ) * momentNorm L r))⁻¹ *
        (star (fieldG L r p) * fieldG L r p) := fun p => by
    simp only [fieldT, star_mul', star_inv₀, hsr, momentNorm_star, mul_inv]
    ring
  simp only [e, ← Finset.mul_sum, fieldG_norm]
  rw [← hs]
  field_simp

/-- The entries of the normalized odd field state have a nonzero sum. -/
theorem fieldT_sum_ne_zero {r : ℕ} (hW : ∃ a, liftMoment L a r ≠ 0) : ∑ p, fieldT L r p ≠ 0 := by
  have hM := momentNorm_ne_zero L hW
  have hs : ((Real.sqrt L.order : ℂ)) * (Real.sqrt L.order : ℂ) = L.order := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  have hs0 : ((Real.sqrt L.order : ℂ)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hs
    exact (Nat.cast_ne_zero.mpr L.order_pos.ne') hs.symm
  simp only [fieldT, ← Finset.mul_sum, fieldG_sum]
  rw [← hs]
  field_simp
  exact hs0

/-- The field scale `√order * momentNorm` is nonzero. -/
theorem fieldScale_ne_zero {r : ℕ} (hW : ∃ a, liftMoment L a r ≠ 0) :
    (Real.sqrt L.order : ℂ) * momentNorm L r ≠ 0 := by
  refine mul_ne_zero ?_ (momentNorm_ne_zero L hW)
  have hs : ((Real.sqrt L.order : ℂ)) * (Real.sqrt L.order : ℂ) = L.order := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  intro h0; rw [h0, zero_mul] at hs
  exact (Nat.cast_ne_zero.mpr L.order_pos.ne') hs.symm

/-- **The normalised odd field state is placed** in the class library. -/
theorem fieldT_placed (hdiag : ∀ a, L.core a a = 1) {r : ℕ} (hr : Odd r) (hrh : r < L.period)
    (hW : ∃ a, liftMoment L a r ≠ 0) :
    Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Structural.pair)
        (Matrix.of fun x _ => fieldT L r x : Matrix (Fin L.order × Fin L.order) Unit ℂ))) := by
  have hg : (fun y : Fin 2 → Fin L.order => fieldG L r (y 0, y 1)) ∈ (classLibrary L).values 2 :=
    oddFieldState_mem L hdiag hr hrh
  refine ⟨unscale (fieldScale_ne_zero L hW)
    ((boundaryPlace (a := 0) (b := 2) _ hg).congr ?_)⟩
  ext y x
  have e0 : TwoSorted.operatorContour x y 0 = y 0 := contour_right x y 0
  have e1 : TwoSorted.operatorContour x y 1 = y 1 := contour_right x y 1
  change fieldG L r (TwoSorted.operatorContour x y 0, TwoSorted.operatorContour x y 1) =
    ((Real.sqrt L.order : ℂ) * momentNorm L r) * fieldT L r (y 0, y 1)
  rw [e0, e1, fieldT, ← mul_assoc, mul_inv_cancel₀ (fieldScale_ne_zero L hW), one_mul]

/-- **(for Lemma 17.7) for the odd field state**: the Kraus operators of the passage of the normalised
host state of `W(r)` lie in the code of the class library. -/
theorem fieldPassage_kraus_mem_code (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) (S : PlacedUniformCodeModel (classLibrary L) (RingHom.id ℂ))
    {r : ℕ} (hr : Odd r) (hrh : r < L.period) (hW : ∃ a, liftMoment L a r ≠ 0)
    (a : Fin L.order × Fin L.order) :
    adjacentKraus (stateKraus (triangleDataOfLift L hdiag) (fieldT L r)) a ∈ (codeAtomsOf S).code := by
  set D := triangleDataOfLift L hdiag
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  have hstar : ∀ m f, f ∈ (classLibrary L).values m →
      (fun y => star (f y)) ∈ (classLibrary L).values m :=
    fun _ _ hf => classLibrary_star L scale hf
  obtain ⟨F0⟩ := exists_placed_read_state D (Matrix.of fun x _ => fieldT L r x) L.order_pos hstar
    (unit_mem L) (wire_mem L) (copy_mem L) (four_mem L) (fieldT_placed L hdiag hr hrh hW)
    (stateWDiagram D (Matrix.of fun x _ => fieldT L r x))
  have F := F0.congr (by rw [read_stateWDiagram])
  have fin4 := pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos
    ((ordinaryFRT_map_iff M ι).mpr frt) 4
  have member := stateChannel_mem D hstar (fieldT_norm L hW) (fieldT_sum_ne_zero L hW) F fin4
  exact stateKraus_mem_code L hdiag S (fieldT_norm L hW) member a

end SymPlGH.Evaluation.Ordinary
