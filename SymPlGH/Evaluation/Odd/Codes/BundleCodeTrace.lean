module

public import SymPlGH.Evaluation.Odd.Codes.BundleCode
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.FrobeniusUnitRegularTrace

/-!
# The trace law of a bundle code with a magic passage (Section 15)

See Section 15.

For the reads `(E, M, U, T)` of a code over the COPY algebra of `X` whose passage `T` has hermitian blocks with
orthogonal rows (`CheckerboardBlockProjections`), the right action of a point `r` on the fibre over `l` is the block
`Q_{r,l}` of the passage (`pointAct_apply_of_checkerboard`), and the multiplication map reads the block of the second
point on the first word (`jt_apply_of_checkerboard`). Then:

* `BundleCodeReads.sum_offBlock_eq_zero`: a matrix commuting with the right actions of the points has vanishing
  partial trace between two different fibres (the blocks `Q_{r,s}` and `Q_{r,j}` are orthogonal);
* `BundleCodeReads.ptrace_M`: **the partial trace over the second input of the product before the multiplication map
  is the trace of the left multiplication of the code**: `Σ_z M(j z; j (x, z)) = Σ_p m(p; (j, x), p)`;
* `BundleCodeReads.traceLaw_of_unitNorm`: **for a code whose scaled unit has squared norm the rank of its projection,
  the scaled product and unit satisfy the trace law** `Σ_z a M(i z; j (x, z)) = conj (b U(j x; i))`, from the
  trace of the left multiplications of a normalized special dagger Frobenius algebra on its support
  (`frobeniusUnitValue_eq_leftTrace`, `frobeniusLeftAction_proj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

section Magic

variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  (T : Matrix (Y × X) (X × Y) ℂ) (h : T * Tᴴ = 1) (h' : Tᴴ * T = 1)

/-- **The right action of a point through a magic passage is its block on each fibre.** -/
theorem pointAct_apply_of_checkerboard (hT : CheckerboardBlockProjections T) (r l l' : X) (y y' : Y) :
    pointAct T h h' r (l, y) (l', y') = if l = l' then T (y, r) (l, y') else 0 := by
  have hherm : ∀ a b, star (T (b, r) (l, a)) = T (a, r) (l, b) := fun a b =>
    congrFun (congrFun (hT.hermitian r l).eq a) b
  have hrow := congrFun (congrFun (hT.rowProduct r l l') y) y'
  simp only [Matrix.mul_apply, passageBlock] at hrow
  rw [pointAct_eq, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
    diagonal_apply, Pi.single_apply]
  have e : ∀ (y'' : Y) (a : X), (∑ y3, ∑ a3, star (T (y3, a3) (l, y)) *
      ((if y3 = y'' then (1 : ℂ) else 0) * if a3 = a then (if a3 = r then 1 else 0) else 0)) * T (y'', a) (l', y') =
      if a = r then T (y, r) (l, y'') * T (y'', r) (l', y') else 0 := by
    intro y'' a
    rw [Finset.sum_eq_single y'' (fun b _ hb => Finset.sum_eq_zero fun c _ => by simp [hb]) (by simp),
      Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (by simp)]
    by_cases ha : a = r
    · subst ha
      simp [hherm]
    · simp [ha]
  simp only [e]
  rw [Finset.sum_congr rfl fun y'' _ => Finset.sum_ite_eq' Finset.univ r _]
  simp only [Finset.mem_univ, ite_true]
  rw [hrow]
  split_ifs <;> rfl

/-- **The multiplication map of a magic passage**: the second point is moved back across the first word by its block
and multiplied with the first point. -/
theorem jt_apply_of_checkerboard (hT : CheckerboardBlockProjections T) (l l1 l2 : X) (y y1 : Y) (y' y2 : Y') :
    jt (copyReg X) (unitaryPass T h h') Y' (l, (y, y')) ((l1, y1), (l2, y2)) =
      (if l = l1 then T (y, l2) (l, y1) else 0) * (if y' = y2 then 1 else 0) := by
  simp only [jt, Matrix.of_apply]
  congr 1
  exact pointAct_apply_of_checkerboard T h h' hT l2 l l1 y y1

end Magic

/-- The trace of the left multiplication by a coordinate vector. -/
theorem trace_frobeniusLeftAction_single {H : Type} [Fintype H] [DecidableEq H] (m : Matrix H (H × H) ℂ) (h : H) :
    (frobeniusLeftAction m (Matrix.of fun p _ => if p = h then (1 : ℂ) else 0)).trace = ∑ p, m p (h, p) := by
  simp [frobeniusLeftAction, insertLeftUnit, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, kroneckerMap_apply]

/-- The pairing of a vector with a coordinate vector. -/
theorem conjTranspose_mul_single {H : Type} [Fintype H] [DecidableEq H] (v : Matrix H Unit ℂ) (h : H) :
    (vᴴ * Matrix.of fun p _ => if p = h then (1 : ℂ) else 0) () () = star (v h ()) := by
  simp [Matrix.mul_apply]

/-- **A left multiplication reads its point on the support** of the first input of the product. -/
theorem frobeniusLeftAction_proj {H : Type} [Fintype H] [DecidableEq H] {m : Matrix H (H × H) ℂ}
    {P : Matrix H H ℂ} (hm : m * (P ⊗ₖ (1 : Matrix H H ℂ)) = m) (a : Matrix H Unit ℂ) :
    frobeniusLeftAction m (P * a) = frobeniusLeftAction m a := by
  ext p q
  have e : ∀ r, ∑ r', m p (r', q) * P r' r = m p (r, q) := by
    intro r
    have h := congrFun (congrFun hm p) (r, q)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  simp only [frobeniusLeftAction, insertLeftUnit, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
    kroneckerMap_apply, Matrix.one_apply, id, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← e r, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r' _ => by ring

namespace BundleCodeReads

variable {Y : Type} [Fintype Y] [DecidableEq Y] (R : BundleCodeReads X Y)

/-- The product before the multiplication map vanishes between different points. -/
theorem M_offDiag {i j : X} (hij : i ≠ j) (z : Y) (w : Y × Y) : R.M (i, z) (j, w) = 0 := by
  obtain ⟨w1, w2⟩ := w
  have e := congrFun (congrFun (R.M_left j) (i, z)) (j, (w1, w2))
  simp only [leftMulR_copyReg, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, diagonal_apply,
    Pi.single_apply, Matrix.one_apply] at e
  simpa [hij, Finset.sum_ite_eq', Finset.sum_ite_eq, Prod.mk.injEq, ite_and] using e

/-- The unit before scaling vanishes between different points. -/
theorem U_offDiag {i j : X} (hij : i ≠ j) (x : Y) : R.U (j, x) (i, ()) = 0 := by
  have e := congrFun (congrFun (R.U_left i) (j, x)) (i, ())
  simp only [leftMulR_copyReg, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, diagonal_apply,
    Pi.single_apply, Matrix.one_apply] at e
  simpa [Ne.symm hij] using e

variable {R}
variable (hT : CheckerboardBlockProjections R.T)
include hT

/-- **The product through a magic passage**: `m(p; (l₁, y₁), (l₂, y₂)) = Σ_y M(p; l₁ (y, y₂)) Q_{l₂,l₁}(y, y₁)`. -/
theorem m_apply (p : X × Y) (l1 l2 : X) (y1 y2 : Y) :
    R.m p ((l1, y1), (l2, y2)) = ∑ y, R.M p (l1, (y, y2)) * R.T (y, l2) (l1, y1) := by
  rw [m, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [J, PT, jt_apply_of_checkerboard R.T R.T_unitary R.T_unitary' hT, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single l1 (fun l _ hl => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun y' _ => by
    simp [hl]) (by simp)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single y2 (fun y' _ hy => by simp [hy]) (by simp)]
  simp

/-- The product vanishes off the point of its first input. -/
theorem m_offDiag {p : X × Y} {l1 : X} (hp : p.1 ≠ l1) (y1 : Y) (q : X × Y) : R.m p ((l1, y1), q) = 0 := by
  obtain ⟨i, z⟩ := p
  obtain ⟨l2, y2⟩ := q
  rw [m_apply hT]
  exact Finset.sum_eq_zero fun y _ => by rw [R.M_offDiag hp, zero_mul]

/-- **A matrix commuting with the right actions of the points has no partial trace between different fibres.** -/
theorem sum_offBlock_eq_zero (N : Matrix (X × Y) (X × Y) ℂ)
    (hN : ∀ r, pointAct R.T R.T_unitary R.T_unitary' r * N = N * pointAct R.T R.T_unitary R.T_unitary' r)
    {j s : X} (hjs : j ≠ s) : ∑ z, N (j, z) (s, z) = 0 := by
  have hsand : ∀ r, N * pointAct R.T R.T_unitary R.T_unitary' r =
      pointAct R.T R.T_unitary R.T_unitary' r * N * pointAct R.T R.T_unitary R.T_unitary' r := by
    intro r
    have hi : pointAct R.T R.T_unitary R.T_unitary' r * pointAct R.T R.T_unitary R.T_unitary' r =
        pointAct R.T R.T_unitary R.T_unitary' r := by
      simpa using pointAct_mul R.T R.T_unitary R.T_unitary' r r
    rw [hN r, Matrix.mul_assoc, hi]
  have hN1 : N = ∑ r, N * pointAct R.T R.T_unitary R.T_unitary' r := by
    rw [← Matrix.mul_sum, sum_pointAct R.T R.T_unitary R.T_unitary', Matrix.mul_one]
  have hent : ∀ r z, (pointAct R.T R.T_unitary R.T_unitary' r * N * pointAct R.T R.T_unitary R.T_unitary' r)
      (j, z) (s, z) = ∑ z'', ∑ z', R.T (z, r) (j, z') * N (j, z') (s, z'') * R.T (z'', r) (s, z) := by
    intro r z
    simp only [Matrix.mul_apply, Fintype.sum_prod_type,
      pointAct_apply_of_checkerboard R.T R.T_unitary R.T_unitary' hT, ite_mul, mul_ite, zero_mul, mul_zero,
      Finset.sum_mul]
    rw [Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true]
    refine Finset.sum_congr rfl fun z'' _ => ?_
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  have hrow : ∀ r z'' z', ∑ z, R.T (z'', r) (s, z) * R.T (z, r) (j, z') = 0 := by
    intro r z'' z'
    have e := congrFun (congrFun (hT.rowProduct r s j) z'') z'
    simp only [Matrix.mul_apply, passageBlock, Ne.symm hjs, ite_false] at e
    simpa using e
  conv_lhs => rw [hN1]
  simp only [Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  simp only [hsand r, hent]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z'' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z' _ => ?_
  have e : ∀ z, R.T (z, r) (j, z') * N (j, z') (s, z'') * R.T (z'', r) (s, z) =
      N (j, z') (s, z'') * (R.T (z'', r) (s, z) * R.T (z, r) (j, z')) := fun z => by ring
  simp only [e, ← Finset.mul_sum, hrow, mul_zero]

/-- **The partial trace of the product before the multiplication map is the trace of a left multiplication of the
code**: `Σ_z M(j z; j (x, z)) = Σ_p m(p; (j, x), p)`. -/
theorem ptrace_M (j : X) (x : Y) : ∑ z, R.M (j, z) (j, (x, z)) = ∑ p, R.m p ((j, x), p) := by
  set N : Matrix (X × Y) (X × Y) ℂ := Matrix.of fun p q => R.m p ((j, x), q) with hNdef
  have hN : ∀ r, pointAct R.T R.T_unitary R.T_unitary' r * N = N * pointAct R.T R.T_unitary R.T_unitary' r := by
    intro r
    ext p q
    have e := congrFun (congrFun (R.pointAct_m r) p) ((j, x), q)
    rw [mul_one_kron_apply, Matrix.mul_apply] at e
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [hNdef, Matrix.of_apply]
    exact e
  have hcol : ∀ y, ∑ l2, R.T (y, l2) (j, x) = if y = x then 1 else 0 := by
    intro y
    have e := congrFun (congrFun (hT.columnSum j) y) x
    simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply] at e
    exact e
  have hM : ∀ z, R.M (j, z) (j, (x, z)) = ∑ l2, R.m (j, z) ((j, x), (l2, z)) := by
    intro z
    simp only [m_apply hT]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [hM]
  rw [Finset.sum_comm, Finset.sum_eq_single j]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · intro l _ hl
      exact Finset.sum_eq_zero fun z _ => m_offDiag hT (p := (l, z)) hl x _
    · simp
  · intro s _ hs
    simpa [hNdef] using sum_offBlock_eq_zero hT N hN (Ne.symm hs)
  · simp

omit hT in
/-- **The trace law of a code with a magic passage and a unit of squared norm the rank of its projection**
(Section 15): `Σ_z a M(i z; j (x, z)) = conj (b U(j x; i))`. -/
theorem traceLaw_of_unitNorm (hT : CheckerboardBlockProjections R.T) {a b : ℂ} (hab : a * b = 1)
    (hs : R.s * ((starRingEnd ℂ) a * a) = 1)
    (hn : ((b • R.η₀)ᴴ * (b • R.η₀)) () () = R.E.trace) (i j : X) (x : Y) :
    ∑ z, a * R.M (i, z) (j, (x, z)) = star (b * R.U (j, x) (i, ())) := by
  by_cases hij : i = j
  · subst hij
    have laws := R.frob_code hab hs
    set e : Matrix (X × Y) Unit ℂ := Matrix.of fun p _ => if p = (i, x) then (1 : ℂ) else 0 with he
    have hEm : R.E * (a • R.m) = a • R.m := by rw [Matrix.mul_smul, R.E_m]
    have hmE : (a • R.m) * (R.E ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) = a • R.m := by rw [Matrix.smul_mul, R.m_E1]
    have hm1E : (a • R.m) * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ R.E) = a • R.m := by rw [Matrix.smul_mul, R.m_1E]
    have hEu : R.E * (b • R.η₀) = b • R.η₀ := by rw [Matrix.mul_smul, R.E_η₀]
    have key := frobeniusUnitValue_eq_leftTrace laws R.E_adj hEm hmE hm1E hEu hn (R.E * e)
      (by rw [← Matrix.mul_assoc, R.E_idem])
    rw [frobeniusLeftAction_proj hmE, trace_frobeniusLeftAction_single, ← Matrix.mul_assoc,
      ← R.E_adj, ← Matrix.conjTranspose_mul, hEu, conjTranspose_mul_single] at key
    have hu : (b • R.η₀) (i, x) () = b * R.U (i, x) (i, ()) := by
      simp only [Matrix.smul_apply, smul_eq_mul, η₀, colA, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.of_apply, mul_one]
      rw [Finset.sum_eq_single i (fun t _ ht => by simp [R.U_offDiag ht]) (by simp)]
      simp
    rw [← Finset.mul_sum, ptrace_M hT, Finset.mul_sum, ← hu, key]
    simp [Matrix.smul_apply]
  · rw [Finset.sum_eq_zero fun z _ => by rw [R.M_offDiag hij, mul_zero], R.U_offDiag hij, mul_zero, star_zero]

end BundleCodeReads

end SymPlGH.Evaluation.Odd.Codes
