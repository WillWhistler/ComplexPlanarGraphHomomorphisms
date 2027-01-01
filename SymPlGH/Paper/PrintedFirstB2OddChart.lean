module

public import SymPlGH.Evaluation.Ordinary.OddChartPlace
public import SymPlGH.Evaluation.Ordinary.ClassStatePlace

/-!
# The range of the chart of the odd wire is a class map (Lemma 17.7)

In coordinates `ι(x)(a, b) = [a = x] S̄(x, b) g(b)` with `g = U f̄ / ‖f‖` (`oddChart`). It is an isometry
(`oddChart_isometry`), and `ι ι*` is `s` times the reading of a diagram of the structural alphabet with
the host state of the field (`fieldCol`): COPY on both legs, the four-cycle on the middle pair, and the
adjoint of the state closing the last two legs (`fieldMulDiagram`, `read_fieldMulDiagram`,
`oddChart_range`). For a lift and an odd residue with a nonzero moment the state is the placed odd
field state, so the range projection is a multiple of one placed class tensor (`oddChart_range_placed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstB2

open SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Parity
open scoped Matrix Kronecker

local notation "Ast" => (Word.letter () : Word Unit)

section Chart

variable {n : ℕ} (D : TriangleData n) (tv : Matrix (Fin n × Fin n) Unit ℂ)

/-- The right multiplication by the field state, as a diagram of the state alphabet. -/
def fieldMulDiagram : Diagram (stateAlphabet D tv).Gen (.tensor Ast Ast) (.tensor Ast Ast) :=
  .comp (.tensor (.gen (Sum.inl StructuralGen.copy)) (.gen (Sum.inl StructuralGen.copy)))
  (.comp (.assoc Ast Ast (.tensor Ast Ast))
  (.comp (.tensor (.id Ast) (.adjoint (.assoc Ast Ast Ast)))
  (.comp (.adjoint (.assoc Ast (.tensor Ast Ast) Ast))
  (.comp (.tensor (.tensor (.id Ast) (.gen (Sum.inl StructuralGen.four))) (.id Ast))
  (.comp (.tensor (.adjoint (.assoc Ast Ast Ast)) (.id Ast))
  (.comp (.assoc (.tensor Ast Ast) Ast Ast)
  (.comp (.tensor (.id (.tensor Ast Ast)) (.adjoint (.gen (Sum.inr StateGen.state))))
    (.unitR (.tensor Ast Ast)))))))))

variable {I : Type} [Fintype I] [DecidableEq I]

/-- First step of the computation of the field multiplication: the associator after two copies. -/
theorem fieldMul_step1 :
    ofEquiv (Equiv.prodAssoc I I (I × I)) * (copyMatrix I ⊗ₖ copyMatrix I) =
      Matrix.of fun (y : I × (I × (I × I))) (x : I × I) =>
        if y.1 = x.1 ∧ y.2.1 = x.1 ∧ y.2.2.1 = x.2 ∧ y.2.2.2 = x.2 then (1 : ℂ) else 0 := by
  ext ⟨y1, y2, y3, y4⟩ ⟨a, d⟩
  rw [ofEquiv_mul]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, copyMatrix, Matrix.of_apply, id,
    Equiv.prodAssoc_symm_apply]
  by_cases h1 : y1 = a <;> by_cases h2 : y2 = a <;> by_cases h3 : y3 = d <;> by_cases h4 : y4 = d <;>
    simp [h1, h2, h3, h4]

local macro "entries" : tactic => `(tactic| (
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type,
    ofEquiv_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodUnique_apply, Equiv.symm_symm]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and, eq_comm, Finset.mul_sum]
  try (split_ifs <;> simp_all)))

/-- Second step of the computation of the field multiplication. -/
theorem fieldMul_step2 :
    ((1 : Matrix I I ℂ) ⊗ₖ (ofEquiv (Equiv.prodAssoc I I I))ᴴ) *
      Matrix.of (fun (y : I × (I × (I × I))) (x : I × I) =>
        if y.1 = x.1 ∧ y.2.1 = x.1 ∧ y.2.2.1 = x.2 ∧ y.2.2.2 = x.2 then (1 : ℂ) else 0) =
      Matrix.of fun (y : I × ((I × I) × I)) (x : I × I) =>
        if y.1 = x.1 ∧ y.2.1.1 = x.1 ∧ y.2.1.2 = x.2 ∧ y.2.2 = x.2 then (1 : ℂ) else 0 := by
  ext ⟨y1, ⟨y2, y3⟩, y4⟩ ⟨a, d⟩
  rw [ofEquiv_adj]
  entries

/-- Third step of the computation of the field multiplication. -/
theorem fieldMul_step3 :
    (ofEquiv (Equiv.prodAssoc I (I × I) I))ᴴ *
      Matrix.of (fun (y : I × ((I × I) × I)) (x : I × I) =>
        if y.1 = x.1 ∧ y.2.1.1 = x.1 ∧ y.2.1.2 = x.2 ∧ y.2.2 = x.2 then (1 : ℂ) else 0) =
      Matrix.of fun (y : (I × (I × I)) × I) (x : I × I) =>
        if y.1.1 = x.1 ∧ y.1.2.1 = x.1 ∧ y.1.2.2 = x.2 ∧ y.2 = x.2 then (1 : ℂ) else 0 := by
  ext ⟨⟨y1, y2, y3⟩, y4⟩ ⟨a, d⟩
  rw [ofEquiv_adj]
  entries

/-- Fourth step of the computation of the field multiplication: inserting `R` in the middle. -/
theorem fieldMul_step4 (R : Matrix (I × I) (I × I) ℂ) :
    (((1 : Matrix I I ℂ) ⊗ₖ R) ⊗ₖ (1 : Matrix I I ℂ)) *
      Matrix.of (fun (y : (I × (I × I)) × I) (x : I × I) =>
        if y.1.1 = x.1 ∧ y.1.2.1 = x.1 ∧ y.1.2.2 = x.2 ∧ y.2 = x.2 then (1 : ℂ) else 0) =
      Matrix.of fun (y : (I × (I × I)) × I) (x : I × I) =>
        if y.1.1 = x.1 ∧ y.2 = x.2 then R y.1.2 x else 0 := by
  ext ⟨⟨y1, y2, y3⟩, y4⟩ ⟨a, d⟩
  entries

/-- Fifth step of the computation of the field multiplication. -/
theorem fieldMul_step5 (R : Matrix (I × I) (I × I) ℂ) :
    ((ofEquiv (Equiv.prodAssoc I I I))ᴴ ⊗ₖ (1 : Matrix I I ℂ)) *
      Matrix.of (fun (y : (I × (I × I)) × I) (x : I × I) =>
        if y.1.1 = x.1 ∧ y.2 = x.2 then R y.1.2 x else 0) =
      Matrix.of fun (y : ((I × I) × I) × I) (x : I × I) =>
        if y.1.1.1 = x.1 ∧ y.2 = x.2 then R (y.1.1.2, y.1.2) x else 0 := by
  ext ⟨⟨⟨y1, y2⟩, y3⟩, y4⟩ ⟨a, d⟩
  rw [ofEquiv_adj]
  entries

/-- Sixth step of the computation of the field multiplication. -/
theorem fieldMul_step6 (R : Matrix (I × I) (I × I) ℂ) :
    ofEquiv (Equiv.prodAssoc (I × I) I I) *
      Matrix.of (fun (y : ((I × I) × I) × I) (x : I × I) =>
        if y.1.1.1 = x.1 ∧ y.2 = x.2 then R (y.1.1.2, y.1.2) x else 0) =
      Matrix.of fun (y : (I × I) × (I × I)) (x : I × I) =>
        if y.1.1 = x.1 ∧ y.2.2 = x.2 then R (y.1.2, y.2.1) x else 0 := by
  ext ⟨⟨y1, y2⟩, y3, y4⟩ ⟨a, d⟩
  entries

/-- Seventh step of the computation of the field multiplication: inserting the state `tv`. -/
theorem fieldMul_step7 (R : Matrix (I × I) (I × I) ℂ) (tv : Matrix (I × I) Unit ℂ) :
    ((1 : Matrix (I × I) (I × I) ℂ) ⊗ₖ tvᴴ) *
      Matrix.of (fun (y : (I × I) × (I × I)) (x : I × I) =>
        if y.1.1 = x.1 ∧ y.2.2 = x.2 then R (y.1.2, y.2.1) x else 0) =
      Matrix.of fun (y : (I × I) × Unit) (x : I × I) =>
        if y.1.1 = x.1 then ∑ c, star (tv (c, x.2) ()) * R (y.1.2, c) x else 0 := by
  ext ⟨⟨y1, y2⟩, u⟩ ⟨a, d⟩
  entries

/-- Eighth step of the computation of the field multiplication: the right unitor. -/
theorem fieldMul_step8 (R : Matrix (I × I) (I × I) ℂ) (tv : Matrix (I × I) Unit ℂ) :
    ofEquiv (Equiv.prodUnique (I × I) Unit) *
      Matrix.of (fun (y : (I × I) × Unit) (x : I × I) =>
        if y.1.1 = x.1 then ∑ c, star (tv (c, x.2) ()) * R (y.1.2, c) x else 0) =
      Matrix.of fun (y : I × I) (x : I × I) =>
        if y.1 = x.1 then ∑ c, star (tv (c, x.2) ()) * R (y.2, c) x else 0 := by
  ext ⟨y1, y2⟩ ⟨a, d⟩
  entries

set_option maxHeartbeats 1000000 in
/-- **The reading of the field multiplication**: `(a', b) ← (a, d)` with weight
`[a' = a] Σ_c t̄(c, d) R(b, c; a, d)`. -/
theorem read_fieldMulDiagram :
    (stateAlphabet D tv).read' (fieldMulDiagram D tv) =
      Matrix.of fun (y : Fin n × Fin n) (x : Fin n × Fin n) =>
        if y.1 = x.1 then ∑ c, star (tv (c, x.2) ()) * fourCycle D (y.2, c) x else 0 := by
  change ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) *
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ tvᴴ) *
      ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) *
      ((ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ fourCycle D) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)))ᴴ *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ) *
      ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)) *
      (copyMatrix (Fin n) ⊗ₖ copyMatrix (Fin n)) = _
  simp only [Matrix.mul_assoc]
  rw [fieldMul_step1, fieldMul_step2, fieldMul_step3, fieldMul_step4, fieldMul_step5, fieldMul_step6, fieldMul_step7, fieldMul_step8]



variable (f : Fin n → ℂ) (nrm : ℂ)

/-- **The host state of the field**, normalised: `S̄(c, d) f(c) Σ_x S(d, x) f̄(x) / (s ‖f‖²)`. -/
def fieldCol : Matrix (Fin n × Fin n) Unit ℂ :=
  Matrix.of fun p _ => (D.scale * chartSqNorm f)⁻¹ * (star (D.H p.1 p.2) * f p.1 * ∑ x, D.H p.2 x * star (f x))


theorem oddChart_mul_adj (a b a' b' : Fin n) :
    (oddChart D f nrm * (oddChart D f nrm)ᴴ) (a, b) (a', b') =
      if a = a' then star (D.H a b) * chartVec D f nrm b * (D.H a b' * star (chartVec D f nrm b')) else 0 := by
  simp only [Matrix.mul_apply, oddChart, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  by_cases h : a = a' <;> simp [h, star_mul']
  exact fun h' => absurd h'.symm h

/-- The rows of the core are orthogonal with norm `n`. -/
theorem core_row_sum (y y' : Fin n) : ∑ b, D.H b y * star (D.H b y') = if y = y' then (n : ℂ) else 0 := by
  have h := congrFun (congrFun D.row_hadamard y) y'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  simpa [D.symmetric] using h

/-- With a normalization `nrm` of squared modulus the chart norm, the chart vector is a unit
    vector. -/
theorem chartVec_norm (hnrm : nrm * star nrm = chartSqNorm f) (hm : chartSqNorm f ≠ 0) :
    ∑ b, star (chartVec D f nrm b) * chartVec D f nrm b = 1 := by
  have hsc : star D.scale = D.scale := D.scale_real
  have expand : ∀ b, star (chartVec D f nrm b) * chartVec D f nrm b =
      (star (D.scale * nrm))⁻¹ * (D.scale * nrm)⁻¹ *
        ∑ y, ∑ y', f y' * star (f y) * (star (D.H b y') * D.H b y) := by
    intro b
    simp only [chartVec, star_mul', star_inv₀, star_sum, star_star, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    ring
  have key : ∑ b, ∑ y, ∑ y', f y' * star (f y) * (star (D.H b y') * D.H b y) =
      (n : ℂ) * chartSqNorm f := by
    rw [Finset.sum_comm]
    have inner : ∀ y, ∑ b, ∑ y', f y' * star (f y) * (star (D.H b y') * D.H b y) =
        (n : ℂ) * (star (f y) * f y) := by
      intro y
      rw [Finset.sum_comm]
      have : ∀ y', ∑ b, f y' * star (f y) * (star (D.H b y') * D.H b y) =
          f y' * star (f y) * (if y = y' then (n : ℂ) else 0) := by
        intro y'
        rw [← Finset.mul_sum, ← core_row_sum D y y']
        refine congrArg (HMul.hMul _) ?_
        exact Finset.sum_congr rfl fun b _ => mul_comm _ _
      simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    simp only [inner, ← Finset.mul_sum, chartSqNorm]
  simp only [expand, ← Finset.mul_sum, key]
  rw [star_mul', hsc, ← hnrm]
  have hs : D.scale ≠ 0 := D.scale_ne_zero
  have hn : nrm ≠ 0 := by
    intro h0; apply hm; rw [← hnrm, h0, zero_mul]
  have hn' : star nrm ≠ 0 := star_ne_zero.mpr hn
  have hsq : (n : ℂ) = D.scale * D.scale := by rw [← D.scale_sq]; ring
  rw [hsq]
  field_simp

/-- `Σ_b |S(x, b)|² |g(b)|² = 1`: the chart is an isometry. -/
theorem oddChart_isometry (hnrm : nrm * star nrm = chartSqNorm f) (hm : chartSqNorm f ≠ 0) :
    (oddChart D f nrm)ᴴ * oddChart D f nrm = 1 := by
  ext x x'
  simp only [Matrix.mul_apply, oddChart, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x (fun a _ ha => by simp [ha]) (by simp)]
  by_cases h : x = x'
  · subst h
    simp only [ite_true]
    rw [← chartVec_norm D f nrm hnrm hm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hu := D.entry_unit x b
    rw [star_mul', star_star]
    linear_combination (star (chartVec D f nrm b) * chartVec D f nrm b) * hu
  · simp [h]


/-- The squared chart norm is real. -/
theorem star_chartSqNorm : star (chartSqNorm f) = chartSqNorm f := by
  simp only [chartSqNorm, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun y _ => mul_comm _ _

/-- The sum over `c` of the conjugated field column against the four-cycle has an explicit closed
    form in the entries of `D.H`, the scale and the squared chart norm of `f`. -/
theorem fieldCol_sum (a b b' : Fin n) :
    ∑ c, star (fieldCol D f (c, b') ()) * fourCycle D (b, c) (a, b') =
      (star D.scale)⁻¹ * (star (chartSqNorm f))⁻¹ * (D.H a b' * star (D.H b a) / n) *
        (∑ x, star (D.H b' x) * f x) * ∑ c, D.H b c * star (f c) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [fieldCol, fourCycle, Matrix.of_apply, star_mul', star_inv₀, star_sum, star_star]
  have hu := D.entry_unit c b'
  linear_combination (star D.scale)⁻¹ * (star (chartSqNorm f))⁻¹ * (D.H a b' * star (D.H b a) / n) *
    (∑ x, star (D.H b' x) * f x) * (D.H b c * star (f c)) * hu

/-- **The range of the chart is the field multiplication** : `j j* = s ·` the reading of
`fieldMulDiagram` at the host state of the field. -/
theorem oddChart_range (hnrm : nrm * star nrm = chartSqNorm f) (hm : chartSqNorm f ≠ 0) :
    oddChart D f nrm * (oddChart D f nrm)ᴴ =
      D.scale • (stateAlphabet D (fieldCol D f)).read' (fieldMulDiagram D (fieldCol D f)) := by
  rw [read_fieldMulDiagram]
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [oddChart_mul_adj]
  change _ = D.scale * (if a = a' then ∑ c, star (fieldCol D f (c, b') ()) * fourCycle D (b, c) (a', b')
    else 0)
  by_cases h : a = a'
  · subst h
    simp only [ite_true]
    rw [fieldCol_sum D f a b b']
    simp only [chartVec, star_mul', star_inv₀, star_sum, star_star]
    have hsc : star D.scale = D.scale := D.scale_real
    have hs : D.scale ≠ 0 := D.scale_ne_zero
    have hn : nrm ≠ 0 := by
      intro h0; apply hm; rw [← hnrm, h0, zero_mul]
    have hn' : star nrm ≠ 0 := star_ne_zero.mpr hn
    have hsq : (n : ℂ) = D.scale * D.scale := by rw [← D.scale_sq]; ring
    rw [hsc, star_chartSqNorm, ← hnrm, hsq, D.symmetric b a]
    field_simp
  · simp [h]




section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y))

/-- **The range projection of the chart of the odd strand is a placed class tensor** (Lemma 17.7): for an odd residue `r < h` with a nonzero moment, `j j*` is `√n` times one generator of the
library alphabet of the class library. -/
theorem oddChart_range_placed (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) {r : ℕ}
    (hr : Odd r) (hrh : r < L.period) (hW : ∃ a, liftMoment L a r ≠ 0) :
    ∃ (F : Diagram (libAlphabet (classLibrary L)).Gen (.tensor (.letter ()) (.letter ()))
        (.tensor (.letter ()) (.letter ()))) (c : ℂ),
      oddChart (triangleDataOfLift L hdiag) (fun a => liftMoment L a r)
          (chartNorm fun a => liftMoment L a r) *
        (oddChart (triangleDataOfLift L hdiag) (fun a => liftMoment L a r)
          (chartNorm fun a => liftMoment L a r))ᴴ =
        c • (libAlphabet (classLibrary L)).read' F := by
  set D := triangleDataOfLift L hdiag
  set f : Fin L.order → ℂ := fun a => liftMoment L a r
  have hm : chartSqNorm f ≠ 0 := momentNorm_ne_zero L hW
  have hcol : fieldCol D f = Matrix.of fun x _ => fieldT L r x := rfl
  have hstar : ∀ m g, g ∈ (classLibrary L).values m → (fun y => star (g y)) ∈ (classLibrary L).values m :=
    fun _ _ hg => classLibrary_star L scale hg
  obtain ⟨P⟩ := exists_placed_read_state D (fieldCol D f) L.order_pos hstar (unit_mem L) (wire_mem L)
    (copy_mem L) (four_mem L) (hcol ▸ fieldT_placed L hdiag hr hrh hW) (fieldMulDiagram D (fieldCol D f))
  refine ⟨.gen ⟨(stateAlphabet D (fieldCol D f)).read' (fieldMulDiagram D (fieldCol D f)), ⟨P⟩⟩,
    D.scale, ?_⟩
  exact oddChart_range D f _ (chartNorm_mul_star f) hm

end Lift

end Chart

end SymPlGH.Paper.PrintedFirstB2
