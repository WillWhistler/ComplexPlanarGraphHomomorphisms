module

public import SymPlGH.Algebra.Super.OrthonormalSpan
public import SymPlGH.Algebra.Super.Basic

/-!
# Frames for the classification of graded-simple subalgebras

Tools for building the unitary of the classification of graded-simple subalgebras with entries in a good field `F`:
* an orthonormal basis, for the trace form, of the span of finitely many matrices
  (`exists_orthonormal_matrices`);
* the trace of a nonzero orthogonal projection is a positive real (`exists_trace_pos`), and the
  rescaling of a trace-orthonormal family `B_i` with `B_iᴴ B_j ∈ ℂ f` to `g_iᴴ g_j = δ_{ij} f`
  (`exists_frame_of_traceOrthonormal`);
* an isometry onto the range of an orthogonal projection (`exists_isometryK`);
* the projections `evenProj`, `oddProj` onto the even and odd basis vectors;
* linearity of `evenPart`, `oddPart`, and their products with an even matrix.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators ComplexConjugate

variable {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}

/-! ### Even and odd parts -/

/-- Taking the even part is additive. -/
theorem evenPart_add (x y : Matrix n n ℂ) :
    evenPart par (x + y) = evenPart par x + evenPart par y := by
  ext a b; simp only [evenPart_apply, Matrix.add_apply]; split_ifs <;> simp

/-- Taking the even part commutes with scalar multiplication. -/
theorem evenPart_smul (c : ℂ) (x : Matrix n n ℂ) : evenPart par (c • x) = c • evenPart par x := by
  ext a b; simp only [evenPart_apply, Matrix.smul_apply]; split_ifs <;> simp

/-- Taking the odd part is additive. -/
theorem oddPart_add (x y : Matrix n n ℂ) :
    oddPart par (x + y) = oddPart par x + oddPart par y := by
  ext a b; simp only [oddPart_apply, Matrix.add_apply]; split_ifs <;> simp

/-- Taking the odd part commutes with scalar multiplication. -/
theorem oddPart_smul (c : ℂ) (x : Matrix n n ℂ) : oddPart par (c • x) = c • oddPart par x := by
  ext a b; simp only [oddPart_apply, Matrix.smul_apply]; split_ifs <;> simp

/-- The even part of the zero matrix is zero. -/
theorem evenPart_zero' : evenPart par (0 : Matrix n n ℂ) = 0 := by
  ext a b; simp [evenPart_apply]

/-- The odd part of the zero matrix is zero. -/
theorem oddPart_zero' : oddPart par (0 : Matrix n n ℂ) = 0 := by
  ext a b; simp [oddPart_apply]

/-- A matrix that is both even and odd is zero. -/
theorem IsHom.eq_zero_of_isHom_one {x : Matrix n n ℂ} (h0 : IsHom par 0 x) (h1 : IsHom par 1 x) :
    x = 0 := by
  ext a b
  by_contra h
  have := (h0 a b h).symm.trans (h1 a b h)
  exact absurd this (by decide)

/-- Right multiplication by an even matrix commutes with taking the even part. -/
theorem evenPart_mul_even {f : Matrix n n ℂ} (hf : IsHom par 0 f) (x : Matrix n n ℂ) :
    evenPart par (x * f) = evenPart par x * f := by
  conv_lhs => rw [← evenPart_add_oddPart (par := par) x, Matrix.add_mul, evenPart_add]
  have h0 : IsHom par 0 (evenPart par x * f) := by simpa using (isHom_evenPart x).mul hf
  have h1 : IsHom par 1 (oddPart par x * f) := by simpa using (isHom_oddPart x).mul hf
  rw [h0.evenPart_eq, h1.evenPart_eq]
  simp

/-- Right multiplication by an even matrix commutes with taking the odd part. -/
theorem oddPart_mul_even {f : Matrix n n ℂ} (hf : IsHom par 0 f) (x : Matrix n n ℂ) :
    oddPart par (x * f) = oddPart par x * f := by
  conv_lhs => rw [← evenPart_add_oddPart (par := par) x, Matrix.add_mul, oddPart_add]
  have h0 : IsHom par 0 (evenPart par x * f) := by simpa using (isHom_evenPart x).mul hf
  have h1 : IsHom par 1 (oddPart par x * f) := by simpa using (isHom_oddPart x).mul hf
  rw [h0.oddPart_eq, h1.oddPart_eq]
  simp

/-- The even part of a matrix with entries in a good field has entries in that field. -/
theorem KMat.evenPart {F : GoodField} {x : Matrix n n ℂ} (hx : KMat F x) :
    KMat F (evenPart par x) := by
  intro a b; rw [evenPart_apply]; split_ifs
  · exact hx a b
  · exact F.K.zero_mem

/-- The odd part of a matrix with entries in a good field has entries in that field. -/
theorem KMat.oddPart {F : GoodField} {x : Matrix n n ℂ} (hx : KMat F x) :
    KMat F (oddPart par x) := by
  intro a b; rw [oddPart_apply]; split_ifs
  · exact F.K.zero_mem
  · exact hx a b

/-! ### The projections onto the even and odd basis vectors -/

/-- The projection onto the even basis vectors. -/
def evenProj (par : n → ZMod 2) : Matrix n n ℂ := diagonal fun a : n => if par a = 0 then 1 else 0

/-- The projection onto the odd basis vectors. -/
def oddProj (par : n → ZMod 2) : Matrix n n ℂ := 1 - evenProj par

/-- The even and odd grading projections sum to the identity. -/
theorem evenProj_add_oddProj : evenProj par + oddProj par = 1 := by
  rw [oddProj]; abel

/-- The even grading projection is idempotent. -/
theorem evenProj_mul_self : evenProj par * evenProj par = evenProj par := by
  rw [evenProj, diagonal_mul_diagonal]; congr 1; funext a; split_ifs <;> simp

/-- The even grading projection is Hermitian. -/
theorem evenProj_herm : (evenProj par)ᴴ = evenProj par := by
  rw [evenProj, diagonal_conjTranspose]; congr 1; funext a; simp only [Pi.star_apply]
  split_ifs <;> simp

/-- The even grading projection has entries in the good field. -/
theorem KMat.evenProj (F : GoodField) : KMat F (evenProj par) := by
  intro a b
  rw [SymPlGH.Algebra.Super.evenProj, diagonal_apply]
  split_ifs
  · exact F.K.one_mem
  · exact F.K.zero_mem
  · exact F.K.zero_mem

/-- Multiplying by the even projection keeps the rows of even index and zeroes the others. -/
theorem evenProj_mul_apply {m : Type} (X : Matrix n m ℂ) (a : n) (μ : m) :
    (evenProj par * X) a μ = if par a = 0 then X a μ else 0 := by
  rw [evenProj, diagonal_mul]; split_ifs <;> simp

/-- Multiplying by the odd projection keeps the rows of odd index and zeroes the others. -/
theorem oddProj_mul_apply {m : Type} (X : Matrix n m ℂ) (a : n) (μ : m) :
    (oddProj par * X) a μ = if par a = 0 then 0 else X a μ := by
  rw [oddProj, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, evenProj_mul_apply]
  split_ifs <;> simp

/-- A matrix fixed by the even projection has nonzero entries only in even rows. -/
theorem par_eq_zero_of_evenProj {m : Type} {X : Matrix n m ℂ} (hX : evenProj par * X = X)
    (a : n) (μ : m) (h : X a μ ≠ 0) : par a = 0 := by
  rw [← hX, evenProj_mul_apply] at h
  by_contra h'; exact h (ite_eq_right h')

/-- A matrix fixed by the odd projection has nonzero entries only in odd rows. -/
theorem par_eq_one_of_oddProj {m : Type} {X : Matrix n m ℂ} (hX : oddProj par * X = X)
    (a : n) (μ : m) (h : X a μ ≠ 0) : par a = 1 := by
  rw [← hX, oddProj_mul_apply] at h
  rcases zmod2_cases (par a) with e | e
  · exact absurd (ite_eq_left e) h
  · exact e

/-- The even grading projection commutes with every even matrix. -/
theorem evenProj_comm_of_even {x : Matrix n n ℂ} (hx : IsHom par 0 x) :
    evenProj par * x = x * evenProj par := by
  ext a b
  rw [evenProj_mul_apply, evenProj, mul_diagonal]
  by_cases h : x a b = 0
  · simp [h]
  have e := hx a b h
  have e' : par a = par b := by
    rcases zmod2_cases (par a) with ha | ha <;> rcases zmod2_cases (par b) with hb | hb <;>
      rw [ha, hb] at e ⊢ <;> exact absurd e (by decide)
  rw [e']; split_ifs <;> simp

/-- For an odd matrix, the even projection on the left equals the odd projection on the right. -/
theorem evenProj_mul_of_odd {x : Matrix n n ℂ} (hx : IsHom par 1 x) :
    evenProj par * x = x * oddProj par := by
  ext a b
  rw [evenProj_mul_apply, oddProj, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, evenProj,
    mul_diagonal]
  by_cases h : x a b = 0
  · simp [h]
  have e := hx a b h
  rcases zmod2_cases (par a) with ha | ha <;> rcases zmod2_cases (par b) with hb | hb <;>
    rw [ha, hb] at e <;> simp [ha, hb] <;> exact absurd e (by decide)

/-- The odd grading projection commutes with every even matrix. -/
theorem oddProj_comm_of_even {x : Matrix n n ℂ} (hx : IsHom par 0 x) :
    oddProj par * x = x * oddProj par := by
  rw [oddProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    evenProj_comm_of_even hx]

/-! ### Positivity -/

/-- The diagonal entries of `xᴴ * x` are the sums of the squared absolute values of the columns. -/
theorem conjTranspose_mul_self_diag {m : Type} [Fintype m] (x : Matrix m n ℂ) (a : n) :
    (xᴴ * x) a a = ((∑ b, Complex.normSq (x b a) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]; push_cast
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [conjTranspose_apply, Complex.normSq_eq_conj_mul_self, Complex.star_def]

/-- The trace of a nonzero orthogonal projection is a positive real. -/
theorem exists_trace_pos {f : Matrix n n ℂ} (hff : f * f = f) (hfh : fᴴ = f) (hf0 : f ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ f.trace = r := by
  refine ⟨∑ a, ∑ b, Complex.normSq (f b a), ?_, ?_⟩
  · obtain ⟨b, a, hba⟩ : ∃ b a, f b a ≠ 0 := by
      by_contra h
      exact hf0 (Matrix.ext fun b a => by by_contra hba; exact h ⟨b, a, hba⟩)
    refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _)
      ⟨a, Finset.mem_univ _, Finset.sum_pos' (fun b _ => Complex.normSq_nonneg _)
        ⟨b, Finset.mem_univ _, Complex.normSq_pos.2 hba⟩⟩
  · conv_lhs => rw [← hff]; rw [show f * f = fᴴ * f by rw [hfh]]
    rw [trace]; push_cast
    exact Finset.sum_congr rfl fun a _ => by rw [diag_apply, conjTranspose_mul_self_diag]; push_cast; rfl

/-- **Rescaling a trace-orthonormal family.** If `tr(B_iᴴ B_j) = δ_{ij}` and every `B_iᴴ B_j`
is a multiple of the nonzero projection `f`, then `g_i = √(tr f) B_i` has `g_iᴴ g_j = δ_{ij} f`. -/
theorem exists_frame_of_traceOrthonormal (F : GoodField) {f : Matrix n n ℂ} (hff : f * f = f)
    (hfh : fᴴ = f) (hf0 : f ≠ 0) (hfK : KMat F f) {k : ℕ} (B : Fin k → Matrix n n ℂ)
    (horth : ∀ i j, ((B i)ᴴ * B j).trace = if i = j then 1 else 0)
    (hmul : ∀ i j, ∃ c : ℂ, (B i)ᴴ * B j = c • f) :
    ∃ t : ℂ, t ≠ 0 ∧ t ∈ F.K ∧
      ∀ i j, (t • B i)ᴴ * (t • B j) = if i = j then f else 0 := by
  obtain ⟨r, hr, htr⟩ := exists_trace_pos hff hfh hf0
  have rK : (r : ℂ) ∈ F.K := by
    rw [← htr, trace]; exact KMat.sum_mem _ _ fun a _ => hfK a a
  refine ⟨((Real.sqrt r : ℝ) : ℂ), ?_, F.sqrt_mem r hr.le rK, fun i j => ?_⟩
  · exact_mod_cast (Real.sqrt_pos.2 hr).ne'
  obtain ⟨c, hc⟩ := hmul i j
  have hcr : c * r = if i = j then 1 else 0 := by
    rw [← horth i j, hc, trace_smul, htr, smul_eq_mul]
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hc, smul_smul, smul_smul]
  have : star ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) * c = c * r := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hr.le, mul_comm]
  rw [this, hcr]
  split_ifs <;> simp

/-! ### Orthonormal matrices and isometries -/

/-- Matrices as vectors indexed by pairs. -/
def vecEquiv : Matrix n n ℂ ≃ₗ[ℂ] (n × n → ℂ) where
  toFun M p := M p.1 p.2
  invFun v := Matrix.of fun a b => v (a, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **A trace-orthonormal basis of a span, with entries in the good field.** -/
theorem exists_orthonormal_matrices (F : GoodField) (H : Set (Matrix n n ℂ)) (hfin : H.Finite)
    (hK : ∀ x ∈ H, KMat F x) :
    ∃ (k : ℕ) (B : Fin k → Matrix n n ℂ),
      (∀ i j, ((B i)ᴴ * B j).trace = if i = j then 1 else 0) ∧
      Submodule.span ℂ (Set.range B) = Submodule.span ℂ H ∧ ∀ i, KMat F (B i) := by
  obtain ⟨k, b, borth, bspan, bK⟩ := exists_orthonormal_span F ((vecEquiv (n := n)) '' H)
    (hfin.image _) (by rintro _ ⟨x, hx, rfl⟩ p; exact hK x hx p.1 p.2)
  refine ⟨k, fun i => vecEquiv.symm (b i), fun i j => ?_, ?_, fun i a c => bK i (a, c)⟩
  · rw [← borth i j, trace, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    rfl
  · have e : Set.range (fun i => vecEquiv.symm (b i)) = vecEquiv.symm '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [e, Submodule.span_image_linearEquiv, bspan, Submodule.span_image_linearEquiv,
      ← Submodule.map_comp]
    convert Submodule.map_id (Submodule.span ℂ H)
    exact LinearMap.ext fun x => by simp

/-- **An isometry onto the range of an orthogonal projection, with entries in the good field.** -/
theorem exists_isometryK (F : GoodField) {P : Matrix n n ℂ} (hPP : P * P = P) (hPh : Pᴴ = P)
    (hPK : KMat F P) :
    ∃ (m : ℕ) (V : Matrix n (Fin m) ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = P ∧ KMat F V := by
  let col : n → n → ℂ := fun a c => P c a
  obtain ⟨k, b, borth, bspan, bK⟩ := exists_orthonormal_span F (Set.range col)
    (Set.finite_range _) (by rintro _ ⟨a, rfl⟩ c; exact hPK c a)
  let V : Matrix n (Fin k) ℂ := Matrix.of fun c i => b i c
  have h_vv : Vᴴ * V = 1 := by
    ext i j
    rw [Matrix.one_apply, ← borth i j, Matrix.mul_apply, dotProduct]
    rfl
  -- `P` fixes the span of its columns
  have fixes : ∀ v ∈ Submodule.span ℂ (Set.range col), P *ᵥ v = v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      funext c
      have := congrFun (congrFun hPP c) a
      rw [Matrix.mul_apply] at this
      rw [mulVec, dotProduct]
      exact this
    | zero => exact mulVec_zero _
    | add x y _ _ hx hy => rw [mulVec_add, hx, hy]
    | smul c x _ hx => rw [mulVec_smul, hx]
  have PV : P * V = V := by
    ext c i
    have := congrFun (fixes (b i) (bspan ▸ Submodule.subset_span ⟨i, rfl⟩)) c
    rw [mulVec, dotProduct] at this
    rw [Matrix.mul_apply]
    exact this
  -- every column of `P` is a combination of the `b i`
  have hcoef : ∀ a, ∃ c : Fin k → ℂ, ∑ i, c i • b i = col a := by
    intro a
    have : col a ∈ Submodule.span ℂ (Set.range b) := bspan ▸ Submodule.subset_span ⟨a, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
  choose C hC using hcoef
  have PVC : P = V * Matrix.of fun i a => C a i := by
    ext c a
    have := congrFun (hC a) c
    rw [Finset.sum_apply] at this
    rw [Matrix.mul_apply]
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [show P c a = col a c from rfl, ← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have VVP : V * Vᴴ * P = P := by
    conv_lhs => rw [PVC]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, h_vv, Matrix.one_mul, ← PVC]
  refine ⟨k, V, h_vv, ?_, fun c i => bK i c⟩
  have := congrArg conjTranspose VVP
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hPh, ← Matrix.mul_assoc,
    PV] at this
  exact this

end SymPlGH.Algebra.Super
