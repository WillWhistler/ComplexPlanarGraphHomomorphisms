module

public import SymPlGH.Core.AffineRealExponentialPowers
public import SymPlGH.Core.TiedLogarithmSquareClosure
public import SymPlGH.Core.PointwiseSubspaceTies
public import PlanarHom.Boolean
public import PlanarHom.BooleanTensorSpectral

/-!
# The tied positive Ising parameters of a grid closure

Hadamard products and the real exponential-power law make
the logarithmic parameters a vector space. The normalized series
square acts by minus log cosh. The resulting pointwise algebra has
one independent parameter for each tie class.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube W tensor tensor_mul tensor_pow)
open SymPlGH
open scoped Classical BigOperators Matrix

variable {d : ℕ}

/-- The normalized positive Ising tensor in logarithmic coordinates. -/
def expIsingTable (β : Fin d → ℝ) (p : Cube d × Cube d) : ℂ :=
  (tensor (Real.exp ∘ β) p.1 p.2 : ℂ)

theorem expIsingTable_exp_sum (β : Fin d → ℝ) (p : Cube d × Cube d) :
    expIsingTable β p = (Real.exp (∑ j, if p.1 j = p.2 j then 0 else β j) : ℂ) := by
  unfold expIsingTable tensor
  rw [Real.exp_sum]
  apply congrArg Complex.ofReal
  apply Finset.prod_congr rfl
  intro j _
  by_cases equal : p.1 j = p.2 j <;> simp [W,equal]

theorem expIsingTable_nat_smul (β : Fin d → ℝ) (n : ℕ) :
    expIsingTable ((n : ℝ) • β) = expIsingTable β ^ n := by
  funext p
  have parameters : Real.exp ∘ ((n : ℝ) • β) = fun j => (Real.exp (β j)) ^ n := by
    funext j
    exact Real.exp_natCast_mul n (β j)
  simp only [expIsingTable,parameters,tensor_pow,Complex.ofReal_pow,Pi.pow_apply]
  rfl

/-- Every scalar multiple in parameter space is witnessed by real
entrywise powers in the affine closure of the original table. -/
def expIsingParameterSpace
    (S : Set (Cube d × Cube d → ℂ))
    (ones : (1 : Cube d × Cube d → ℂ) ∈ polynomialClosure S)
    (parallel : ∀ A ∈ polynomialClosure S, ∀ B ∈ polynomialClosure S, A * B ∈ polynomialClosure S) :
    Submodule ℝ (Fin d → ℝ) where
  carrier := {β | expIsingTable β ∈ polynomialClosure S}
  zero_mem' := by
    change expIsingTable (0 : Fin d → ℝ) ∈ polynomialClosure S
    convert ones using 1
    funext p
    have parameters : Real.exp ∘ (0 : Fin d → ℝ) = fun _ => 1 := by
      funext j
      exact Real.exp_zero
    change (tensor (Real.exp ∘ (0 : Fin d → ℝ)) p.1 p.2 : ℂ) = 1
    rw [parameters,PlanarHom.Boolean.tensor_one,Complex.ofReal_one]
  add_mem' {β γ} hβ hγ := by
    change expIsingTable (β + γ) ∈ polynomialClosure S
    have result := parallel _ hβ _ hγ
    convert result using 1
    funext p
    have parameters : Real.exp ∘ (β + γ) = fun j => Real.exp (β j) * Real.exp (γ j) := by
      funext j
      exact Real.exp_add (β j) (γ j)
    simp only [expIsingTable,parameters,tensor_mul,Complex.ofReal_mul,Pi.mul_apply]
    rfl
  smul_mem' t β hβ := by
    change expIsingTable β ∈ polynomialClosure S at hβ
    change expIsingTable (t • β) ∈ polynomialClosure S
    have powers (n : ℕ) : expIsingTable β ^ n ∈ polynomialClosure S := by
      induction n with
      | zero => simpa using ones
      | succ n ih => rw [pow_succ]; exact parallel _ ih _ hβ
    let logEntry (p : Cube d × Cube d) := ∑ j, if p.1 j = p.2 j then 0 else β j
    have read (s : ℝ) :
        expIsingTable (s • β) = fun p => (Real.exp (s * logEntry p) : ℂ) := by
      funext p
      rw [expIsingTable_exp_sum]
      simp only [logEntry,Finset.mul_sum]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    rw [read]
    apply exp_real_mul_mem_polynomialClosure_of_nat S logEntry
    intro n
    rw [← read,expIsingTable_nat_smul]
    exact powers n

/-- A series contraction over the declared grid colours. -/
def gridTableSeries {I : Type*} [Fintype I] (A B : I × I → ℂ) (p : I × I) : ℂ :=
  ∑ z : I, A (p.1,z) * B (z,p.2)

private theorem exp_neg_logCosh (x : ℝ) :
    Real.exp (-Real.log (Real.cosh x)) = 2 * Real.exp x / (1 + Real.exp x ^ 2) := by
  rw [Real.exp_neg,Real.exp_log (Real.cosh_pos x),Real.cosh_eq,Real.exp_neg]
  have nz : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  field_simp
  ring

private theorem isingExp_square_entry (x : ℝ) (i j : Bool) :
    ∑ z, (W (Real.exp x) i z : ℂ) * (W (Real.exp x) z j : ℂ) =
      ((1 + Real.exp x ^ 2 : ℝ) : ℂ) * (W (Real.exp (-Real.log (Real.cosh x))) i j : ℂ) := by
  simp only [← Complex.ofReal_mul,← Complex.ofReal_sum]
  apply congrArg Complex.ofReal
  rw [exp_neg_logCosh]
  have live : 1 + Real.exp x ^ 2 ≠ 0 := by positivity
  cases i <;> cases j <;> simp [W,pow_two] <;> field_simp <;> ring

/-- The series square of an exponential Ising table is a scalar times another exponential Ising
    table. -/
theorem gridTableSeries_expIsingTable_square (β : Fin d → ℝ) :
    gridTableSeries (expIsingTable β) (expIsingTable β) =
      fun p => (∏ j, ((1 + Real.exp (β j) ^ 2 : ℝ) : ℂ)) *
        expIsingTable (fun j => -Real.log (Real.cosh (β j))) p := by
  let A (j : Fin d) : Matrix Bool Bool ℂ := fun i k => (W (Real.exp (β j)) i k : ℂ)
  let B (j : Fin d) : Matrix Bool Bool ℂ := fun i k => (W (Real.exp (-Real.log (Real.cosh (β j)))) i k : ℂ)
  let scale (j : Fin d) : ℂ := ((1 + Real.exp (β j) ^ 2 : ℝ) : ℂ)
  have square (j : Fin d) : A j * A j = scale j • B j := by
    ext i k
    exact isingExp_square_entry (β j) i k
  have readA (s t : Cube d) :
      PlanarHom.BooleanTensorSpectral.tensor A s t = expIsingTable β (s,t) := by
    simp [PlanarHom.BooleanTensorSpectral.tensor,A,expIsingTable,tensor,Complex.ofReal_prod]
  have readB (s t : Cube d) :
      PlanarHom.BooleanTensorSpectral.tensor B s t =
        expIsingTable (fun j => -Real.log (Real.cosh (β j))) (s,t) := by
    simp [PlanarHom.BooleanTensorSpectral.tensor,B,expIsingTable,tensor,Complex.ofReal_prod]
  have product : PlanarHom.BooleanTensorSpectral.tensor A * PlanarHom.BooleanTensorSpectral.tensor A =
      (∏ j, scale j) • PlanarHom.BooleanTensorSpectral.tensor B := by
    rw [PlanarHom.BooleanTensorSpectral.tensor_mul,show (fun j => A j * A j) = (fun j => scale j • B j)
      from funext square,PlanarHom.BooleanTensorSpectral.tensor_scalar]
  funext p
  have equality := congrArg (fun M : Matrix (Cube d) (Cube d) ℂ => M p.1 p.2) product
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul] at equality
  simpa only [readA,readB,gridTableSeries,scale] using equality

/-- A complex affine valuation closure with parallel product, series,
and scalars has tied positive Ising parameters. A strict tensor in the
closure supplies the common nowhere-zero logarithmic parameter. -/
theorem exists_ties_for_expIsingClosure_core
    (S : Set (Cube d × Cube d → ℂ))
    (ones : (1 : Cube d × Cube d → ℂ) ∈ polynomialClosure S)
    (parallel : ∀ A ∈ polynomialClosure S, ∀ B ∈ polynomialClosure S, A * B ∈ polynomialClosure S)
    (series : ∀ A ∈ polynomialClosure S, ∀ B ∈ polynomialClosure S,
      gridTableSeries A B ∈ polynomialClosure S)
    (scales : ∀ A ∈ polynomialClosure S, ∀ c : ℂ, c ≠ 0 →
      (fun p => c * A p) ∈ polynomialClosure S)
    (u : Fin d → ℝ) (uMem : expIsingTable u ∈ polynomialClosure S) (nonzero : ∀ j, u j ≠ 0) :
    ∃ (groups : ℕ) (group : Fin d → Fin groups),
      ∀ β, expIsingTable β ∈ polynomialClosure S ↔ ∀ i j, group i = group j → β i = β j := by
  let V := expIsingParameterSpace S ones parallel
  have logCosh (f : Fin d → ℝ) (hf : f ∈ V) : (fun j => Real.log (Real.cosh (f j))) ∈ V := by
    let scale : ℂ := ∏ j, ((1 + Real.exp (f j) ^ 2 : ℝ) : ℂ)
    have live : scale ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ =>
      Complex.ofReal_ne_zero.mpr (by positivity))
    have fRead : expIsingTable f ∈ polynomialClosure S := hf
    have squared := series _ fRead _ fRead
    rw [gridTableSeries_expIsingTable_square] at squared
    have normalized := scales _ squared scale⁻¹ (inv_ne_zero live)
    have negated : (fun j => -Real.log (Real.cosh (f j))) ∈ V := by
      change expIsingTable (fun j => -Real.log (Real.cosh (f j))) ∈ polynomialClosure S
      simpa only [← mul_assoc,show (∏ j, ((1 + Real.exp (f j) ^ 2 : ℝ) : ℂ)) = scale from rfl,
        inv_mul_cancel₀ live,one_mul] using normalized
    have same : -(fun j => -Real.log (Real.cosh (f j))) = (fun j => Real.log (Real.cosh (f j))) := by
      funext j
      simp only [Pi.neg_apply,neg_neg]
    exact same ▸ V.neg_mem negated
  have mul (f : Fin d → ℝ) (hf : f ∈ V) (g : Fin d → ℝ) (hg : g ∈ V) : f * g ∈ V :=
    pointwiseProduct_mem_of_logCosh V logCosh f g hf hg
  let T := pointwiseTieSetoid V
  let _ : Fintype (Quotient T) := Fintype.ofFinite _
  let group := Fintype.equivFin (Quotient T) ∘ Quotient.mk T
  refine ⟨Fintype.card (Quotient T), group, fun β => ?_⟩
  change β ∈ V ↔ _
  rw [mem_iff_constantOnTies_of_pointwiseMul V mul u uMem nonzero]
  exact ⟨fun h i j eq => h i j (Quotient.exact ((Fintype.equivFin (Quotient T)).injective eq)),
    fun h i j eq => h i j (congrArg (Fintype.equivFin (Quotient T)) (Quotient.sound eq))⟩

end SymPlGH.TwoSorted
