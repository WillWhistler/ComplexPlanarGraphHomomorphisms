module

public import SymPlGH.Paper.Section14StepsRuns

@[expose] public section

attribute [local simp] Function.swap

/-!
# Running from one exponent to another: strings, subspaces, duals (Section 14.4, after Lemma 14.14)

Three properties of the relation (14.yb) (`RunsFrom`), cited by their names in the paper:

* `runsFrom_string` (**Strings**): if `X` runs from `a` to `b` and `X'` from `b` to `e`, the string `X X'`,
  whose passages have the entries `∑_{x''} L_{x''x} ⊗ L'_{zx''}` (`stringPass`), runs from `a` to `e`.
* `runsFrom_compress` (**Subspaces**): if a projection `V V^*` (an isometry `V`) commutes with all entries,
  its range with the compressed arrays runs from `a` to `b`; for a unitary `V` this carries the property to
  the conjugated arrays.
* `runsFrom_dual` (**Duals**): the dual, with the transposed arrays `L^∨_{zx} = (L_{xz})^T`, runs from `b`
  to `a`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsRuns

open Matrix
open scoped BigOperators Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X X' : Type} [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X']

/-- **The passage of a colour through a string `X X'`**: `∑_{x''} L_{x''x} ⊗ L'_{zx''}`. -/
def stringPass (L : ι → ι → Matrix X X ℂ) (L' : ι → ι → Matrix X' X' ℂ) (z x : ι) : Matrix (X × X') (X × X') ℂ :=
  ∑ x'', L x'' x ⊗ₖ L' z x''

theorem sum_kron' {κ : Type} [Fintype κ] (F : κ → Matrix X X ℂ) (B : Matrix X' X' ℂ) :
    (∑ k, F k) ⊗ₖ B = ∑ k, F k ⊗ₖ B := by
  ext i j; simp [Matrix.sum_apply, kronecker_apply, Finset.sum_mul]

theorem kron_sum' {κ : Type} [Fintype κ] (A : Matrix X X ℂ) (F : κ → Matrix X' X' ℂ) :
    A ⊗ₖ (∑ k, F k) = ∑ k, A ⊗ₖ F k := by
  ext i j; simp [Matrix.sum_apply, kronecker_apply, Finset.mul_sum]

/-- **Strings.** If `X` runs from `a` to `b` and `X'` from `b` to `e`, the string `X X'` runs from `a`
to `e`. -/
theorem runsFrom_string {C : Matrix ι ι ℂ} {a b e : ℤ} {L R : ι → ι → Matrix X X ℂ}
    {L' R' : ι → ι → Matrix X' X' ℂ} (h : RunsFrom C L R a b) (h' : RunsFrom C L' R' b e) :
    RunsFrom C (stringPass L L') (stringPass R R') a e := by
  intro z yh y x
  -- the left side, with the relation of `X`
  have lhs : ∑ x', ∑ y', coef C a x' y' y x • (stringPass L L' z x' * stringPass R R' yh y') =
      ∑ x'', ∑ y'', (∑ x', ∑ y', coef C a x' y' y x • (L x'' x' * R y'' y')) ⊗ₖ (L' z x'' * R' yh y'') := by
    simp only [stringPass, Finset.sum_mul_sum, ← mul_kronecker_mul, Finset.smul_sum, sum_kron',
      smul_kronecker]
    rw [sum4_swap (fun x' y' x'' y'' => coef C a x' y' y x • ((L x'' x' * R y'' y') ⊗ₖ (L' z x'' * R' yh y'')))]
  have step1 : ∀ x'' y'', (∑ x', ∑ y', coef C a x' y' y x • (L x'' x' * R y'' y')) ⊗ₖ (L' z x'' * R' yh y'') =
      ∑ z', ∑ yh', coef C b x'' y'' yh' z' • ((R yh' y * L z' x) ⊗ₖ (L' z x'' * R' yh y'')) := by
    intro x'' y''
    rw [h x'' y'' y x]
    simp only [sum_kron', smul_kronecker]
  -- the right side, with the relation of `X'`
  have rhs : ∑ z'', ∑ yh'', coef C e z yh yh'' z'' • (stringPass R R' yh'' y * stringPass L L' z'' x) =
      ∑ z', ∑ yh', (R yh' y * L z' x) ⊗ₖ (∑ z'', ∑ yh'', coef C e z yh yh'' z'' • (R' yh'' yh' * L' z'' z')) := by
    simp only [stringPass, Finset.sum_mul_sum, ← mul_kronecker_mul, Finset.smul_sum, kron_sum',
      kronecker_smul]
    rw [sum4_swap (fun z'' yh'' yh' z' => coef C e z yh yh'' z'' • ((R yh' y * L z' x) ⊗ₖ (R' yh'' yh' * L' z'' z'))),
      Finset.sum_comm]
  have step2 : ∀ z' yh', (R yh' y * L z' x) ⊗ₖ (∑ z'', ∑ yh'', coef C e z yh yh'' z'' • (R' yh'' yh' * L' z'' z')) =
      ∑ x'', ∑ y'', coef C b x'' y'' yh' z' • ((R yh' y * L z' x) ⊗ₖ (L' z x'' * R' yh y'')) := by
    intro z' yh'
    rw [← h' z yh yh' z']
    simp only [kron_sum', kronecker_smul]
  rw [lhs, rhs]
  simp_rw [step1, step2]
  rw [sum4_swap (fun x'' y'' z' yh' => coef C b x'' y'' yh' z' • ((R yh' y * L z' x) ⊗ₖ (L' z x'' * R' yh y'')))]

/-- **Subspaces.** If the projection `V V^*` of an isometry `V` commutes with all entries of the two arrays,
the compressed arrays `V^* L V`, `V^* R V` run from `a` to `b` when `L`, `R` do. -/
theorem runsFrom_compress {Y : Type} [Fintype Y] [DecidableEq Y] {C : Matrix ι ι ℂ} {a b : ℤ}
    {L R : ι → ι → Matrix X X ℂ} (h : RunsFrom C L R a b) (V : Matrix X Y ℂ) (iso : Vᴴ * V = 1)
    (cL : ∀ i j, V * Vᴴ * L i j = L i j * (V * Vᴴ)) (cR : ∀ i j, V * Vᴴ * R i j = R i j * (V * Vᴴ)) :
    RunsFrom C (fun i j => Vᴴ * L i j * V) (fun i j => Vᴴ * R i j * V) a b := by
  have prod : ∀ (A B : Matrix X X ℂ), V * Vᴴ * A = A * (V * Vᴴ) →
      (Vᴴ * A * V) * (Vᴴ * B * V) = Vᴴ * (A * B) * V := by
    intro A B hA
    calc (Vᴴ * A * V) * (Vᴴ * B * V) = Vᴴ * (A * (V * Vᴴ)) * B * V := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * (V * Vᴴ * A) * B * V := by rw [hA]
      _ = (Vᴴ * V) * Vᴴ * (A * B) * V := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [iso, Matrix.one_mul]
  intro z yh y x
  simp only [prod _ _ (cL _ _), prod _ _ (cR _ _)]
  have e := congrArg (fun M => Vᴴ * M * V) (h z yh y x)
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul] at e
  exact e

/-- **Duals.** If `X` runs from `a` to `b`, its dual, with the transposed arrays
`L^∨_{zx} = (L_{xz})^T`, `R^∨_{ŷy} = (R_{yŷ})^T`, runs from `b` to `a`. -/
theorem runsFrom_dual {C : Matrix ι ι ℂ} {a b : ℤ} {L R : ι → ι → Matrix X X ℂ} (h : RunsFrom C L R a b) :
    RunsFrom C (fun z x => (L x z)ᵀ) (fun yh y => (R y yh)ᵀ) b a := by
  intro z yh y x
  have e := congrArg Matrix.transpose (h x y yh z)
  simp only [transpose_sum, transpose_smul, transpose_mul] at e
  calc ∑ x', ∑ y', coef C b x' y' y x • ((L x' z)ᵀ * (R y' yh)ᵀ)
      = ∑ x', ∑ y', coef C b x y y' x' • ((L x' z)ᵀ * (R y' yh)ᵀ) :=
        Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => by rw [coef_symm C b x' y' y x]
    _ = ∑ x', ∑ y', coef C a x' y' yh z • ((R y y')ᵀ * (L x x')ᵀ) := e.symm
    _ = _ := Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => by rw [coef_symm C a x' y' yh z]

end SymPlGH.Paper.StepsRuns
