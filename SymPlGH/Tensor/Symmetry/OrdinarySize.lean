module

public import SymPlGH.Tensor.Symmetry.PermMatrices
public import SymPlGH.Tensor.Symmetry.GramRank
public import SymPlGH.Tensor.Symmetry.PermCount

/-!
# Size in a concrete realization

Theorem 13.32 and Section 44, the size in a concrete realization: if the states on every word `U`
span at most `p ^ wlen U` dimensions, then `n ≤ p`.

The permutation matrices `G_σ` of the `m` letters of `D^m` (`powPerm`) are generated matrices
(`powPerm_mem`), so their span has dimension at most that of the generated maps `D^m → D^m`,
which embed into the maps of the category (the matching functor is faithful) and, bent by the cups,
into the states on `D^m D̄^m`: at most `p^{2m}` (`rank_permColumns_le`). The Gram matrix of the
`G_σ` has trace `m! n^m` and the trace of its square is the number of triples `(σ, τ, g)` with
`g` a colouring of `m` points by `n²` colours fixed by `σ⁻¹ τ`, at most `(m!)² (m+1)^{n²}`
(`sum_sq_card_eq_le`). With `(Tr G)² ≤ rank · Tr(G²)` (`sq_trace_gram_le`) this gives
`n^{2m} ≤ p^{2m} (m+1)^{n²}` for all `m`, hence `n ≤ p` (`cupDim_le`). The ordinary fibre on words
then exists (`ordinaryFibreStatement`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix Equiv
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words
open scoped ComplexOrder

/-! ## The Gram matrix of the permutations of the letters -/

section Gram

variable (n : Unit → ℕ) (m : ℕ)

/-- The coordinates of the power. -/
abbrev PowIdx := Word.Index (matchAlphabet n).dim (liftW (powB m))

/-- The permutation matrices of the letters as the columns of one matrix. -/
def permColumns : Matrix (PowIdx n m × PowIdx n m) (Perm (Fin m)) ℂ :=
  Matrix.of fun p σ => ofEquiv (powPerm n σ) p.1 p.2

/-- A sum of products of indicators is the indicator of equality. -/
theorem ite_mul_ite_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    ∑ x : ι, (if x = a then (1 : ℂ) else 0) * (if x = b then 1 else 0) = if a = b then 1 else 0 := by
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  simp

/-- **The Gram entries count the colourings on which two permutations agree.** -/
theorem gram_apply (σ τ : Perm (Fin m)) :
    ((permColumns n m)ᴴ * permColumns n m) σ τ =
      ((Finset.univ.filter fun f : Fin m → Fin (n ()) => ∀ i, f (σ.symm i) = f (τ.symm i)).card : ℂ) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, permColumns, Matrix.of_apply, ofEquiv_apply]
  have hstar : ∀ (x y : PowIdx n m) (σ : Perm (Fin m)),
      star (if x = powPerm n σ y then (1 : ℂ) else 0) = if x = powPerm n σ y then 1 else 0 := by
    intro x y σ
    split_ifs <;> simp
  simp only [hstar]
  rw [Finset.sum_comm]
  simp only [ite_mul_ite_sum]
  rw [Finset.sum_boole]
  congr 1
  refine Finset.card_bij' (fun y _ => powIndex n m y) (fun f _ => (powIndex n m).symm f) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    intro i
    have := congrArg (powIndex n m) hy
    rw [powIndex_powPerm, powIndex_powPerm] at this
    exact congrFun this i
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    apply (powIndex n m).injective
    rw [powIndex_powPerm, powIndex_powPerm, Equiv.apply_symm_apply]
    exact funext hf
  · intro y _
    exact (powIndex n m).symm_apply_apply y
  · intro f _
    exact (powIndex n m).apply_symm_apply f

/-- The trace of the Gram matrix of the permutation columns is `m!` times `n ^ m`. -/
theorem trace_gram : (trace ((permColumns n m)ᴴ * permColumns n m)).re =
    (m.factorial : ℝ) * (n () : ℝ) ^ m := by
  rw [trace]
  have h : ∀ σ : Perm (Fin m),
      ((permColumns n m)ᴴ * permColumns n m).diag σ = ((n () ^ m : ℕ) : ℂ) := by
    intro σ
    rw [diag_apply, gram_apply]
    congr 1
    simp
  rw [Finset.sum_congr rfl fun σ _ => h σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, show ((m.factorial : ℂ) * ((n () ^ m : ℕ) : ℂ)) =
      ((m.factorial * n () ^ m : ℕ) : ℂ) by push_cast; ring, Complex.natCast_re]
  push_cast
  ring

/-- The real part of the trace of the squared Gram matrix of the permutation columns is at most `m!
    * (m! * (m + 1) ^ (n * n))`. -/
theorem trace_gram_sq_le : (trace ((permColumns n m)ᴴ * permColumns n m *
    ((permColumns n m)ᴴ * permColumns n m))).re ≤
      (m.factorial : ℝ) * ((m.factorial : ℝ) * ((m : ℝ) + 1) ^ (n () * n ())) := by
  rw [trace]
  simp only [diag_apply, Matrix.mul_apply (M := (permColumns n m)ᴴ * permColumns n m), gram_apply]
  have hsym : ∀ σ τ : Perm (Fin m),
      (Finset.univ.filter fun f : Fin m → Fin (n ()) => ∀ i, f (τ.symm i) = f (σ.symm i)).card =
      (Finset.univ.filter fun f : Fin m → Fin (n ()) => ∀ i, f (σ.symm i) = f (τ.symm i)).card := by
    intro σ τ
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h i => (h i).symm, fun h i => (h i).symm⟩
  simp only [hsym]
  have hle := sum_sq_card_eq_le (m := m) (K := Fin (n ()))
  rw [Fintype.card_fin] at hle
  have hle' : ((∑ σ : Perm (Fin m), ∑ τ : Perm (Fin m),
      (Finset.univ.filter fun f : Fin m → Fin (n ()) => ∀ i, f (σ.symm i) = f (τ.symm i)).card ^ 2 :
        ℕ) : ℝ) ≤ ((m.factorial * (m.factorial * (m + 1) ^ (n () * n ())) : ℕ) : ℝ) := by
    exact_mod_cast hle
  push_cast at hle'
  convert hle' using 1
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [← Nat.cast_mul, Complex.natCast_re, sq]
  push_cast
  ring

/-- The trace of the squared Gram matrix is nonnegative. -/
theorem trace_gram_sq_nonneg : 0 ≤ (trace ((permColumns n m)ᴴ * permColumns n m *
    ((permColumns n m)ᴴ * permColumns n m))).re := by
  have hG : ((permColumns n m)ᴴ * permColumns n m)ᴴ = (permColumns n m)ᴴ * permColumns n m :=
    (isHermitian_conjTranspose_mul_self _)
  have hps := posSemidef_self_mul_conjTranspose ((permColumns n m)ᴴ * permColumns n m)
  rw [hG] at hps
  exact (Complex.le_def.mp hps.trace_nonneg).1

/-- Flattening a square matrix to a vector on pairs of indices. -/
def matFlatten {ι : Type*} : Matrix ι ι ℂ →ₗ[ℂ] (ι × ι → ℂ) where
  toFun M p := M p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The permutation matrices span at most the generated maps.** -/
theorem rank_permColumns_le :
    (permColumns n m).rank ≤
      Module.finrank ℂ ((matchAlphabet n).homSpan (liftW (powB m)) (liftW (powB m))) := by
  rw [← finrank_span_range_col]
  have hle : Submodule.span ℂ (Set.range (permColumns n m).col) ≤
      ((matchAlphabet n).homSpan (liftW (powB m)) (liftW (powB m))).map matFlatten := by
    rw [Submodule.span_le]
    rintro _ ⟨σ, rfl⟩
    exact ⟨ofEquiv (powPerm n σ), powPerm_mem n m σ, rfl⟩
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

end Gram

/-! ## The bound in the category -/

section Category

universe u v

variable {T : Type u} [Category.{v} T] [MonoidalCategory T] [SymmetricCategory T]
  [Preadditive T] [Linear ℂ T] [MonoidalPreadditive T] [MonoidalLinear ℂ T]
  {d : MonoidalDagger T} {V : Bool → T} {r : 𝟙_ T ⟶ V false ⊗ V true}
  {s : 𝟙_ T ⟶ V true ⊗ V false}
  (cups : Decision.Spaces.Fibres.ConjugateCups T d V r s)
  (hex : s ≫ (β_ (V true) (V false)).hom = r)
  (unitary : ∀ X Y : T, d.adjoint (β_ X Y).hom = (β_ X Y).inv) (unit : ScalarSimple (𝟙_ T))
  (row : d.toComplexDagger.RowState (𝟙_ T))

include cups hex unitary unit row in
/-- **The generated maps on `D^m` embed into the states on `D^m D̄^m`.** -/
theorem finrank_homSpan_le (fin : ∀ X Y : T, FiniteDimensional ℂ (X ⟶ Y)) (m : ℕ) :
    Module.finrank ℂ ((matchAlphabet (cupDim cups hex unitary unit row)).homSpan
        (liftW (powB m)) (liftW (powB m))) ≤
      Module.finrank ℂ (𝟙_ T ⟶ real V (.tensor (powB m) (dualPowB m))) := by
  let F := matchFunctor (cupDim cups hex unitary unit row) (cupDuals cups hex unitary unit) d
    (cup_hyp cups hex unitary unit row)
  let X : Obj (matchAlphabet (cupDim cups hex unitary unit row)) := ⟨liftW (powB m)⟩
  have h1 : Module.finrank ℂ (X ⟶ X) ≤ Module.finrank ℂ (F.obj X ⟶ F.obj X) :=
    LinearMap.finrank_le_finrank_of_injective (f := F.mapLinearMap ℂ) F.map_injective
  have hbend : Function.Injective
      (bendLin (cupDuals cups hex unitary unit) d (X := liftW (powB m))
        (Z := wordObj (cupLetter cups) (liftW (powB m)))) := by
    intro a b hab
    apply sub_eq_zero.mp
    apply bend_injective (cupDuals cups hex unitary unit) d
    have := congrArg (fun t => t - bendLin (cupDuals cups hex unitary unit) d b) hab
    simp only [sub_self, ← map_sub] at this
    exact this
  have h2 := LinearMap.finrank_le_finrank_of_injective hbend
  have e : wordObj (cupLetter cups) (liftW (powB m)) ⊗
      wordObj (cupLetter cups) (dualW (liftW (powB m))) = real V (.tensor (powB m) (dualPowB m)) := by
    rw [dualW_liftW_powB]
    exact (real_eq cups (.tensor (powB m) (dualPowB m))).symm
  have h3 := congrArg (fun Z => Module.finrank ℂ (𝟙_ T ⟶ Z)) e
  exact h1.trans (h2.trans (le_of_eq h3))

include cups hex unitary unit row in
/-- **Size in a concrete realization**: the loop value is at most `p`. -/
theorem cupDim_le (fin : ∀ X Y : T, FiniteDimensional ℂ (X ⟶ Y)) (p : ℕ)
    (hsize : ∀ U : Word Bool, Module.finrank ℂ (𝟙_ T ⟶ real V U) ≤ p ^ Decision.Spaces.Fibres.wlen U) :
    cupDim cups hex unitary unit row () ≤ p := by
  set N := cupDim cups hex unitary unit row with hN
  refine le_of_pow_le_pow_mul (N ()) p (N () * N ()) fun m => ?_
  have hg := sq_trace_gram_le (permColumns N m)
  rw [trace_gram] at hg
  have hrank : ((permColumns N m).rank : ℝ) ≤ (p : ℝ) ^ (2 * m) := by
    have h := (rank_permColumns_le N m).trans
      ((finrank_homSpan_le cups hex unitary unit row fin m).trans (hsize _))
    have hw : Decision.Spaces.Fibres.wlen (Word.tensor (powB m) (dualPowB m)) = 2 * m := by
      change Decision.Spaces.Fibres.wlen (powB m) + Decision.Spaces.Fibres.wlen (dualPowB m) = 2 * m
      rw [wlen_powB, wlen_dualPowB]
      ring
    rw [hw] at h
    exact_mod_cast h
  have htr := trace_gram_sq_le N m
  have h0 := trace_gram_sq_nonneg N m
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have key : ((m.factorial : ℝ) * (N () : ℝ) ^ m) ^ 2 ≤
      (p : ℝ) ^ (2 * m) * ((m.factorial : ℝ) * ((m.factorial : ℝ) * ((m : ℝ) + 1) ^ (N () * N ()))) :=
    hg.trans (mul_le_mul hrank htr h0 (by positivity))
  have key' : (m.factorial : ℝ) ^ 2 * ((N () : ℝ) ^ (2 * m)) ≤
      (m.factorial : ℝ) ^ 2 * ((p : ℝ) ^ (2 * m) * ((m : ℝ) + 1) ^ (N () * N ())) := by
    have e1 : ((m.factorial : ℝ) * (N () : ℝ) ^ m) ^ 2 = (m.factorial : ℝ) ^ 2 * ((N () : ℝ) ^ (2 * m)) := by
      ring
    have e2 : (p : ℝ) ^ (2 * m) * ((m.factorial : ℝ) * ((m.factorial : ℝ) * ((m : ℝ) + 1) ^ (N () * N ()))) =
        (m.factorial : ℝ) ^ 2 * ((p : ℝ) ^ (2 * m) * ((m : ℝ) + 1) ^ (N () * N ())) := by
      ring
    rw [← e1, ← e2]
    exact key
  have key'' := le_of_mul_le_mul_left key' (by positivity)
  exact_mod_cast key''

end Category
universe u v

/-- **(for Lemma 43.8) on words**: a symmetric `ℂ`-linear monoidal dagger category with unitary
symmetry, finite-dimensional Hom spaces, faithful positive functionals and a scalar-simple unit,
with conjugate cups exchanged by the symmetry, has an ordinary fibre on words with `n ≤ p` as soon
as the states on each word `U` span at most `p ^ wlen U` dimensions. -/
theorem ordinaryFibreStatement : Decision.Spaces.Fibres.OrdinaryFibreStatement.{u, v} := by
  intro T _ _ _ _ _ _ _ d unitary fin rows unit V r s cups hex p hsize
  exact nonempty_ordinaryWordFibre cups hex unitary unit (rows _) rows fin p
    (cupDim_le cups hex unitary unit (rows _) fin p hsize)

end SymPlGH.Tensor.Symmetry
