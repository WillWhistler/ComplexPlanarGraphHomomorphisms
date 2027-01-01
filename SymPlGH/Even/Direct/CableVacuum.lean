module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# The cable of a letter carries the vacuum of a current to the vacuum

See Section 14. Let `h_(x z)` (output colour `x`, input colour `z`)
be the blocks of the passage of a strand of `q` colours through a letter of dimension `d`, a magic array
(self-adjoint, the blocks of one row orthogonal, every row and every column a resolution of the identity).
Its cable through `End(A)` (Section 14: `C_X(x ⊗ E_ij) = Σ_(z,w) E_(zw) ⊗ h_(wj) h_(zi) x`) at the input `e_b` is the
matrix `cableMatrix h b` from the entries `(a', b'')` of a matrix of `End(A)` to the triples `(u, v, j)`.

* `cableMatrix_rowSum`: the row sums of `C(e_b ⊗ X)` are those of `X` times `e_b`.
* `cableMatrix_isometry`: `C(e_b ⊗ ·)` is an isometry.
* `cable_vacuum`: if `C(e_b ⊗ ω_M)` lies in the span of the coordinates `Nc` of a current `N` (the range fact of
  Section 14), `Nc` orthonormal with constant row sums `rN`, the vacuum `ω_N` with the coordinates
  `wN = σ conj(rN)` of norm one, `σ` real, and `ω_M` of norm one with row sums `σ⁻¹`, then the coordinates of
  `C(e_b ⊗ ω_M)` on `Nc` are `[j = b] wN` (Section 14: `β(x ⊗ ω_M) = ω_N ⊗ x`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace CableVacuum

open scoped BigOperators ComplexConjugate Matrix

variable {q d : ℕ} (h : Fin q → Fin q → Matrix (Fin d) (Fin d) ℂ)

/-- The magic laws used: the blocks are self-adjoint, the blocks of one row are orthogonal projections, and the
rows and the columns resolve the identity. -/
structure Magic : Prop where
  selfAdjoint : ∀ x z, (h x z)ᴴ = h x z
  rowOrth : ∀ x z z', h x z * h x z' = if z = z' then h x z else 0
  rowSum : ∀ x, ∑ z, h x z = 1
  colSum : ∀ z, ∑ x, h x z = 1

/-- **The cable of the passage through `End(A)` at the input `e_b`** (Section 14): the coefficient of
`E_(u v) ⊗ e_j` in `C(e_b ⊗ E_(a' b''))`. -/
def cableMatrix (b : Fin d) : Matrix (Fin q × Fin q × Fin d) (Fin q × Fin q) ℂ :=
  fun r c => (h r.2.1 c.2 * h r.1 c.1) r.2.2 b

variable {h}

/-- The columns of `h` are orthonormal. -/
theorem col_orth_sum (mg : Magic h) (z z' : Fin q) : ∑ x, h x z * h x z' = if z = z' then 1 else 0 := by
  simp only [mg.rowOrth]
  by_cases e : z = z'
  · subst e; simp [mg.colSum]
  · simp [e]

/-- **The cable is an isometry** on `e_b ⊗ End(A)` (Section 14). -/
theorem cableMatrix_isometry (mg : Magic h) (b : Fin d) : (cableMatrix h b)ᴴ * cableMatrix h b = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  have hc : ∀ u v j, star ((h v b₁ * h u a₁) j b) = (h u a₁ * h v b₁) b j := by
    intro u v j
    rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul, mg.selfAdjoint, mg.selfAdjoint]
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, cableMatrix, Fintype.sum_prod_type]
  simp only [hc]
  have one : ∀ u, ∑ v, ∑ j, (h u a₁ * h v b₁) b j * (h v b₂ * h u a₂) j b =
      (h u a₁ * (if b₁ = b₂ then (1 : Matrix (Fin d) (Fin d) ℂ) else 0) * h u a₂) b b := by
    intro u
    rw [← col_orth_sum mg b₁ b₂, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Matrix.mul_apply]
    simp only [Matrix.mul_assoc]
  simp only [one]
  by_cases eb : b₁ = b₂
  · subst eb
    simp only [ite_true, Matrix.mul_one]
    rw [← Matrix.sum_apply, col_orth_sum mg a₁ a₂]
    by_cases ea : a₁ = a₂
    · subst ea; simp
    · simp [ea]
  · simp [eb]

/-- **The row sums of the cable** (proof of Section 14): if every row of `X` sums to `ρ`, every row of
`C(e_b ⊗ X)` sums to `ρ e_b`. -/
theorem cableMatrix_rowSum (mg : Magic h) (b : Fin d) (x : Fin q × Fin q → ℂ) (ρ : ℂ)
    (rows : ∀ a', ∑ b'', x (a', b'') = ρ) (u : Fin q) (j : Fin d) :
    ∑ v, (cableMatrix h b *ᵥ x) (u, v, j) = if j = b then ρ else 0 := by
  simp only [Matrix.mulVec, dotProduct, cableMatrix, Fintype.sum_prod_type]
  calc
    _ = ∑ a' : Fin q, ∑ b'' : Fin q, ((∑ v, h v b'') * h u a') j b * x (a', b'') := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b'' _ => ?_
      rw [Finset.sum_mul, Matrix.sum_apply, Finset.sum_mul]
    _ = ∑ a' : Fin q, (h u a') j b * ρ := by
      refine Finset.sum_congr rfl fun a' _ => ?_
      simp only [mg.colSum, Matrix.one_mul, ← rows a', Finset.mul_sum]
    _ = _ := by
      rw [← Finset.sum_mul, ← Matrix.sum_apply, mg.rowSum, Matrix.one_apply]
      split_ifs <;> simp

/-- **The cable carries the vacuum of a current to the vacuum** (Section 14). -/
theorem cable_vacuum (mg : Magic h) (b : Fin d) {m : ℕ} (Nc : Fin m → Fin q × Fin q → ℂ)
    (orth : ∀ n n', star (Nc n) ⬝ᵥ Nc n' = if n = n' then 1 else 0)
    (rN : Fin m → ℂ) (rowsN : ∀ n a', ∑ b'', Nc n (a', b'') = rN n)
    (σ : ℂ) (σReal : star σ = σ) (σLive : σ ≠ 0)
    (wN : Fin m → ℂ) (hw : ∀ n, wN n = σ * star (rN n)) (normN : ∑ n, star (wN n) * wN n = 1)
    (ω : Fin q × Fin q → ℂ) (normω : star ω ⬝ᵥ ω = 1) (rowsω : ∀ a', ∑ b'', ω (a', b'') = σ⁻¹)
    (range : ∀ u v j, (cableMatrix h b *ᵥ ω) (u, v, j) =
      ∑ n, Nc n (u, v) * ∑ p, star (Nc n p) * (cableMatrix h b *ᵥ ω) (p.1, p.2, j))
    (n : Fin m) (j : Fin d) :
    ∑ p, star (Nc n p) * (cableMatrix h b *ᵥ ω) (p.1, p.2, j) = if j = b then wN n else 0 := by
  obtain ⟨V, hV⟩ : ∃ V, V = cableMatrix h b *ᵥ ω := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin m → Fin d → ℂ, ∀ n j, x n j = ∑ p, star (Nc n p) * V (p.1, p.2, j) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin m → Fin d → ℂ, ∀ n j, t n j = if j = b then wN n else 0 := ⟨_, fun _ _ => rfl⟩
  rw [← hV, ← hx, ← ht]
  have range' : ∀ u v j, V (u, v, j) = ∑ n, Nc n (u, v) * x n j := by
    intro u v j
    simp only [hx, hV]
    exact range u v j
  -- the row sums: `Σ_n rN n x n j = σ⁻¹ [j = b]`
  have rowsX : ∀ j, ∑ n, rN n * x n j = if j = b then σ⁻¹ else 0 := by
    intro j
    obtain ⟨u⟩ : Nonempty (Fin q) := by
      by_contra hq
      have : (0 : ℂ) = 1 := by
        rw [← normω]
        simp only [dotProduct]
        exact (Finset.sum_eq_zero fun p _ => absurd ⟨p.1⟩ hq).symm
      exact zero_ne_one this
    rw [← cableMatrix_rowSum mg b ω σ⁻¹ rowsω u j, ← hV]
    calc
      _ = ∑ n, (∑ v, Nc n (u, v)) * x n j := by simp only [rowsN]
      _ = ∑ v, ∑ n, Nc n (u, v) * x n j := by
        simp only [Finset.sum_mul]
        exact Finset.sum_comm
      _ = _ := by simp only [range']
  -- the norm: `Σ_(n,j) |x n j|² = 1`
  have iso : star V ⬝ᵥ V = 1 := by
    rw [hV, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, cableMatrix_isometry mg b,
      Matrix.one_mulVec, normω]
  have dotV : star V ⬝ᵥ V = ∑ j, ∑ p : Fin q × Fin q, star (V (p.1, p.2, j)) * V (p.1, p.2, j) := by
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]
    calc
      _ = ∑ u, ∑ j, ∑ v, star (V (u, v, j)) * V (u, v, j) := Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have normX : ∑ n, ∑ j, star (x n j) * x n j = 1 := by
    rw [← iso, dotV, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have pt : ∀ p : Fin q × Fin q, star (V (p.1, p.2, j)) * V (p.1, p.2, j) =
        ∑ n, ∑ n', star (x n j) * x n' j * (star (Nc n p) * Nc n' p) := by
      intro p
      rw [range' p.1 p.2 j]
      simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum, Prod.mk.eta]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun n' _ => by ring
    rw [Finset.sum_congr rfl fun p _ => pt p, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
    have o : ∀ n', ∑ p : Fin q × Fin q, star (x n j) * x n' j * (star (Nc n p) * Nc n' p) =
        star (x n j) * x n' j * (if n = n' then 1 else 0) := by
      intro n'
      rw [← orth n n', dotProduct, Finset.mul_sum]
      simp only [Pi.star_apply]
    rw [Finset.sum_congr rfl fun n' _ => o n']
    simp
  -- the cross terms
  have cross : ∑ n, ∑ j, star (t n j) * x n j = 1 := by
    have e : ∀ n, ∑ j, star (t n j) * x n j = σ * (rN n * x n b) := by
      intro n
      rw [Finset.sum_eq_single b]
      · simp only [ht, ite_true, hw, star_mul', star_star, σReal]
        ring
      · intro j _ hj
        simp [ht, hj]
      · simp
    rw [Finset.sum_congr rfl fun n _ => e n, ← Finset.mul_sum, rowsX b]
    simp [σLive]
  have cross' : ∑ n, ∑ j, star (x n j) * t n j = 1 := by
    have e := congrArg star cross
    simp only [star_sum, star_mul', star_star, star_one] at e
    rw [← e]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have normT : ∑ n, ∑ j, star (t n j) * t n j = 1 := by
    rw [← normN]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_eq_single b]
    · simp [ht]
    · intro j _ hj
      simp [ht, hj]
    · simp
  have zero : ∑ n, ∑ j, star (x n j - t n j) * (x n j - t n j) = 0 := by
    have e : ∀ n j, star (x n j - t n j) * (x n j - t n j) =
        star (x n j) * x n j - star (t n j) * x n j - star (x n j) * t n j + star (t n j) * t n j := by
      intro n j
      rw [star_sub]
      ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, normX, cross, cross', normT]
    ring
  have each : ∀ n j, Complex.normSq (x n j - t n j) = 0 := by
    have zr : ∑ n, ∑ j, Complex.normSq (x n j - t n j) = 0 := by
      have e : ∀ z : ℂ, (Complex.normSq z : ℂ) = star z * z := fun z => Complex.normSq_eq_conj_mul_self
      have := zero
      simp only [← e] at this
      exact_mod_cast this
    intro n j
    have hn := (Finset.sum_eq_zero_iff_of_nonneg (fun n _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)).mp
      zr n (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp hn j (Finset.mem_univ _)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (each n j))

end CableVacuum

end SymPlGH.Record.Direct
