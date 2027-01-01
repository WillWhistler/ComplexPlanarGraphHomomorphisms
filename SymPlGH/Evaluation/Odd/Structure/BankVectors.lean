module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Bank vectors of a double-Hadamard form

Corollary 15.10 (bank vectors), from the S-form of Corollary 15.10
(the factorization of Theorem 15.9).

Rows are indexed by `Λ × ρ` (a fine class `λ` and a position `r` in it, `|ρ| = h_R`),
columns by `𝒥 × σ` (an outer class `J` and a position `s`, `|σ| = a`), and
`H((λ,r),(J,s)) = K_λ(r,J) A_J(λ,s)` with complex Hadamard factors. The statements are
written for the unnormalized `H`; with `U = q^{-1/2} H`, `q = a h_R`, and
`f_{λ,J} = h_R^{-1/2} g_{λ,J}` they take the normalized form used in the proof of Corollary 15.10:
`z^R_J = U P_J U^* = q^{-1} H P_J H^*`, `P_λ = ∑_J |f_{λ,J}⟩⟨f_{λ,J}|`, the commutation of
`P_λ` with every `z^R_J`, the orthonormality of the `f_{λ,J}`, and
`Tr(P_X U P_Y U^*) = |X||Y|/q` for flat `H` (which gives `Tr(P_λ Q'_μ) = h_R h_L / q = 1/m`).

The S-form itself (Theorem 15.9(c)) is the hypothesis `SForm`; it is proved in Theorem 15.9.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Structure

open Matrix
open scoped BigOperators ComplexConjugate

variable {Λ ρ 𝒥 σ : Type} [Fintype Λ] [Fintype ρ] [Fintype 𝒥] [Fintype σ]
  [DecidableEq Λ] [DecidableEq ρ] [DecidableEq 𝒥] [DecidableEq σ]

/-- The S-form of Corollary 15.10: `H((λ,r),(J,s)) = K_λ(r,J) A_J(λ,s)` with complex
Hadamard matrices `K_λ` (order `|ρ| = |𝒥|`) and `A_J` (order `|Λ| = |σ|`). -/
structure SForm (H : Matrix (Λ × ρ) (𝒥 × σ) ℂ) where
  K : Λ → Matrix ρ 𝒥 ℂ
  A : 𝒥 → Matrix Λ σ ℂ
  factor : ∀ l r J s, H (l,r) (J,s) = K l r J * A J l s
  rowK : ∀ l, K l * (K l)ᴴ = (Fintype.card 𝒥 : ℂ) • 1
  colK : ∀ l, (K l)ᴴ * K l = (Fintype.card ρ : ℂ) • 1
  rowA : ∀ J, A J * (A J)ᴴ = (Fintype.card σ : ℂ) • 1

namespace SForm

variable {H : Matrix (Λ × ρ) (𝒥 × σ) ℂ} (F : SForm H)

/-- The diagonal projection onto the columns of the outer class `J`. -/
def outerProj (J : 𝒥) : Matrix (𝒥 × σ) (𝒥 × σ) ℂ :=
  diagonal fun y => if y.1 = J then 1 else 0

/-- The diagonal projection onto the rows of the fine class `λ`. -/
def fineProj (l : Λ) : Matrix (Λ × ρ) (Λ × ρ) ℂ :=
  diagonal fun x => if x.1 = l then 1 else 0

/-- The unnormalized bank vector `g_{λ,J}(λ',r) = [λ' = λ] K_λ(r,J)`. -/
def bank (l : Λ) (J : 𝒥) : Λ × ρ → ℂ := fun x => if x.1 = l then F.K l x.2 J else 0

theorem sum_A (J : 𝒥) (l l' : Λ) :
    ∑ s, F.A J l s * conj (F.A J l' s) = if l = l' then (Fintype.card σ : ℂ) else 0 := by
  have h := congrFun (congrFun (F.rowA J) l) l'
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,
    mul_zero] at h
  simpa [Complex.star_def] using h

theorem sum_K_row (l : Λ) (r r' : ρ) :
    ∑ J, F.K l r J * conj (F.K l r' J) = if r = r' then (Fintype.card 𝒥 : ℂ) else 0 := by
  have h := congrFun (congrFun (F.rowK l) r) r'
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,
    mul_zero] at h
  simpa [Complex.star_def] using h

/-- **First bank formula** (for Corollary 15.10). `H P_J H^* = a ∑_λ |g_{λ,J}⟩⟨g_{λ,J}|`; after normalization
`z^R_J = ∑_λ |f_{λ,J}⟩⟨f_{λ,J}|`. -/
theorem outer_transport (J : 𝒥) :
    H * outerProj J * Hᴴ =
      (Fintype.card σ : ℂ) • ∑ l, vecMulVec (F.bank l J) (star (F.bank l J)) := by
  ext ⟨l,r⟩ ⟨l',r'⟩
  have lhs : (H * outerProj J * Hᴴ : Matrix (Λ × ρ) (Λ × ρ) ℂ) (l,r) (l',r') =
      F.K l r J * conj (F.K l' r' J) * ∑ s, F.A J l s * conj (F.A J l' s) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_eq_single J]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      simp only [outerProj,mul_diagonal,conjTranspose_apply,Complex.star_def,F.factor,map_mul,ite_true,
        mul_one]
      ring
    · intro J0 h
      apply Finset.sum_eq_zero
      intro s _
      simp [outerProj,mul_diagonal,h]
  rw [lhs,F.sum_A]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,vecMulVec_apply,bank,Pi.star_apply,
    Complex.star_def]
  by_cases same : l = l'
  · subst same
    simp only [ite_true,apply_ite conj,map_zero,mul_ite,mul_zero,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ]
    ring
  · simp only [same,ite_false,mul_zero]
    symm
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : l = m
    · subst hm
      simp [Ne.symm same]
    · simp [hm]

/-- **Second bank formula** (for Corollary 15.10). `h_R P_λ = ∑_J |g_{λ,J}⟩⟨g_{λ,J}|`, i.e.
`P_λ = ∑_J |f_{λ,J}⟩⟨f_{λ,J}|`. -/
theorem fine_resolution (l : Λ) :
    (Fintype.card 𝒥 : ℂ) • fineProj l = ∑ J, vecMulVec (F.bank l J) (star (F.bank l J)) := by
  ext ⟨m,r⟩ ⟨m',r'⟩
  simp only [Matrix.smul_apply,smul_eq_mul,fineProj,diagonal_apply,Matrix.sum_apply,vecMulVec_apply,
    bank,Pi.star_apply,Complex.star_def,Prod.mk.injEq]
  by_cases hm : m = l
  · subst hm
    by_cases hm' : m' = m
    · subst hm'
      simp only [ite_true,true_and]
      rw [F.sum_K_row]
      by_cases hr : r = r' <;> simp [hr]
    · simp [hm',Ne.symm hm']
  · simp [hm]

end SForm
/-- **The trace** (for Corollary 15.10). For a flat matrix (`|H(x,y)| = 1`) and diagonal projections onto
a row set `X` and a column set `Y`, `Tr(P_X H P_Y H^*) = |X||Y|`; after normalization
`Tr(P_λ Q'_μ) = h_R h_L / q = 1/m`. -/
theorem trace_flat {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : Matrix ι κ ℂ) (flat : ∀ x y, H x y * conj (H x y) = 1)
    (X : Finset ι) (Y : Finset κ) :
    trace (diagonal (fun x => if x ∈ X then (1 : ℂ) else 0) * H *
      diagonal (fun y => if y ∈ Y then (1 : ℂ) else 0) * Hᴴ) = (X.card * Y.card : ℂ) := by
  let dX : ι → ℂ := fun x => if x ∈ X then 1 else 0
  let dY : κ → ℂ := fun y => if y ∈ Y then 1 else 0
  have row (x : ι) : (diagonal dX * H * diagonal dY * Hᴴ : Matrix ι ι ℂ) x x =
      if x ∈ X then (Y.card : ℂ) else 0 := by
    rw [Matrix.mul_apply]
    simp only [mul_diagonal,diagonal_mul,conjTranspose_apply,Complex.star_def]
    by_cases hx : x ∈ X
    · have term (y : κ) : dX x * H x y * dY y * conj (H x y) = if y ∈ Y then 1 else 0 := by
        by_cases hy : y ∈ Y
        · simp only [dX,dY,hx,hy,ite_true,one_mul,mul_one]
          exact flat x y
        · simp [dY,hy]
      simp only [term,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,hx,ite_true]
    · simp [dX,hx]
  change (∑ x, (diagonal dX * H * diagonal dY * Hᴴ : Matrix ι ι ℂ) x x) = _
  simp only [row]
  rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,Finset.filter_mem_eq_inter,
    Finset.univ_inter,nsmul_eq_mul]


end SymPlGH.Evaluation.Odd.Structure
